/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.FontaineIwasawa.FilteredPhiN
public import PaperLib.NumberTheory.ModularityLifting.FilteredPhiModule.NewtonEndpoint
public import PaperLib.NumberTheory.ModularityLifting.FilteredPhiModule.WeakAdmissibility
public import PaperLib.NumberTheory.ModularityLifting.HodgeFiltration
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.ArchimedeanWeightIntertwiner
public import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.CaraianiLocalGlobal

import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polarized Regular Filtered $(\varphi, N)$-Modules, Weak Admissibility, and Hodge–Newton Comparison

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module develops the
local crystalline and polarized filtered $(\varphi, N)$-module theory of Fontaine (1979, 1994),
Colmez–Fontaine (2000), and Barnet-Lamb–Gee–Geraghty–Taylor (2014), bridging
`FontaineIwasawa.FilteredPhiN` and `ModularityLifting.FilteredPhiModule` to
`PolarizedRegularAlgebraic.ArchimedeanWeightIntertwiner` and `CaraianiLocalGlobal`.

## Source correspondence (`FilteredPhiAdmissibility.tex`, `\label{sec:pra-fpa-overview}`)

- `\label{def:pra-fpa-regular-filtration}`: regular Hodge filtrations, shifted & self-dual weights.
- `\label{thm:pra-fpa-regular-symmetry}`: regularity, $t_H = \sum_k h_k$, midpoint & CM sum laws.
- `\label{def:pra-fpa-functorial-ops}`: `FilteredPhiNIso`, twists, duals, sums, polarizations.
- `\label{thm:pra-fpa-functorial-wa}`: functoriality of weak admissibility & rank-1 classification.
- `\label{def:pra-fpa-linearized-frob}`: `semilinearIter`, `linearizedFrobenius`, `tailWeightSum`.
- `\label{thm:pra-fpa-charpoly-kottwitz}`: $v_p(\det \varphi^f) = f t_N$, Euler poly & Kottwitz.
- `\label{thm:pra-fpa-examples}`: concrete rank-$1$, rank-$2$, and rank-$3$ crystalline examples.
-/

public section

noncomputable section

open Polynomial PaperLib.ArchimedeanWeightIntertwiner PaperLib.CaraianiLocalGlobal
open scoped BigOperators TensorProduct

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

/-! ### 1. Regular Algebraic Weights, Shifted Hodge–Tate Filtrations, and Midpoint Symmetry -/

/-- A filtration is **regular** if exhaustive, separated, decreasing, $\dim\mathrm{gr}^i\le 1$. -/
@[expose] def IsRegularHodgeFiltration {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]
    (F : ℤ → Submodule K V) : Prop :=
  Submodule.IsExhaustiveSeparatedDecreasing F ∧ ∀ i : ℤ, Submodule.zGradedDim F i ≤ 1

/-- Decreasing $\mathbb{Z}$-filtration $\mathrm{span}_K \{b_s \mid i \le w(s)\}$. -/
@[expose] def basisWeightFiltration {K V I : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (b : Module.Basis I K V) (w : I → ℤ) (i : ℤ) : Submodule K V :=
  Submodule.span K (b '' {s : I | i ≤ w s})

/-- The basis $(b, w)$ is adapted to `basisWeightFiltration b w`. -/
theorem isAdaptedZBasis_basisWeightFiltration {K V I : Type*} [Semiring K] [AddCommMonoid V]
    [Module K V] (b : Module.Basis I K V) (w : I → ℤ) :
    Submodule.IsAdaptedZBasis (basisWeightFiltration b w) b w := fun _ ↦ rfl

/-- Local $C$-algebraic shifted Hodge–Tate weight $h_k = a_k + (n - 1 - k)$. -/
@[expose] def localShiftedWeight {n : ℕ} (a : Fin n → ℤ) (k : Fin n) : ℤ :=
  a k + ((n : ℤ) - 1 - (k.1 : ℤ))

/-- Self-dual (polarized) weight symmetry $a_k + a_{n - 1 - k} = 0$. -/
@[expose] def IsSelfDualWeightTuple {n : ℕ} (a : Fin n → ℤ) : Prop := ∀ k, a k + a (Fin.rev k) = 0

/-- Explicit regular algebraic Hodge filtration jumping at $h_k = a_k + (n - 1 - k)$. -/
@[expose] def regularWeightFiltration {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    {n : ℕ} (b : Module.Basis (Fin n) K V) (a : Fin n → ℤ) : ℤ → Submodule K V :=
  basisWeightFiltration b (localShiftedWeight a)

/-- Self-dual symmetry $a_k + a_{n - 1 - k} = 0$ forces $h_k + h_{n - 1 - k} = n - 1$. -/
theorem localShiftedWeight_add_rev_of_selfDual {n : ℕ} {a : Fin n → ℤ}
    (hsd : IsSelfDualWeightTuple a) (k : Fin n) :
    localShiftedWeight a k + localShiftedWeight a (Fin.rev k) = (n : ℤ) - 1 := by
  have h := shiftedHodgeTateWeight_conj_rev_add_of_conjSelfDualWeight
    (a := fun _ : ℂ →+* ℂ ↦ a) (fun _ j ↦ by rw [add_comm]; exact hsd j) (RingHom.id ℂ) k
  rwa [add_comm] at h

section DivisionRingWeights
variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- Hodge endpoint of `basisWeightFiltration b w`: $t_H = \sum_s w(s)$. -/
@[simp] theorem hodgeEndpoint_basisWeightFiltration {I : Type*} [Fintype I] (b : Module.Basis I K V)
    (w : I → ℤ) : Submodule.hodgeEndpoint (basisWeightFiltration b w) = ∑ s : I, w s :=
  (isAdaptedZBasis_basisWeightFiltration b w).hodgeEndpoint_eq_sum

/-- For a finite adapted basis $(b, w)$, $\dim_K \mathrm{gr}^i_F V = \#\{s \mid w(s) = i\}$. -/
theorem zGradedDim_eq_card_filter_of_isAdaptedZBasis {I : Type*} [Fintype I]
    {F : ℤ → Submodule K V} {b : Module.Basis I K V} {w : I → ℤ}
    (hb : Submodule.IsAdaptedZBasis F b w) (i : ℤ) :
    Submodule.zGradedDim F i = (Finset.univ.filter fun s : I ↦ w s = i).card := by
  classical
  have _ : FiniteDimensional K V := Module.Finite.of_basis b
  rw [Submodule.zGradedDim_eq_sub (hb.isExhaustiveSeparatedDecreasing.antitone (by omega)),
    hb.finrank_eq_card i, hb.finrank_eq_card (i + 1), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype,
    show (Finset.univ.filter fun s : I ↦ i ≤ w s) = (Finset.univ.filter fun s : I ↦ w s = i) ∪
      (Finset.univ.filter fun s : I ↦ i + 1 ≤ w s) by ext s; simp; omega,
    Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega),
    Nat.add_sub_cancel]

/-- A filtration with finite adapted basis $(b, w)$ is regular iff $w$ is injective. -/
theorem isRegularHodgeFiltration_iff_injective_of_isAdaptedZBasis {I : Type*} [Finite I]
    {F : ℤ → Submodule K V} {b : Module.Basis I K V} {w : I → ℤ}
    (hb : Submodule.IsAdaptedZBasis F b w) : IsRegularHodgeFiltration F ↔ Function.Injective w := by
  classical
  have _ := Fintype.ofFinite I
  refine ⟨fun ⟨_, hle⟩ s t hst ↦ ?_, fun hinj ↦ ⟨hb.isExhaustiveSeparatedDecreasing, fun i ↦ ?_⟩⟩
  · have hc : (Finset.univ.filter fun u : I ↦ w u = w t).card ≤ 1 :=
      (zGradedDim_eq_card_filter_of_isAdaptedZBasis hb (w t)) ▸ hle (w t)
    exact Finset.card_le_one.mp hc s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hst⟩) t
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
  · rw [zGradedDim_eq_card_filter_of_isAdaptedZBasis hb i]
    exact Finset.card_le_one.mpr fun _ hs _ ht ↦
      hinj ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm)

/-- Antitone algebraic weights yield regular Hodge filtrations. -/
theorem isRegularHodgeFiltration_regularWeightFiltration_of_antitone {n : ℕ}
    (b : Module.Basis (Fin n) K V) {a : Fin n → ℤ} (hant : Antitone a) :
    IsRegularHodgeFiltration (regularWeightFiltration b a) :=
  (isRegularHodgeFiltration_iff_injective_of_isAdaptedZBasis
    (isAdaptedZBasis_basisWeightFiltration b (localShiftedWeight a))).mpr
    (strictAnti_shiftedHodgeTateWeight_of_antitone (a := fun _ : ℂ →+* ℂ ↦ a)
      (τ := RingHom.id ℂ) hant).injective

/-- Hodge endpoint of `regularWeightFiltration b a`: $t_H = \sum_k (a_k + (n - 1 - k))$. -/
@[simp] theorem hodgeEndpoint_regularWeightFiltration {n : ℕ} (b : Module.Basis (Fin n) K V)
    (a : Fin n → ℤ) : Submodule.hodgeEndpoint (regularWeightFiltration b a) =
      ∑ k : Fin n, (a k + ((n : ℤ) - 1 - (k.1 : ℤ))) :=
  hodgeEndpoint_basisWeightFiltration b (localShiftedWeight a)

/-- **Exact Midpoint Symmetry**: self-dual $a$ forces $2 t_H = n(n - 1)$ and $t_H = n(n - 1)/2$. -/
theorem hodgeEndpoint_regularWeightFiltration_of_selfDual {n : ℕ} (b : Module.Basis (Fin n) K V)
    {a : Fin n → ℤ} (hsd : IsSelfDualWeightTuple a) :
    2 * Submodule.hodgeEndpoint (regularWeightFiltration b a) = (n : ℤ) * ((n : ℤ) - 1) ∧
      Submodule.hodgeEndpoint (regularWeightFiltration b a) = ((n : ℤ) * ((n : ℤ) - 1)) / 2 ∧
      (Submodule.hodgeEndpoint (regularWeightFiltration b a) : ℚ) =
        (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  have hsum0 : ∑ k : Fin n, a k = 0 := by
    have : 2 * (∑ k : Fin n, a k) = 0 := by
      rw [two_mul]; conv_lhs => rhs; rw [← Equiv.sum_comp Fin.revPerm a]
      rw [← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun k _ ↦ hsd k
    omega
  have h2 : 2 * Submodule.hodgeEndpoint (regularWeightFiltration b a) =
      (n : ℤ) * ((n : ℤ) - 1) := by
    rw [hodgeEndpoint_regularWeightFiltration]
    have htw := two_mul_sum_shiftedHodgeTateWeight (fun _ : ℂ →+* ℂ ↦ a) (RingHom.id ℂ)
    rwa [hsum0, mul_zero, zero_add] at htw
  have : (2 : ℚ) * (Submodule.hodgeEndpoint (regularWeightFiltration b a) : ℚ) =
      (n : ℚ) * ((n : ℚ) - 1) := by exact_mod_cast h2
  exact ⟨h2, by omega, by linarith⟩

/-- CM regular $C$-algebraic weights yield regular Hodge filtrations at every embedding $\tau$. -/
theorem isRegularHodgeFiltration_cmShiftedWeight {E : Type*} [Field E] {n : ℕ}
    (b : Module.Basis (Fin n) K V) {a : (E →+* ℂ) → Fin n → ℤ}
    (ha : AutomorphicForm.IsRegularCAlgebraicWeight a) (τ : E →+* ℂ) :
    IsRegularHodgeFiltration (basisWeightFiltration b (shiftedHodgeTateWeight a τ)) :=
  (isRegularHodgeFiltration_iff_injective_of_isAdaptedZBasis
    (isAdaptedZBasis_basisWeightFiltration b _)).mpr (injective_shiftedHodgeTateWeight ha τ)

/-- **Conjugate-Self-Dual CM Hodge Endpoint Sum Law**: $t_H(\tau) + t_H(\bar{\tau}) = n(n - 1)$. -/
theorem hodgeEndpoint_cmShiftedWeight_add_conj {E V₂ : Type*} [Field E] [AddCommGroup V₂]
    [Module K V₂] {n : ℕ} (b₁ : Module.Basis (Fin n) K V) (b₂ : Module.Basis (Fin n) K V₂)
    {a : (E →+* ℂ) → Fin n → ℤ} (hcsd : ConjSelfDualWeight a) (τ : E →+* ℂ) :
    Submodule.hodgeEndpoint (basisWeightFiltration b₁ (shiftedHodgeTateWeight a τ)) +
      Submodule.hodgeEndpoint (basisWeightFiltration b₂
        (shiftedHodgeTateWeight a ((starRingEnd ℂ).comp τ))) = (n : ℤ) * ((n : ℤ) - 1) := by
  have hrev : (∑ k : Fin n, shiftedHodgeTateWeight a ((starRingEnd ℂ).comp τ) k) =
      ∑ k : Fin n, shiftedHodgeTateWeight a ((starRingEnd ℂ).comp τ) (Fin.rev k) :=
    (Equiv.sum_comp Fin.revPerm _).symm
  rw [hodgeEndpoint_basisWeightFiltration, hodgeEndpoint_basisWeightFiltration, hrev,
    ← Finset.sum_add_distrib]
  simp_rw [add_comm (shiftedHodgeTateWeight a τ _),
    shiftedHodgeTateWeight_conj_rev_add_of_conjSelfDualWeight hcsd τ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end DivisionRingWeights

/-! ### 2. Functoriality of Polarized Weak Admissibility -/

section FunctorialOperations

private lemma intVal_zpow_of_ne_zero {K₀ : Type*} [Field K₀]
    (v : AddValuation K₀ (WithTop ℤ)) {x : K₀} (hx : x ≠ 0) (m : ℤ) :
    v.intVal (x ^ m) = m * v.intVal x := by
  induction m using Int.induction_on with
  | zero => simp
  | succ _ ih => rw [zpow_add_one₀ hx, v.intVal_mul_of_ne_zero (zpow_ne_zero _ hx) hx, ih]; ring
  | pred _ ih =>
    rw [zpow_sub_one₀ hx, v.intVal_mul_of_ne_zero (zpow_ne_zero _ hx) (inv_ne_zero hx),
      v.intVal_inv, ih]; ring

private lemma intVal_prod_of_ne_zero {K₀ ι : Type*} [Field K₀]
    (v : AddValuation K₀ (WithTop ℤ)) (s : Finset ι) {f : ι → K₀} (hf : ∀ j ∈ s, f j ≠ 0) :
    v.intVal (∏ j ∈ s, f j) = ∑ j ∈ s, v.intVal (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat,
      v.intVal_mul_of_ne_zero (hf a (Finset.mem_insert_self a t))
        (Finset.prod_ne_zero_iff.mpr fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma baseChange_toLinearMap_eq {K₀ K D₁ D₂ : Type*} [Field K₀] [Field K] [Algebra K₀ K]
    [AddCommGroup D₁] [Module K₀ D₁] [AddCommGroup D₂] [Module K₀ D₂] (e : D₁ ≃ₗ[K₀] D₂) :
    (e.baseChange K₀ K D₁ D₂).toLinearMap = e.toLinearMap.baseChange K :=
  LinearMap.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => rfl | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

private lemma injective_baseChange {K₀ K D₁ D₂ : Type*} [Field K₀] [Field K] [Algebra K₀ K]
    [AddCommGroup D₁] [Module K₀ D₁] [AddCommGroup D₂] [Module K₀ D₂]
    {f : D₁ →ₗ[K₀] D₂} (hf : Function.Injective f) : Function.Injective (f.baseChange K) := by
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have hc : (r.baseChange K).comp (f.baseChange K) = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, hr, LinearMap.baseChange_id]
  exact Function.LeftInverse.injective fun z ↦ LinearMap.congr_fun hc z

private lemma map_stepZFiltration_equiv {K V₁ V₂ : Type*} [Ring K] [AddCommGroup V₁]
    [Module K V₁] [AddCommGroup V₂] [Module K V₂] (e : V₁ ≃ₗ[K] V₂) (h i : ℤ) :
    (Submodule.stepZFiltration K V₁ h i).map e.toLinearMap =
      Submodule.stepZFiltration K V₂ h i := by
  rw [Submodule.stepZFiltration_apply, Submodule.stepZFiltration_apply]; split_ifs
  · exact (Submodule.map_top _).trans (LinearEquiv.range _)
  · exact Submodule.map_bot _

variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀} {K : Type*} [Field K] [Algebra K₀ K]

private lemma hodgeEndpoint_add_of_strict_exact {D₁ D D₂ : Type*} [AddCommGroup D₁] [Module K₀ D₁]
    [FiniteDimensional K₀ D₁] [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]
    [AddCommGroup D₂] [Module K₀ D₂] [FiniteDimensional K₀ D₂]
    {M₁ : FilteredPhiNModule p K₀ σ K D₁} {M : FilteredPhiNModule p K₀ σ K D}
    {M₂ : FilteredPhiNModule p K₀ σ K D₂} {ι : D₁ →ₗ[K₀] D} {π : D →ₗ[K₀] D₂}
    (hι : Function.Injective ι) (hπ : Function.Surjective π) (hex : Function.Exact ι π)
    (hfil_comap : ∀ i, (M.filtration i).comap (ι.baseChange K) = M₁.filtration i)
    (hfil_map : ∀ i, (M.filtration i).map (π.baseChange K) = M₂.filtration i) :
    M.hodgeEndpoint = M₁.hodgeEndpoint + M₂.hodgeEndpoint := by
  have hπK : Function.Surjective (π.baseChange K) := LinearMap.lTensor_surjective K hπ
  have hexK : Function.Exact (ι.baseChange K) (π.baseChange K) := lTensor_exact K hex hπ
  exact Submodule.hodgeEndpoint_eq_add_of_strict_exact (injective_baseChange hι) hπK hexK
    M₁.filtration_exhaustiveSeparatedDecreasing M.filtration_exhaustiveSeparatedDecreasing
    M₂.filtration_exhaustiveSeparatedDecreasing hfil_comap hfil_map

section FilteredPhiNIsoSection
variable {D₁ D₂ D₃ : Type*} [AddCommGroup D₁] [Module K₀ D₁]
  [AddCommGroup D₂] [Module K₀ D₂] [AddCommGroup D₃] [Module K₀ D₃]

/-- An **isomorphism of filtered $(\varphi, N)$-modules** between $M_1$ and $M_2$. -/
structure FilteredPhiNIso (M₁ : FilteredPhiNModule p K₀ σ K D₁)
    (M₂ : FilteredPhiNModule p K₀ σ K D₂) where
  /-- Underlying $K_0$-linear equivalence $D_1 \simeq_{K_0} D_2$. -/
  toLinearEquiv : D₁ ≃ₗ[K₀] D₂
  /-- Compatibility with Frobenius. -/
  map_frobenius : ∀ x : D₁, toLinearEquiv (M₁.frobenius x) = M₂.frobenius (toLinearEquiv x)
  /-- Compatibility with monodromy. -/
  map_monodromy : ∀ x : D₁, toLinearEquiv (M₁.monodromy x) = M₂.monodromy (toLinearEquiv x)
  /-- Exact compatibility with the Hodge filtration under scalar extension to $K$. -/
  map_filtration : ∀ i : ℤ,
    (M₁.filtration i).map (toLinearEquiv.toLinearMap.baseChange K) = M₂.filtration i

/-- Identity isomorphism of a filtered $(\varphi, N)$-module. -/
@[expose] def FilteredPhiNIso.refl (M : FilteredPhiNModule p K₀ σ K D₁) : FilteredPhiNIso M M where
  toLinearEquiv := LinearEquiv.refl K₀ D₁
  map_frobenius _ := rfl; map_monodromy _ := rfl
  map_filtration i := by
    change (M.filtration i).map (LinearMap.baseChange K LinearMap.id) = M.filtration i
    rw [LinearMap.baseChange_id, Submodule.map_id]

section IsoOps
variable {M₁ : FilteredPhiNModule p K₀ σ K D₁} {M₂ : FilteredPhiNModule p K₀ σ K D₂}

/-- Inverse of an isomorphism of filtered $(\varphi, N)$-modules. -/
@[expose] def FilteredPhiNIso.symm (e : FilteredPhiNIso M₁ M₂) : FilteredPhiNIso M₂ M₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_frobenius _ := e.toLinearEquiv.injective <| by
    rw [e.toLinearEquiv.apply_symm_apply, e.map_frobenius, e.toLinearEquiv.apply_symm_apply]
  map_monodromy _ := e.toLinearEquiv.injective <| by
    rw [e.toLinearEquiv.apply_symm_apply, e.map_monodromy, e.toLinearEquiv.apply_symm_apply]
  map_filtration i := by
    rw [← e.map_filtration i, ← Submodule.map_comp, ← LinearMap.baseChange_comp,
      show e.toLinearEquiv.symm.toLinearMap.comp e.toLinearEquiv.toLinearMap = LinearMap.id from
        LinearMap.ext fun x ↦ e.toLinearEquiv.symm_apply_apply x,
      LinearMap.baseChange_id, Submodule.map_id]

/-- Composition of isomorphisms of filtered $(\varphi, N)$-modules. -/
@[expose] def FilteredPhiNIso.trans {M₃ : FilteredPhiNModule p K₀ σ K D₃}
    (e₁ : FilteredPhiNIso M₁ M₂) (e₂ : FilteredPhiNIso M₂ M₃) : FilteredPhiNIso M₁ M₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_frobenius _ := by simp only [LinearEquiv.trans_apply, e₁.map_frobenius, e₂.map_frobenius]
  map_monodromy _ := by simp only [LinearEquiv.trans_apply, e₁.map_monodromy, e₂.map_monodromy]
  map_filtration i := by
    rw [show (e₁.toLinearEquiv.trans e₂.toLinearEquiv).toLinearMap =
      e₂.toLinearEquiv.toLinearMap.comp e₁.toLinearEquiv.toLinearMap from rfl,
      LinearMap.baseChange_comp, Submodule.map_comp, e₁.map_filtration i, e₂.map_filtration i]

/-- Isomorphic finite-dimensional filtered $(\varphi, N)$-modules have equal Newton endpoints. -/
theorem FilteredPhiNIso.newtonEndpoint_eq [FiniteDimensional K₀ D₁] [FiniteDimensional K₀ D₂]
    (e : FilteredPhiNIso M₁ M₂) {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom) : M₁.newtonEndpoint v = M₂.newtonEndpoint v := by
  let b₁ := Module.finBasis K₀ D₁; let b₂ := b₁.map e.toLinearEquiv
  rw [FilteredPhiNModule.newtonEndpoint_def, FilteredPhiNModule.newtonEndpoint_def,
    M₁.frobenius.newtonEndpoint_eq_basis hv b₁, M₂.frobenius.newtonEndpoint_eq_basis hv b₂,
    Module.Basis.newtonEndpoint_def, Module.Basis.newtonEndpoint_def,
    show b₁.semilinearToMatrix M₁.frobenius.toLinearMap =
      b₂.semilinearToMatrix M₂.frobenius.toLinearMap by
        ext i j; rw [Module.Basis.semilinearToMatrix_apply, Module.Basis.semilinearToMatrix_apply]
        change b₁.repr (M₁.frobenius (b₁ j)) i =
          b₁.repr (e.toLinearEquiv.symm (M₂.frobenius (e.toLinearEquiv (b₁ j)))) i
        rw [← e.map_frobenius, e.toLinearEquiv.symm_apply_apply]]

/-- Isomorphic filtered $(\varphi, N)$-modules have equal Hodge endpoints. -/
theorem FilteredPhiNIso.hodgeEndpoint_eq (e : FilteredPhiNIso M₁ M₂) :
    M₁.hodgeEndpoint = M₂.hodgeEndpoint := by
  rw [FilteredPhiNModule.hodgeEndpoint_def, FilteredPhiNModule.hodgeEndpoint_def,
    show M₂.filtration = Submodule.pushforwardZFiltration
      (e.toLinearEquiv.baseChange K₀ K D₁ D₂).toLinearMap M₁.filtration from funext fun i ↦ by
        rw [Submodule.pushforwardZFiltration_apply, baseChange_toLinearMap_eq, e.map_filtration i],
    Submodule.hodgeEndpoint_pushforward_linearEquiv]

private lemma isWeaklyAdmissible_of_iso [FiniteDimensional K₀ D₁] [FiniteDimensional K₀ D₂]
    (e : FilteredPhiNIso M₁ M₂) {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom) (hM₁ : M₁.IsWeaklyAdmissible v) :
    M₂.IsWeaklyAdmissible v := by
  rw [FilteredPhiNModule.isWeaklyAdmissible_iff] at hM₁ ⊢
  refine ⟨by rw [← e.newtonEndpoint_eq hv, ← e.hodgeEndpoint_eq, hM₁.1], fun D' hD' ↦ ?_⟩
  let D₁' : Submodule K₀ D₁ := D'.comap e.toLinearEquiv.toLinearMap
  have hD₁' : M₁.IsPhiNStable D₁' :=
    ⟨fun x hx ↦ by change e.toLinearEquiv (M₁.frobenius x) ∈ D'
                   rw [e.map_frobenius]; exact hD'.1 _ hx,
     fun x hx ↦ by change e.toLinearEquiv (M₁.monodromy x) ∈ D'
                   rw [e.map_monodromy]; exact hD'.2 _ hx⟩
  let eSubLin : D₁' ≃ₗ[K₀] D' :=
    { toFun x := ⟨e.toLinearEquiv x.1, x.2⟩
      invFun y := ⟨e.toLinearEquiv.symm y.1, by
        change e.toLinearEquiv (e.toLinearEquiv.symm y.1) ∈ D'
        rw [e.toLinearEquiv.apply_symm_apply]; exact y.2⟩
      map_add' _ _ := Subtype.ext (map_add _ _ _), map_smul' _ _ := Subtype.ext (map_smul _ _ _)
      left_inv x := Subtype.ext (e.toLinearEquiv.symm_apply_apply x.1)
      right_inv y := Subtype.ext (e.toLinearEquiv.apply_symm_apply y.1) }
  let eSub : FilteredPhiNIso (M₁.subobject D₁' hD₁') (M₂.subobject D' hD') :=
    { toLinearEquiv := eSubLin, map_frobenius x := Subtype.ext (e.map_frobenius x.1),
      map_monodromy x := Subtype.ext (e.map_monodromy x.1),
      map_filtration i := by
        have hM1 : M₁.filtration i =
            (M₂.filtration i).comap (e.toLinearEquiv.toLinearMap.baseChange K) := by
          rw [← e.map_filtration i, ← baseChange_toLinearMap_eq,
            Submodule.comap_map_eq_of_injective (e.toLinearEquiv.baseChange K₀ K D₁ D₂).injective]
        have hsq : (e.toLinearEquiv.toLinearMap.baseChange K).comp (D₁'.subtype.baseChange K) =
            (D'.subtype.baseChange K).comp (eSubLin.baseChange K₀ K D₁' D').toLinearMap := by
          rw [baseChange_toLinearMap_eq, ← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]
          rfl
        rw [FilteredPhiNModule.subobject_filtration, FilteredPhiNModule.subobject_filtration,
          Submodule.pullbackZFiltration_apply, Submodule.pullbackZFiltration_apply,
          ← baseChange_toLinearMap_eq, hM1, ← Submodule.comap_comp, hsq, Submodule.comap_comp,
          Submodule.map_comap_eq_self (by rw [LinearEquiv.range]; exact le_top)] }
  rw [← eSub.hodgeEndpoint_eq, ← eSub.newtonEndpoint_eq hv]; exact hM₁.2 D₁' hD₁'

/-- Isomorphic filtered $(\varphi, N)$-modules have equivalent weak admissibility. -/
theorem FilteredPhiNIso.isWeaklyAdmissible_iff [FiniteDimensional K₀ D₁] [FiniteDimensional K₀ D₂]
    (e : FilteredPhiNIso M₁ M₂) {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom) : M₁.IsWeaklyAdmissible v ↔ M₂.IsWeaklyAdmissible v :=
  ⟨isWeaklyAdmissible_of_iso e hv, isWeaklyAdmissible_of_iso e.symm hv⟩

end IsoOps
end FilteredPhiNIsoSection

variable {D : Type*} [AddCommGroup D] [Module K₀ D]

/-! #### 2A. Tate Twists $D(m)$ -/

/-- Shifted $\mathbb{Z}$-filtration $(\mathrm{shift}\,F\,m)(i) = F(i + m)$. -/
@[expose] def shiftZFiltration {V : Type*} [AddCommGroup V] [Module K V]
    (F : ℤ → Submodule K V) (m : ℤ) : ℤ → Submodule K V := fun i ↦ F (i + m)

/-- If $(b, w)$ is adapted to $F$, then $(b, w - m)$ is adapted to `shiftZFiltration F m`. -/
theorem isAdaptedZBasis_shiftZFiltration {V I : Type*} [AddCommGroup V] [Module K V]
    {F : ℤ → Submodule K V} {b : Module.Basis I K V} {w : I → ℤ}
    (hb : Submodule.IsAdaptedZBasis F b w) (m : ℤ) :
    Submodule.IsAdaptedZBasis (shiftZFiltration F m) b (fun s ↦ w s - m) := fun i ↦ by
  rw [shiftZFiltration, hb (i + m)]; congr 2; ext s; simp only [Set.mem_ofPred_eq]; omega

/-- Shifting a filtration by $m$ shifts its Hodge endpoint by $-m \cdot \dim_K V$. -/
theorem hodgeEndpoint_shiftZFiltration {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {F : ℤ → Submodule K V}
    (hF : Submodule.IsExhaustiveSeparatedDecreasing F) (m : ℤ) :
    Submodule.hodgeEndpoint (shiftZFiltration F m) =
      Submodule.hodgeEndpoint F - m * (Module.finrank K V : ℤ) := by
  obtain ⟨b, w, hb⟩ := hF.exists_isAdaptedZBasis
  rw [(isAdaptedZBasis_shiftZFiltration hb m).hodgeEndpoint_eq_sum, hb.hodgeEndpoint_eq_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Scaling a $\sigma$-semilinear bijection $\varphi : D \simeq_\sigma D$ by $c \in K_0^\times$. -/
@[expose] def scaleFrobenius (φ : D ≃ₛₗ[σ.toRingHom] D) {c : K₀} (hc : c ≠ 0) :
    D ≃ₛₗ[σ.toRingHom] D where
  toFun x := c • φ x; invFun y := φ.symm (c⁻¹ • y)
  map_add' _ _ := by rw [map_add, smul_add]
  map_smul' _ _ := by rw [map_smulₛₗ, smul_comm]
  left_inv _ := by dsimp only; rw [smul_smul, inv_mul_cancel₀ hc, one_smul, φ.symm_apply_apply]
  right_inv _ := by dsimp only; rw [φ.apply_symm_apply, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- The **$m$-th Tate twist** $D(m)$ of $M$ (Fontaine 1994). -/
@[expose] def tateTwist (M : FilteredPhiNModule p K₀ σ K D) (hp : (p : K₀) ≠ 0) (m : ℤ) :
    FilteredPhiNModule p K₀ σ K D where
  frobenius := scaleFrobenius M.frobenius (zpow_ne_zero (-m) hp)
  monodromy := M.monodromy; monodromy_nilpotent := M.monodromy_nilpotent
  filtration := shiftZFiltration M.filtration m
  monodromy_frobenius x := by
    change M.monodromy (((p : K₀) ^ (-m)) • M.frobenius x) =
      (p : K₀) • (((p : K₀) ^ (-m)) • M.frobenius (M.monodromy x))
    rw [map_smul, M.monodromy_frobenius x, smul_comm]
  filtration_exhaustiveSeparatedDecreasing :=
    let hF := M.filtration_exhaustiveSeparatedDecreasing
    ⟨fun _ _ hij ↦ hF.antitone (by omega),
      ((Equiv.addRight m).iSup_comp (g := M.filtration)).trans hF.iSup_eq_top,
      ((Equiv.addRight m).iInf_comp (g := M.filtration)).trans hF.iInf_eq_bot⟩

section TateTwistFinDim
variable [FiniteDimensional K₀ D] (M : FilteredPhiNModule p K₀ σ K D) (hp : (p : K₀) ≠ 0) (m : ℤ)

/-- **Newton Endpoint Shift under Tate Twist**: $t_{N, v}(D(m)) = t_{N, v}(D) - m \cdot \dim D$. -/
theorem newtonEndpoint_tateTwist {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsUnramifiedPadicValuation p σ.toRingHom) :
    (tateTwist M hp m).newtonEndpoint v = M.newtonEndpoint v - m * (Module.finrank K₀ D : ℤ) := by
  let b := Module.finBasis K₀ D; have hc0 : (p : K₀) ^ (-m) ≠ 0 := zpow_ne_zero (-m) hp
  rw [FilteredPhiNModule.newtonEndpoint_def, FilteredPhiNModule.newtonEndpoint_def,
    (tateTwist M hp m).frobenius.newtonEndpoint_eq_basis hv.isSigmaInvariant b,
    M.frobenius.newtonEndpoint_eq_basis hv.isSigmaInvariant b,
    Module.Basis.newtonEndpoint_def, Module.Basis.newtonEndpoint_def,
    show b.semilinearToMatrix (tateTwist M hp m).frobenius.toLinearMap =
      ((p : K₀) ^ (-m)) • b.semilinearToMatrix M.frobenius.toLinearMap by
        ext i j; rw [Module.Basis.semilinearToMatrix_apply, Matrix.smul_apply,
          Module.Basis.semilinearToMatrix_apply]
        change b.repr (((p : K₀) ^ (-m)) • M.frobenius (b j)) i = _
        rw [map_smul, Finsupp.smul_apply]; rfl,
    Matrix.det_smul, Fintype.card_fin,
    v.intVal_mul_of_ne_zero (pow_ne_zero _ hc0) (b.det_semilinearToMatrix_ne_zero M.frobenius),
    v.intVal_pow_of_ne_zero hc0, intVal_zpow_of_ne_zero v hp (-m), hv.intVal_natCast]; ring

/-- **Hodge Endpoint Shift under Tate Twist**: $t_H(D(m)) = t_H(D) - m \cdot \dim D$. -/
@[simp] theorem hodgeEndpoint_tateTwist :
    (tateTwist M hp m).hodgeEndpoint = M.hodgeEndpoint - m * (Module.finrank K₀ D : ℤ) := by
  rw [FilteredPhiNModule.hodgeEndpoint_def, FilteredPhiNModule.hodgeEndpoint_def]
  change Submodule.hodgeEndpoint (shiftZFiltration M.filtration m) = _
  rw [hodgeEndpoint_shiftZFiltration M.filtration_exhaustiveSeparatedDecreasing m,
    Module.finrank_baseChange]

/-- **Tate Twists Preserve and Reflect Weak Admissibility**. -/
theorem isWeaklyAdmissible_tateTwist_iff {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsUnramifiedPadicValuation p σ.toRingHom) :
    (tateTwist M hp m).IsWeaklyAdmissible v ↔ M.IsWeaklyAdmissible v := by
  have hstab : ∀ D' : Submodule K₀ D, (tateTwist M hp m).IsPhiNStable D' ↔ M.IsPhiNStable D' :=
    fun D' ↦ and_congr ⟨fun h x hx ↦ by
      have h1 := D'.smul_mem ((p : K₀) ^ m) (h x hx)
      have h2 : ((p : K₀) ^ m) • ((tateTwist M hp m).frobenius x) = M.frobenius x := by
        change ((p : K₀) ^ m) • (((p : K₀) ^ (-m)) • M.frobenius x) = M.frobenius x
        rw [smul_smul, ← zpow_add₀ hp, add_neg_cancel, zpow_zero, one_smul]
      rwa [h2] at h1, fun h x hx ↦ D'.smul_mem ((p : K₀) ^ (-m)) (h x hx)⟩ Iff.rfl
  have hsubEq : ∀ (D' : Submodule K₀ D) (h₁ h₂),
      (tateTwist M hp m).subobject D' h₁ = tateTwist (M.subobject D' h₂) hp m :=
    fun _ _ _ ↦ by ext x : 2 <;> rfl
  rw [FilteredPhiNModule.isWeaklyAdmissible_iff, FilteredPhiNModule.isWeaklyAdmissible_iff,
    newtonEndpoint_tateTwist M hp m hv, hodgeEndpoint_tateTwist M hp m]
  refine ⟨fun ⟨heq, hsub⟩ ↦ ⟨sub_left_inj.mp heq, fun D' hD' ↦ ?_⟩,
    fun ⟨heq, hsub⟩ ↦ ⟨congrArg (· - m * (Module.finrank K₀ D : ℤ)) heq, fun D' hD't ↦ ?_⟩⟩
  · have hle := hsub D' ((hstab D').mpr hD')
    rw [hsubEq D' _ hD', hodgeEndpoint_tateTwist, newtonEndpoint_tateTwist _ hp m hv] at hle; omega
  · rw [hsubEq D' hD't ((hstab D').mp hD't), hodgeEndpoint_tateTwist,
      newtonEndpoint_tateTwist _ hp m hv]; exact sub_le_sub_right (hsub D' ((hstab D').mp hD't)) _

end TateTwistFinDim

/-! #### 2B. Dual Filtered $(\varphi, N)$-Modules $D^\vee$ -/

/-- Dual filtration $\mathrm{Fil}^i(V^\vee) = (\mathrm{Fil}^{1 - i} V)^\perp$. -/
@[expose] def dualZFiltration {V : Type*} [AddCommGroup V] [Module K V]
    (F : ℤ → Submodule K V) (i : ℤ) : Submodule K (Module.Dual K V) := (F (1 - i)).dualAnnihilator

/-- If $(b, w)$ is a finite basis adapted to $F$, then $(b^\vee, -w)$ is adapted to $F^\vee$. -/
theorem isAdaptedZBasis_dualZFiltration {V I : Type*} [AddCommGroup V] [Module K V]
    [Finite I] [DecidableEq I] {F : ℤ → Submodule K V} {b : Module.Basis I K V} {w : I → ℤ}
    (hb : Submodule.IsAdaptedZBasis F b w) :
    Submodule.IsAdaptedZBasis (dualZFiltration F) b.dualBasis (fun s ↦ -w s) := by
  have _ := Fintype.ofFinite I
  rw [Submodule.isAdaptedZBasis_iff_repr]; intro i ψ
  rw [dualZFiltration, hb (1 - i), Submodule.mem_dualAnnihilator]
  refine ⟨fun h s hs ↦ ?_, fun h v hv ↦ ?_⟩
  · have hle : 1 - i ≤ w s := by omega
    simpa [Module.Basis.dualBasis_repr] using h (b s) (Submodule.subset_span ⟨s, hle, rfl⟩)
  · induction hv using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨s, hs, rfl⟩ := hx; simp only [Set.mem_ofPred_eq] at hs
      simpa [Module.Basis.dualBasis_repr] using h s (by omega)
    | zero => exact map_zero ψ
    | add _ _ _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul _ _ _ hx => rw [map_smul, hx, smul_zero]

private lemma map_dualMap_dualAnnihilator_eq {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] (ι : V₁ →ₗ[K] V₂) (P : Submodule K V₂) :
    P.dualAnnihilator.map ι.dualMap = (P.comap ι).dualAnnihilator := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun ψ hψ ↦
    (Submodule.mem_dualAnnihilator _).mpr fun x hx ↦
      (Submodule.mem_dualAnnihilator ψ).mp hψ (ι x) hx) fun η hη ↦ ?_
  have hker : LinearMap.ker (P.mkQ.comp ι) = P.comap ι := by
    ext x; simp [Submodule.Quotient.mk_eq_zero]
  obtain ⟨φ, rfl⟩ := LinearMap.mem_range.mp
    ((LinearMap.range_dualMap_eq_dualAnnihilator_ker (P.mkQ.comp ι)).symm ▸ hker.symm ▸ hη)
  refine Submodule.mem_map.mpr ⟨P.mkQ.dualMap φ, (Submodule.mem_dualAnnihilator _).mpr ?_, rfl⟩
  intro y hy; change φ (P.mkQ y) = 0
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero P).mpr hy, map_zero]

/-- Canonical $K$-linear comparison map $K \otimes_{K_0} D^\vee \to_K (K \otimes_{K_0} D)^\vee$. -/
@[expose] def dualBaseChangeMap : (K ⊗[K₀] Module.Dual K₀ D) →ₗ[K] Module.Dual K (K ⊗[K₀] D) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun c := c • (Module.Dual.baseChange K : Module.Dual K₀ D →ₗ[K₀] Module.Dual K (K ⊗[K₀] D))
      map_add' c₁ c₂ := LinearMap.ext fun _ ↦ add_smul c₁ c₂ _
      map_smul' c₁ c₂ := LinearMap.ext fun _ ↦ mul_smul c₁ c₂ _ }

private lemma dualBaseChangeMap_tmul (c a : K) (f : Module.Dual K₀ D) (x : D) :
    dualBaseChangeMap (K₀ := K₀) (K := K) (D := D) (c ⊗ₜ[K₀] f) (a ⊗ₜ[K₀] x) =
      c * (a * algebraMap K₀ K (f x)) := by
  change c * (Module.Dual.baseChange K f (a ⊗ₜ[K₀] x)) = _
  rw [Module.Dual.baseChange_apply_tmul, Algebra.smul_def, mul_comm (algebraMap K₀ K (f x)) a]

/-- Dual $\sigma$-semilinear Frobenius $(\varphi^\vee f)(x) = \sigma(f(\varphi^{-1} x))$. -/
@[expose] def dualFrobenius (φ : D ≃ₛₗ[σ.toRingHom] D) :
    Module.Dual K₀ D ≃ₛₗ[σ.toRingHom] Module.Dual K₀ D where
  toFun f := { toFun x := σ (f (φ.symm x)), map_add' _ _ := by rw [map_add, map_add, map_add]
               map_smul' a x := by
                 change σ (f (φ.symm (a • x))) = a * σ (f (φ.symm x))
                 rw [φ.symm.map_smulₛₗ, map_smul, smul_eq_mul, map_mul]; simp }
  invFun g := { toFun x := σ.symm (g (φ x)), map_add' _ _ := by rw [map_add, map_add, map_add]
                map_smul' a x := by
                  change σ.symm (g (φ (a • x))) = a * σ.symm (g (φ x))
                  rw [φ.map_smulₛₗ, map_smul, smul_eq_mul, map_mul]; simp }
  map_add' _ _ := by ext x; simp
  map_smul' a f := by ext x; change σ (a * f (φ.symm x)) = σ a * σ (f (φ.symm x)); rw [map_mul]
  left_inv f := LinearMap.ext fun x ↦ by
    change σ.symm (σ (f (φ.symm (φ x)))) = f x; rw [σ.symm_apply_apply, φ.symm_apply_apply]
  right_inv g := LinearMap.ext fun x ↦ by
    change σ (σ.symm (g (φ (φ.symm x)))) = g x; rw [σ.apply_symm_apply, φ.apply_symm_apply]

section DualFinDim
variable [FiniteDimensional K₀ D]

/-- Canonical $K$-linear equivalence $K \otimes_{K_0} D^\vee \simeq_K (K \otimes_{K_0} D)^\vee$. -/
@[expose] def dualBaseChangeEquiv : (K ⊗[K₀] Module.Dual K₀ D) ≃ₗ[K] Module.Dual K (K ⊗[K₀] D) :=
  LinearEquiv.ofBijective (dualBaseChangeMap (K₀ := K₀) (K := K) (D := D)) <| by
    let b := Module.finBasis K₀ D
    let bL := b.dualBasis.baseChange K; let bR := (b.baseChange K).dualBasis
    have heq : dualBaseChangeMap (K₀ := K₀) (K := K) (D := D) =
        (bL.equiv bR (Equiv.refl _)).toLinearMap := by
      apply bL.ext; intro i; rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Equiv.refl_apply]
      apply (b.baseChange K).ext; intro j; rw [Module.Basis.dualBasis_apply_self]; dsimp only [bL]
      rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_apply, dualBaseChangeMap_tmul,
        one_mul, one_mul, Module.Basis.dualBasis_apply_self]; by_cases hij : i = j <;> simp [hij]
    exact heq ▸ (bL.equiv bR (Equiv.refl _)).bijective

private lemma dualBaseChangeEquiv_natural {D₁ : Type*} [AddCommGroup D₁] [Module K₀ D₁]
    [FiniteDimensional K₀ D₁] (g : D₁ →ₗ[K₀] D) (z : K ⊗[K₀] Module.Dual K₀ D) :
    dualBaseChangeEquiv (K₀ := K₀) (K := K) (D := D₁) (g.dualMap.baseChange K z) =
      (g.baseChange K).dualMap (dualBaseChangeEquiv (K₀ := K₀) (K := K) (D := D) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul c f =>
    refine LinearMap.ext fun w ↦ ?_
    induction w using TensorProduct.inductionOn with
    | tmul a x =>
      change dualBaseChangeMap (c ⊗ₜ[K₀] (f.comp g)) (a ⊗ₜ[K₀] x) =
        dualBaseChangeMap (c ⊗ₜ[K₀] f) (a ⊗ₜ[K₀] g x)
      rw [dualBaseChangeMap_tmul, dualBaseChangeMap_tmul]; rfl
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]

/-- The **dual filtered $(\varphi, N)$-module** $D^\vee$ (Fontaine 1979, 1994). -/
@[expose] def dualPhiNModule (M : FilteredPhiNModule p K₀ σ K D) :
    FilteredPhiNModule p K₀ σ K (Module.Dual K₀ D) where
  frobenius := dualFrobenius M.frobenius; monodromy := -M.monodromy.dualMap
  filtration := Submodule.pullbackZFiltration
    (dualBaseChangeEquiv (K₀ := K₀) (K := K) (D := D)).toLinearMap (dualZFiltration M.filtration)
  monodromy_nilpotent := by
    obtain ⟨m, hm⟩ := M.monodromy_nilpotent
    have hpow : ∀ k : ℕ, ((-M.monodromy.dualMap) ^ k : Module.End K₀ (Module.Dual K₀ D)) =
        (-1 : K₀) ^ k • (M.monodromy ^ k).dualMap := fun k ↦ by
      induction k with
      | zero => ext f x; simp
      | succ k ih =>
        rw [pow_succ, ih, pow_succ, pow_succ']; ext f x
        change (-1 : K₀) ^ k * (-(f (M.monodromy ((M.monodromy ^ k) x)))) =
          (-1 : K₀) ^ k * (-1 : K₀) * f (M.monodromy ((M.monodromy ^ k) x)); ring
    exact ⟨m, by rw [hpow m, hm]; ext f x; simp⟩
  monodromy_frobenius f := by
    ext x
    have hN : M.frobenius.symm (M.monodromy x) = (p : K₀) • M.monodromy (M.frobenius.symm x) :=
      M.frobenius.injective <| by
        have h := M.monodromy_frobenius (M.frobenius.symm x); rw [M.frobenius.apply_symm_apply] at h
        rw [M.frobenius.apply_symm_apply, M.frobenius.map_smulₛₗ, h]; simp
    change -(σ (f (M.frobenius.symm (M.monodromy x)))) =
      (p : K₀) * σ (-(f (M.monodromy (M.frobenius.symm x))))
    rw [hN, map_smul, smul_eq_mul, map_mul, map_natCast, map_neg]; ring
  filtration_exhaustiveSeparatedDecreasing := by
    obtain ⟨_, _, hb⟩ := M.filtration_exhaustiveSeparatedDecreasing.exists_isAdaptedZBasis
    exact (isAdaptedZBasis_dualZFiltration hb).isExhaustiveSeparatedDecreasing.pullback_linearEquiv
      (dualBaseChangeEquiv (K₀ := K₀) (K := K) (D := D))

/-- **Dual Newton Endpoint Inversion**: $t_{N, v}(D^\vee) = -t_{N, v}(D)$. -/
theorem newtonEndpoint_dualPhiNModule (M : FilteredPhiNModule p K₀ σ K D)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom) :
    (dualPhiNModule M).newtonEndpoint v = -M.newtonEndpoint v := by
  let b := Module.finBasis K₀ D; let bDual := b.dualBasis
  rw [FilteredPhiNModule.newtonEndpoint_def, FilteredPhiNModule.newtonEndpoint_def,
    (dualPhiNModule M).frobenius.newtonEndpoint_eq_basis hv bDual,
    M.frobenius.newtonEndpoint_eq_basis hv b,
    Module.Basis.newtonEndpoint_def, Module.Basis.newtonEndpoint_def]
  have hprod : b.semilinearToMatrix M.frobenius.toLinearMap *
      (bDual.semilinearToMatrix (dualPhiNModule M).frobenius.toLinearMap).transpose = 1 := by
    ext i k; rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ j, σ (b.repr (M.frobenius.symm (b k)) j) * b.repr (M.frobenius (b j)) i =
        b.repr (M.frobenius (M.frobenius.symm (b k))) i := by
      conv_rhs => rw [← b.sum_repr (M.frobenius.symm (b k)), map_sum, map_sum,
        ← Finsupp.applyAddHom_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finsupp.applyAddHom_apply, M.frobenius.map_smulₛₗ, map_smul, Finsupp.smul_apply,
        smul_eq_mul]; rfl
    have hterm : ∀ j, b.semilinearToMatrix M.frobenius.toLinearMap i j *
        (bDual.semilinearToMatrix (dualPhiNModule M).frobenius.toLinearMap).transpose j k =
        σ (b.repr (M.frobenius.symm (b k)) j) * b.repr (M.frobenius (b j)) i := fun j ↦ by
      rw [Matrix.transpose_apply, Module.Basis.semilinearToMatrix_apply,
        Module.Basis.semilinearToMatrix_apply]
      change b.repr (M.frobenius (b j)) i * bDual.repr (dualFrobenius M.frobenius (bDual j)) k = _
      rw [Module.Basis.dualBasis_repr]
      change b.repr (M.frobenius (b j)) i * σ (b.dualBasis j (M.frobenius.symm (b k))) = _
      rw [Module.Basis.dualBasis_apply, mul_comm]
    simp_rw [hterm]; rw [hsum, M.frobenius.apply_symm_apply, b.repr_self, Finsupp.single_apply]
    by_cases hki : k = i <;> simp [hki, Ne.symm]
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  have hadd := v.intVal_mul_of_ne_zero (b.det_semilinearToMatrix_ne_zero M.frobenius)
    (bDual.det_semilinearToMatrix_ne_zero (dualPhiNModule M).frobenius)
  rw [hdet, v.intVal_one] at hadd; omega

/-- **Dual Hodge Endpoint Inversion**: $t_H(D^\vee) = -t_H(D)$. -/
@[simp] theorem hodgeEndpoint_dualPhiNModule (M : FilteredPhiNModule p K₀ σ K D) :
    (dualPhiNModule M).hodgeEndpoint = -M.hodgeEndpoint := by
  rw [FilteredPhiNModule.hodgeEndpoint_def, FilteredPhiNModule.hodgeEndpoint_def]
  change Submodule.hodgeEndpoint (Submodule.pullbackZFiltration
    (dualBaseChangeEquiv (K₀ := K₀) (K := K) (D := D)).toLinearMap
    (dualZFiltration M.filtration)) = _
  rw [Submodule.hodgeEndpoint_pullback_linearEquiv]
  obtain ⟨b, w, hb⟩ := M.filtration_exhaustiveSeparatedDecreasing.exists_isAdaptedZBasis
  rw [(isAdaptedZBasis_dualZFiltration hb).hodgeEndpoint_eq_sum, hb.hodgeEndpoint_eq_sum,
    Finset.sum_neg_distrib]

private lemma dualPhiNModule_filtration_map (M : FilteredPhiNModule p K₀ σ K D)
    (W : Submodule K₀ D) (hW : M.IsPhiNStable W) (i : ℤ) :
    ((dualPhiNModule M).filtration i).map (W.subtype.dualMap.baseChange K) =
      (dualPhiNModule (M.subobject W hW)).filtration i := by
  let eD := dualBaseChangeEquiv (K₀ := K₀) (K := K) (D := D)
  let eW := dualBaseChangeEquiv (K₀ := K₀) (K := K) (D := W)
  have hpush : (((dualPhiNModule M).filtration i).map (W.subtype.dualMap.baseChange K)).map
      eW.toLinearMap = ((dualPhiNModule (M.subobject W hW)).filtration i).map eW.toLinearMap := by
    change (((Submodule.pullbackZFiltration eD.toLinearMap (dualZFiltration M.filtration) i).map
        (W.subtype.dualMap.baseChange K)).map eW.toLinearMap) =
      (Submodule.pullbackZFiltration eW.toLinearMap
        (dualZFiltration (M.subobject W hW).filtration) i).map eW.toLinearMap
    rw [Submodule.pullbackZFiltration_apply, Submodule.pullbackZFiltration_apply,
      ← Submodule.map_comp, show eW.toLinearMap.comp (W.subtype.dualMap.baseChange K) =
        (W.subtype.baseChange K).dualMap.comp eD.toLinearMap from
          LinearMap.ext fun z ↦ dualBaseChangeEquiv_natural W.subtype z,
      Submodule.map_comp, Submodule.map_comap_eq_self (by rw [LinearEquiv.range]; exact le_top),
      Submodule.map_comap_eq_self (by rw [LinearEquiv.range]; exact le_top), dualZFiltration,
      dualZFiltration, FilteredPhiNModule.subobject_filtration, Submodule.pullbackZFiltration_apply]
    exact map_dualMap_dualAnnihilator_eq (W.subtype.baseChange K) (M.filtration (1 - i))
  have hcom := congrArg (Submodule.comap eW.toLinearMap) hpush
  rwa [Submodule.comap_map_eq_of_injective eW.injective,
    Submodule.comap_map_eq_of_injective eW.injective] at hcom

/-- **Duality Preserves Weak Admissibility** (Fontaine 1979, 1994). -/
theorem isWeaklyAdmissible_dualPhiNModule {M : FilteredPhiNModule p K₀ σ K D}
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsSigmaInvariant σ.toRingHom)
    (hM : M.IsWeaklyAdmissible v) : (dualPhiNModule M).IsWeaklyAdmissible v := by
  rw [FilteredPhiNModule.isWeaklyAdmissible_iff] at hM ⊢
  refine ⟨by rw [newtonEndpoint_dualPhiNModule M hv, hodgeEndpoint_dualPhiNModule M, hM.1],
    fun U hU ↦ ?_⟩
  let W : Submodule K₀ D := U.dualCoannihilator
  have hW : M.IsPhiNStable W :=
    ⟨fun x hx ↦ (Submodule.mem_dualCoannihilator _).mpr fun f hf ↦ by
      obtain ⟨g, hgU, rfl⟩ := Submodule.mem_map.mp
        (((dualPhiNModule M).map_frobenius_eq_self hU).symm ▸ hf)
      change σ (g (M.frobenius.symm (M.frobenius x))) = 0
      rw [M.frobenius.symm_apply_apply, (Submodule.mem_dualCoannihilator x).mp hx g hgU, map_zero],
     fun x hx ↦ (Submodule.mem_dualCoannihilator _).mpr fun f hf ↦
      neg_eq_zero.mp ((Submodule.mem_dualCoannihilator x).mp hx _ (hU.2 f hf))⟩
  have hπ_surj := LinearMap.dualMap_surjective_of_injective W.injective_subtype
  have hex : Function.Exact U.subtype W.subtype.dualMap := LinearMap.exact_iff.mpr
    (((Submodule.dualRestrict_ker_eq_dualAnnihilator W).trans
      Subspace.dualCoannihilator_dualAnnihilator_eq).trans (Submodule.range_subtype U).symm)
  have hN_add : (dualPhiNModule M).newtonEndpoint v =
      ((dualPhiNModule M).subobject U hU).newtonEndpoint v +
        (dualPhiNModule (M.subobject W hW)).newtonEndpoint v :=
    LinearEquiv.newtonEndpoint_eq_add_of_exact hv U.injective_subtype hπ_surj hex
      (fun x ↦ by
        rw [FilteredPhiNModule.subobject_frobenius]
        exact ((dualPhiNModule M).coe_restrictFrobenius U hU x).symm)
      fun f ↦ LinearMap.ext fun x ↦ by
        change σ (f (M.frobenius.symm x.1)) = σ (f (((M.restrictFrobenius W hW).symm x : W) : D))
        rw [show (((M.restrictFrobenius W hW).symm x : W) : D) = M.frobenius.symm x.1 from
          M.frobenius.injective <| by
            rw [M.frobenius.apply_symm_apply, ← M.coe_restrictFrobenius W hW,
              LinearEquiv.apply_symm_apply]]
  have hH_add := hodgeEndpoint_add_of_strict_exact U.injective_subtype hπ_surj hex
    (M₁ := (dualPhiNModule M).subobject U hU) (M := dualPhiNModule M)
    (M₂ := dualPhiNModule (M.subobject W hW))
    (fun i ↦ by rw [FilteredPhiNModule.subobject_filtration, Submodule.pullbackZFiltration_apply])
    (dualPhiNModule_filtration_map M W hW)
  rw [newtonEndpoint_dualPhiNModule M hv,
    newtonEndpoint_dualPhiNModule (M.subobject W hW) hv] at hN_add
  rw [hodgeEndpoint_dualPhiNModule M, hodgeEndpoint_dualPhiNModule (M.subobject W hW)] at hH_add
  have := hM.2 W hW; omega

end DualFinDim

/-! #### 2C. Direct Sums $M_1 \oplus M_2$ -/

section DirectSumSection
variable {D₁ D₂ : Type*} [AddCommGroup D₁] [Module K₀ D₁] [AddCommGroup D₂] [Module K₀ D₂]

private lemma exact_inl_snd_pair : Function.Exact (LinearMap.inl K₀ D₁ D₂)
    (LinearMap.snd K₀ D₁ D₂) := LinearMap.exact_iff.mpr <| by ext ⟨x, y⟩; simp [eq_comm]

section DirectSumFinDim
variable [FiniteDimensional K₀ D₁] [FiniteDimensional K₀ D₂]

private lemma isAdaptedZBasis_prod {V₁ V₂ I₁ I₂ : Type*} [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] {F₁ : ℤ → Submodule K V₁} {F₂ : ℤ → Submodule K V₂}
    {b₁ : Module.Basis I₁ K V₁} {b₂ : Module.Basis I₂ K V₂} {w₁ : I₁ → ℤ} {w₂ : I₂ → ℤ}
    (hb₁ : Submodule.IsAdaptedZBasis F₁ b₁ w₁) (hb₂ : Submodule.IsAdaptedZBasis F₂ b₂ w₂) :
    Submodule.IsAdaptedZBasis (fun i ↦ (F₁ i).prod (F₂ i)) (b₁.prod b₂) (Sum.elim w₁ w₂) := by
  rw [Submodule.isAdaptedZBasis_iff_repr]; intro i z
  rw [Submodule.mem_prod, (Submodule.isAdaptedZBasis_iff_repr b₁ w₁).mp hb₁,
    (Submodule.isAdaptedZBasis_iff_repr b₂ w₂).mp hb₂]
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr,
    Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr]

/-- Direct sum $M_1 \oplus M_2$ of two filtered $(\varphi, N)$-modules on $D_1 \times D_2$. -/
@[expose] def directSumPhiNModule (M₁ : FilteredPhiNModule p K₀ σ K D₁)
    (M₂ : FilteredPhiNModule p K₀ σ K D₂) : FilteredPhiNModule p K₀ σ K (D₁ × D₂) where
  frobenius :=
    { toFun x := (M₁.frobenius x.1, M₂.frobenius x.2)
      invFun y := (M₁.frobenius.symm y.1, M₂.frobenius.symm y.2)
      map_add' x y := Prod.ext (map_add _ x.1 y.1) (map_add _ x.2 y.2)
      map_smul' c x := Prod.ext (M₁.frobenius.map_smulₛₗ c x.1) (M₂.frobenius.map_smulₛₗ c x.2)
      left_inv x := Prod.ext (M₁.frobenius.symm_apply_apply x.1) (M₂.frobenius.symm_apply_apply x.2)
      right_inv y :=
        Prod.ext (M₁.frobenius.apply_symm_apply y.1) (M₂.frobenius.apply_symm_apply y.2) }
  monodromy := M₁.monodromy.prodMap M₂.monodromy
  filtration := Submodule.pullbackZFiltration (TensorProduct.prodRight K₀ K K D₁ D₂).toLinearMap
    (fun i ↦ (M₁.filtration i).prod (M₂.filtration i))
  monodromy_nilpotent := by
    obtain ⟨m₁, hm₁⟩ := M₁.monodromy_nilpotent; obtain ⟨m₂, hm₂⟩ := M₂.monodromy_nilpotent
    have hpow : ∀ k : ℕ, (M₁.monodromy.prodMap M₂.monodromy) ^ k =
        (M₁.monodromy ^ k).prodMap (M₂.monodromy ^ k) := fun k ↦ by
      induction k with
      | zero => exact LinearMap.ext fun _ ↦ rfl
      | succ k ih => rw [pow_succ', pow_succ', pow_succ', ih]; exact LinearMap.ext fun _ ↦ rfl
    refine ⟨m₁ + m₂, ?_⟩
    rw [hpow, pow_add, hm₁, zero_mul, pow_add, hm₂, mul_zero]; exact LinearMap.ext fun _ ↦ rfl
  monodromy_frobenius x := Prod.ext (M₁.monodromy_frobenius x.1) (M₂.monodromy_frobenius x.2)
  filtration_exhaustiveSeparatedDecreasing := by
    obtain ⟨b₁, w₁, hb₁⟩ := M₁.filtration_exhaustiveSeparatedDecreasing.exists_isAdaptedZBasis
    obtain ⟨b₂, w₂, hb₂⟩ := M₂.filtration_exhaustiveSeparatedDecreasing.exists_isAdaptedZBasis
    exact (isAdaptedZBasis_prod hb₁ hb₂).isExhaustiveSeparatedDecreasing.pullback_linearEquiv _

/-- Adapted basis of a direct sum $M_1 \oplus M_2$ from adapted bases of $M_1$ and $M_2$. -/
theorem isAdaptedZBasis_directSumPhiNModule {I₁ I₂ : Type*}
    {M₁ : FilteredPhiNModule p K₀ σ K D₁} {M₂ : FilteredPhiNModule p K₀ σ K D₂}
    {b₁ : Module.Basis I₁ K (K ⊗[K₀] D₁)} {b₂ : Module.Basis I₂ K (K ⊗[K₀] D₂)}
    {w₁ : I₁ → ℤ} {w₂ : I₂ → ℤ} (hb₁ : Submodule.IsAdaptedZBasis M₁.filtration b₁ w₁)
    (hb₂ : Submodule.IsAdaptedZBasis M₂.filtration b₂ w₂) :
    Submodule.IsAdaptedZBasis (directSumPhiNModule M₁ M₂).filtration
      ((b₁.prod b₂).map (TensorProduct.prodRight K₀ K K D₁ D₂).symm) (Sum.elim w₁ w₂) := by
  let eP := TensorProduct.prodRight K₀ K K D₁ D₂
  rw [Submodule.isAdaptedZBasis_iff_repr]; intro i z
  change eP z ∈ (M₁.filtration i).prod (M₂.filtration i) ↔ _
  rw [(Submodule.isAdaptedZBasis_iff_repr (b₁.prod b₂) (Sum.elim w₁ w₂)).mp
    (isAdaptedZBasis_prod hb₁ hb₂)]
  simp only [Module.Basis.map_repr, LinearEquiv.symm_symm, LinearEquiv.trans_apply]; rfl

private lemma directSum_filtration_exact (M₁ : FilteredPhiNModule p K₀ σ K D₁)
    (M₂ : FilteredPhiNModule p K₀ σ K D₂) (i : ℤ) :
    ((directSumPhiNModule M₁ M₂).filtration i).comap ((LinearMap.inl K₀ D₁ D₂).baseChange K) =
        M₁.filtration i ∧
      ((directSumPhiNModule M₁ M₂).filtration i).map ((LinearMap.snd K₀ D₁ D₂).baseChange K) =
        M₂.filtration i := by
  let eP := TensorProduct.prodRight K₀ K K D₁ D₂
  have h1 : ∀ z, eP ((LinearMap.inl K₀ D₁ D₂).baseChange K z) = (z, 0) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul c x => change eP (c ⊗ₜ[K₀] (x, 0)) = (c ⊗ₜ[K₀] x, 0); simp [eP]
    | add _ _ ha hb => rw [map_add, map_add, ha, hb, Prod.mk_add_mk, add_zero]
  have h2 : ∀ z, (LinearMap.snd K₀ D₁ D₂).baseChange K z = (eP z).2 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul c xy => change c ⊗ₜ[K₀] xy.2 = (eP (c ⊗ₜ[K₀] xy)).2; simp [eP]
    | add _ _ ha hb => rw [map_add, map_add, ha, hb]; rfl
  refine ⟨by ext z; change eP _ ∈ (M₁.filtration i).prod (M₂.filtration i) ↔ _
             rw [h1 z, Submodule.mem_prod]; exact ⟨(·.1), fun h ↦ ⟨h, (M₂.filtration i).zero_mem⟩⟩,
          by ext w; simp only [Submodule.mem_map]
             refine ⟨by rintro ⟨z, hz, rfl⟩; rw [h2 z]; exact hz.2, fun hw ↦ ⟨eP.symm (0, w), ?_,
               by rw [h2, eP.apply_symm_apply]⟩⟩
             change eP (eP.symm (0, w)) ∈ (M₁.filtration i).prod (M₂.filtration i)
             rw [eP.apply_symm_apply]; exact ⟨(M₁.filtration i).zero_mem, hw⟩⟩

/-- **Newton Endpoint Additivity for Direct Sums**: $t_N(M_1 \oplus M_2) = t_N(M_1) + t_N(M_2)$. -/
theorem newtonEndpoint_directSumPhiNModule (M₁ : FilteredPhiNModule p K₀ σ K D₁)
    (M₂ : FilteredPhiNModule p K₀ σ K D₂) {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom) :
    (directSumPhiNModule M₁ M₂).newtonEndpoint v = M₁.newtonEndpoint v + M₂.newtonEndpoint v :=
  LinearEquiv.newtonEndpoint_eq_add_of_exact hv (ι := LinearMap.inl K₀ D₁ D₂)
    (π := LinearMap.snd K₀ D₁ D₂) (LinearMap.inl_injective (R := K₀)) (fun y ↦ ⟨(0, y), rfl⟩)
    exact_inl_snd_pair (φ₁ := M₁.frobenius) (φ := (directSumPhiNModule M₁ M₂).frobenius)
    (φ₂ := M₂.frobenius) (fun _ ↦ Prod.ext rfl (map_zero M₂.frobenius)) (fun _ ↦ rfl)

/-- **Hodge Endpoint Additivity for Direct Sums**: $t_H(M_1 \oplus M_2) = t_H(M_1) + t_H(M_2)$. -/
@[simp] theorem hodgeEndpoint_directSumPhiNModule (M₁ : FilteredPhiNModule p K₀ σ K D₁)
    (M₂ : FilteredPhiNModule p K₀ σ K D₂) :
    (directSumPhiNModule M₁ M₂).hodgeEndpoint = M₁.hodgeEndpoint + M₂.hodgeEndpoint :=
  hodgeEndpoint_add_of_strict_exact (LinearMap.inl_injective (R := K₀)) (fun y ↦ ⟨(0, y), rfl⟩)
    exact_inl_snd_pair (fun i ↦ (directSum_filtration_exact M₁ M₂ i).1)
    (fun i ↦ (directSum_filtration_exact M₁ M₂ i).2)

/-- **Direct Sums Preserve Weak Admissibility**. -/
theorem isWeaklyAdmissible_directSumPhiNModule {M₁ : FilteredPhiNModule p K₀ σ K D₁}
    {M₂ : FilteredPhiNModule p K₀ σ K D₂} {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom) (hM₁ : M₁.IsWeaklyAdmissible v)
    (hM₂ : M₂.IsWeaklyAdmissible v) : (directSumPhiNModule M₁ M₂).IsWeaklyAdmissible v :=
  FilteredPhiNModule.isWeaklyAdmissible_of_strict_exact hv (LinearMap.inl_injective (R := K₀))
    (fun y ↦ ⟨(0, y), rfl⟩) exact_inl_snd_pair (fun _ ↦ Prod.ext rfl (map_zero M₂.frobenius))
    (fun _ ↦ rfl) (fun _ ↦ Prod.ext rfl (map_zero M₂.monodromy)) (fun _ ↦ rfl)
    (fun i ↦ (directSum_filtration_exact M₁ M₂ i).1)
    (fun i ↦ (directSum_filtration_exact M₁ M₂ i).2) hM₁ hM₂

end DirectSumFinDim
end DirectSumSection

/-! #### 2D. Polarization Pairings $D^c \cong D^\vee(1 - n)$ -/

section PolarizationSection
variable {D_c : Type*} [AddCommGroup D_c] [Module K₀ D_c] [FiniteDimensional K₀ D]

/-- A polarization pairing $B : D^c \to_{K_0} D^\vee$ of weight $1 - n$ ($n = \dim_{K_0} D$). -/
@[expose] def IsPolarizationPairing (M_c : FilteredPhiNModule p K₀ σ K D_c)
    (M : FilteredPhiNModule p K₀ σ K D) (B : D_c →ₗ[K₀] Module.Dual K₀ D) : Prop :=
  Function.Bijective B ∧
    (∀ (x : D_c) (y : D), B (M_c.frobenius x) (M.frobenius y) =
      (p : K₀) ^ ((Module.finrank K₀ D : ℤ) - 1) * σ (B x y)) ∧
    (∀ (x : D_c) (y : D), B (M_c.monodromy x) y + B x (M.monodromy y) = 0) ∧
    (∀ i : ℤ, (M_c.filtration i).map
        ((dualBaseChangeEquiv (K₀ := K₀) (K := K) (D := D)).toLinearMap.comp (B.baseChange K)) =
      (M.filtration ((Module.finrank K₀ D : ℤ) - i)).dualAnnihilator)

/-- Every polarization pairing $B$ induces an isomorphism $D^c \simeq D^\vee(1 - n)$. -/
@[expose] def isoOfPolarizationPairing {M_c : FilteredPhiNModule p K₀ σ K D_c}
    {M : FilteredPhiNModule p K₀ σ K D} (hp : (p : K₀) ≠ 0)
    {B : D_c →ₗ[K₀] Module.Dual K₀ D} (hB : IsPolarizationPairing M_c M B) :
    FilteredPhiNIso M_c (tateTwist (dualPhiNModule M) hp (1 - (Module.finrank K₀ D : ℤ))) where
  toLinearEquiv := LinearEquiv.ofBijective B hB.1
  map_frobenius x := by
    ext y; have h := hB.2.1 x (M.frobenius.symm y); rw [M.frobenius.apply_symm_apply] at h
    change B (M_c.frobenius x) y =
      ((p : K₀) ^ (-(1 - (Module.finrank K₀ D : ℤ)))) * σ (B x (M.frobenius.symm y))
    rwa [show -(1 - (Module.finrank K₀ D : ℤ)) = (Module.finrank K₀ D : ℤ) - 1 by ring]
  map_monodromy x := by ext y; exact eq_neg_of_add_eq_zero_left (hB.2.2.1 x y)
  map_filtration i := by
    let eD := dualBaseChangeEquiv (K₀ := K₀) (K := K) (D := D)
    have hpush : ((M_c.filtration i).map (B.baseChange K)).map eD.toLinearMap =
        ((tateTwist (dualPhiNModule M) hp (1 - (Module.finrank K₀ D : ℤ))).filtration i).map
          eD.toLinearMap := by
      change ((M_c.filtration i).map (B.baseChange K)).map eD.toLinearMap =
        (Submodule.pullbackZFiltration eD.toLinearMap (dualZFiltration M.filtration)
          (i + (1 - (Module.finrank K₀ D : ℤ)))).map eD.toLinearMap
      rw [Submodule.pullbackZFiltration_apply, ← Submodule.map_comp, hB.2.2.2 i,
        Submodule.map_comap_eq_self (by rw [LinearEquiv.range]; exact le_top), dualZFiltration,
        show 1 - (i + (1 - (Module.finrank K₀ D : ℤ))) = (Module.finrank K₀ D : ℤ) - i by ring]
    have hcom := congrArg (Submodule.comap eD.toLinearMap) hpush
    rwa [Submodule.comap_map_eq_of_injective eD.injective,
      Submodule.comap_map_eq_of_injective eD.injective] at hcom

section PolCorollaries
variable {M_c : FilteredPhiNModule p K₀ σ K D_c} {M : FilteredPhiNModule p K₀ σ K D}
  {v : AddValuation K₀ (WithTop ℤ)}

/-- **Polarization Isomorphisms Preserve Weak Admissibility**. -/
theorem isWeaklyAdmissible_of_polarizationIso [FiniteDimensional K₀ D_c] {hp : (p : K₀) ≠ 0}
    (e : FilteredPhiNIso M_c (tateTwist (dualPhiNModule M) hp (1 - (Module.finrank K₀ D : ℤ))))
    (hv : v.IsUnramifiedPadicValuation p σ.toRingHom) (hM : M.IsWeaklyAdmissible v) :
    M_c.IsWeaklyAdmissible v :=
  (e.isWeaklyAdmissible_iff hv.isSigmaInvariant).mpr <|
    (isWeaklyAdmissible_tateTwist_iff (dualPhiNModule M) hp _ hv).mpr
      (isWeaklyAdmissible_dualPhiNModule hv.isSigmaInvariant hM)

/-- **Polarization Pairings Preserve Weak Admissibility**. -/
theorem isWeaklyAdmissible_of_polarizationPairing [FiniteDimensional K₀ D_c] (hp : (p : K₀) ≠ 0)
    {B : D_c →ₗ[K₀] Module.Dual K₀ D} (hB : IsPolarizationPairing M_c M B)
    (hv : v.IsUnramifiedPadicValuation p σ.toRingHom) (hM : M.IsWeaklyAdmissible v) :
    M_c.IsWeaklyAdmissible v :=
  isWeaklyAdmissible_of_polarizationIso (isoOfPolarizationPairing hp hB) hv hM

/-- **Polarized Hodge Endpoint Sum Law**: $t_H(D^c) + t_H(D) = n(n - 1)$. -/
theorem hodgeEndpoint_add_of_polarizationIso {hp : (p : K₀) ≠ 0}
    (e : FilteredPhiNIso M_c (tateTwist (dualPhiNModule M) hp (1 - (Module.finrank K₀ D : ℤ)))) :
    M_c.hodgeEndpoint + M.hodgeEndpoint =
      (Module.finrank K₀ D : ℤ) * ((Module.finrank K₀ D : ℤ) - 1) := by
  rw [e.hodgeEndpoint_eq, hodgeEndpoint_tateTwist, hodgeEndpoint_dualPhiNModule,
    Subspace.dual_finrank_eq]; ring
/-- **Polarized Newton Endpoint Sum Law**: $t_{N, v}(D^c) + t_{N, v}(D) = n(n - 1)$. -/
theorem newtonEndpoint_add_of_polarizationIso [FiniteDimensional K₀ D_c] {hp : (p : K₀) ≠ 0}
    (e : FilteredPhiNIso M_c (tateTwist (dualPhiNModule M) hp (1 - (Module.finrank K₀ D : ℤ))))
    (hv : v.IsUnramifiedPadicValuation p σ.toRingHom) :
    M_c.newtonEndpoint v + M.newtonEndpoint v =
      (Module.finrank K₀ D : ℤ) * ((Module.finrank K₀ D : ℤ) - 1) := by
  rw [e.newtonEndpoint_eq hv.isSigmaInvariant, newtonEndpoint_tateTwist _ hp _ hv,
    newtonEndpoint_dualPhiNModule M hv.isSigmaInvariant, Subspace.dual_finrank_eq]; ring
/-- **Automatic Endpoint Equality for Self-Polarized Modules**: $t_H = t_{N, v} = n(n - 1)/2$. -/
theorem newtonEndpoint_eq_hodgeEndpoint_of_selfPolarized {hp : (p : K₀) ≠ 0}
    (e : FilteredPhiNIso M (tateTwist (dualPhiNModule M) hp (1 - (Module.finrank K₀ D : ℤ))))
    (hv : v.IsUnramifiedPadicValuation p σ.toRingHom) :
    M.hodgeEndpoint = ((Module.finrank K₀ D : ℤ) * ((Module.finrank K₀ D : ℤ) - 1)) / 2 ∧
      M.newtonEndpoint v = ((Module.finrank K₀ D : ℤ) * ((Module.finrank K₀ D : ℤ) - 1)) / 2 ∧
      M.newtonEndpoint v = M.hodgeEndpoint := by
  have := hodgeEndpoint_add_of_polarizationIso e
  have := newtonEndpoint_add_of_polarizationIso e hv; omega

end PolCorollaries
end PolarizationSection

/-! #### 2E. Rank-One Crystalline Classification -/

/-- Every $1$-dimensional module is crystalline, isomorphic to `rankOne`, and WA iff $v(c)=t_H$. -/
theorem rankOne_iso_of_finrank_eq_one [FiniteDimensional K₀ D] (M : FilteredPhiNModule p K₀ σ K D)
    (hdim : Module.finrank K₀ D = 1) {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom) :
    M.IsCrystalline ∧ ∃ c : K₀ˣ,
      Nonempty (FilteredPhiNIso M (FilteredPhiNModule.rankOne p K₀ σ K c M.hodgeEndpoint)) ∧
      (M.IsWeaklyAdmissible v ↔ v.intVal (c : K₀) = M.hodgeEndpoint) := by
  have hcris := FilteredPhiNModule.isCrystalline_of_finrank_le_one M (le_of_eq hdim)
  let b := Module.finBasisOfFinrankEq K₀ D hdim; set c₀ : K₀ := b.repr (M.frobenius (b 0)) 0
  have hact : ∀ x : D, M.frobenius x = (c₀ * σ (b.repr x 0)) • b 0 := fun x ↦ by
    have hx : x = b.repr x 0 • b 0 := by simpa [Fin.sum_univ_one] using (b.sum_repr x).symm
    have hb0 : M.frobenius (b 0) = c₀ • b 0 := by
      simpa [Fin.sum_univ_one, c₀] using (b.sum_repr (M.frobenius (b 0))).symm
    conv_lhs => rw [hx, M.frobenius.map_smulₛₗ, hb0, smul_smul, mul_comm]
    rfl
  let c : K₀ˣ := Units.mk0 c₀ fun h0 ↦ b.ne_zero 0 <| M.frobenius.injective <| by
    rw [hact (b 0), h0, zero_mul, zero_smul, map_zero]
  let e : D ≃ₗ[K₀] K₀ :=
    { toFun x := b.repr x 0, map_add' _ _ := by simp, map_smul' _ _ := by simp, invFun a := a • b 0,
      left_inv x := by simpa [Fin.sum_univ_one] using b.sum_repr x, right_inv _ := by simp }
  let iso : FilteredPhiNIso M (FilteredPhiNModule.rankOne p K₀ σ K c M.hodgeEndpoint) :=
    { toLinearEquiv := e,
      map_frobenius x := by
        change b.repr (M.frobenius x) 0 = (c : K₀) * σ (b.repr x 0)
        rw [hact x, map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
          Finsupp.single_eq_same]; rfl
      map_monodromy x := by
        rw [FilteredPhiNModule.isCrystalline_iff.mp hcris, LinearMap.zero_apply, map_zero]
        exact (LinearMap.zero_apply _).symm
      map_filtration i := by
        obtain ⟨bK, wK, hbK⟩ := M.filtration_exhaustiveSeparatedDecreasing.exists_isAdaptedZBasis
        have hdimK : Module.finrank K (K ⊗[K₀] D) = 1 := by rw [Module.finrank_baseChange, hdim]
        let z0 : Fin (Module.finrank K (K ⊗[K₀] D)) := ⟨0, by omega⟩
        have hall0 : ∀ s, s = z0 := fun s ↦ Fin.ext (by have := s.2; omega)
        have hw0 : M.hodgeEndpoint = wK z0 := by
          rw [FilteredPhiNModule.hodgeEndpoint_def, hbK.hodgeEndpoint_eq_sum]
          exact Finset.sum_eq_single z0 (fun s _ hs ↦ absurd (hall0 s) hs)
            (fun h ↦ absurd (Finset.mem_univ _) h)
        rw [show M.filtration i = Submodule.stepZFiltration K (K ⊗[K₀] D) M.hodgeEndpoint i by
          rw [hbK i, Submodule.stepZFiltration_apply, hw0]; split_ifs with hi
          · rw [Submodule.eq_top_iff_forall_basis_mem (b := bK)]
            exact fun s ↦ hall0 s ▸ Submodule.subset_span (Set.mem_image_of_mem bK hi)
          · rw [Submodule.span_eq_bot]; rintro _ ⟨s, hs, rfl⟩; exact absurd (hall0 s ▸ hs) hi,
          ← baseChange_toLinearMap_eq]
        exact map_stepZFiltration_equiv (e.baseChange K₀ K D K₀) M.hodgeEndpoint i }
  exact ⟨hcris, c, ⟨iso⟩, (iso.isWeaklyAdmissible_iff hv).trans
    (FilteredPhiNModule.isWeaklyAdmissible_rankOne_iff p σ K c _ hv)⟩

/-- Classification of rank-one crystalline filtered $\varphi$-modules up to isomorphism. -/
theorem rankOne_iso_iff (c₁ c₂ : K₀ˣ) (h₁ h₂ : ℤ) :
    Nonempty (FilteredPhiNIso (FilteredPhiNModule.rankOne p K₀ σ K c₁ h₁)
        (FilteredPhiNModule.rankOne p K₀ σ K c₂ h₂)) ↔
      h₁ = h₂ ∧ ∃ u : K₀ˣ, (c₂ : K₀) * σ (u : K₀) = (u : K₀) * (c₁ : K₀) := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨rfl, u, hu⟩ ↦ ?_⟩
  · have hh : h₁ = h₂ := by
      have hH := e.hodgeEndpoint_eq
      rwa [FilteredPhiNModule.hodgeEndpoint_rankOne, FilteredPhiNModule.hodgeEndpoint_rankOne] at hH
    set u₀ : K₀ := e.toLinearEquiv 1
    refine ⟨hh, Units.mk0 u₀ fun h0 ↦
      one_ne_zero (e.toLinearEquiv.injective (h0.trans (map_zero _).symm)), ?_⟩
    have hf := e.map_frobenius 1; change e.toLinearEquiv ((c₁ : K₀) * σ 1) = (c₂ : K₀) * σ u₀ at hf
    rw [σ.map_one, mul_one, show e.toLinearEquiv (c₁ : K₀) = (c₁ : K₀) * u₀ by
      simpa [u₀, smul_eq_mul] using e.toLinearEquiv.map_smul (c₁ : K₀) 1] at hf
    dsimp [Units.mk0]; linear_combination -hf
  · let eLin : K₀ ≃ₗ[K₀] K₀ :=
      { toFun x := (u : K₀) * x, invFun y := ((u⁻¹ : K₀ˣ) : K₀) * y, map_add' _ _ := mul_add _ _ _,
        map_smul' _ _ := by simp only [smul_eq_mul, RingHom.id_apply]; ring,
        left_inv _ := by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul],
        right_inv _ := by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul] }
    exact ⟨{
      toLinearEquiv := eLin
      map_monodromy _ := by change eLin 0 = 0; exact map_zero eLin
      map_frobenius x := by
        change (u : K₀) * ((c₁ : K₀) * σ x) = (c₂ : K₀) * σ ((u : K₀) * x)
        rw [map_mul, ← mul_assoc, ← hu, mul_assoc]
      map_filtration i := by
        rw [← baseChange_toLinearMap_eq]
        exact map_stepZFiltration_equiv (eLin.baseChange K₀ K K₀ K₀) h₁ i }⟩

/-- **Fontaine's Rank-One Uniqueness**: $v_p(\varphi) = h_0$ determines $1$-dim WA modules. -/
theorem rankOne_iso_of_weaklyAdmissible_of_unitCoboundary
    {D₁ D₂ : Type*} [AddCommGroup D₁] [Module K₀ D₁] [FiniteDimensional K₀ D₁]
    [AddCommGroup D₂] [Module K₀ D₂] [FiniteDimensional K₀ D₂] (hp : (p : K₀) ≠ 0)
    {v : AddValuation K₀ (WithTop ℤ)} (hv : v.IsUnramifiedPadicValuation p σ.toRingHom)
    (hcob : ∀ u : K₀ˣ, v.intVal (u : K₀) = 0 → ∃ y : K₀ˣ, (u : K₀) * σ (y : K₀) = (y : K₀))
    (M₁ : FilteredPhiNModule p K₀ σ K D₁) (M₂ : FilteredPhiNModule p K₀ σ K D₂)
    (hd₁ : Module.finrank K₀ D₁ = 1) (hd₂ : Module.finrank K₀ D₂ = 1)
    (hW₁ : M₁.IsWeaklyAdmissible v) (hW₂ : M₂.IsWeaklyAdmissible v) :
    (Nonempty (FilteredPhiNIso M₁ M₂) ↔ M₁.hodgeEndpoint = M₂.hodgeEndpoint) ∧
      Nonempty (FilteredPhiNIso M₁ (FilteredPhiNModule.rankOne p K₀ σ K
        (Units.mk0 ((p : K₀) ^ M₁.hodgeEndpoint) (zpow_ne_zero M₁.hodgeEndpoint hp))
        M₁.hodgeEndpoint)) := by
  obtain ⟨_, c₁, ⟨iso₁⟩, hiff₁⟩ := rankOne_iso_of_finrank_eq_one M₁ hd₁ hv.isSigmaInvariant
  obtain ⟨_, c₂, ⟨iso₂⟩, hiff₂⟩ := rankOne_iso_of_finrank_eq_one M₂ hd₂ hv.isSigmaInvariant
  have hv₁ := hiff₁.mp hW₁; have hv₂ := hiff₂.mp hW₂
  have hmk : ∀ (ca cb : K₀ˣ) (h : ℤ), v.intVal (ca : K₀) = h → v.intVal (cb : K₀) = h →
      Nonempty (FilteredPhiNIso (FilteredPhiNModule.rankOne p K₀ σ K ca h)
        (FilteredPhiNModule.rankOne p K₀ σ K cb h)) := fun ca cb h hva hvb ↦ by
    rw [rankOne_iso_iff]; refine ⟨rfl, ?_⟩
    obtain ⟨y, hy⟩ := hcob (cb * ca⁻¹) (by
      rw [Units.val_mul, Units.val_inv_eq_inv_val,
        v.intVal_mul_of_ne_zero cb.ne_zero (inv_ne_zero ca.ne_zero), v.intVal_inv, hva, hvb]; ring)
    refine ⟨y, ?_⟩; rw [Units.val_mul, Units.val_inv_eq_inv_val] at hy
    have hmul := congrArg (· * (ca : K₀)) hy
    rwa [show (cb : K₀) * (ca : K₀)⁻¹ * σ (y : K₀) * (ca : K₀) = (cb : K₀) * σ (y : K₀) by
      field_simp [ca.ne_zero]] at hmul
  obtain ⟨iso_p⟩ := hmk c₁
    (Units.mk0 ((p : K₀) ^ M₁.hodgeEndpoint) (zpow_ne_zero M₁.hodgeEndpoint hp)) M₁.hodgeEndpoint
    hv₁ (by change v.intVal ((p : K₀) ^ M₁.hodgeEndpoint) = M₁.hodgeEndpoint
            rw [intVal_zpow_of_ne_zero v hp, hv.intVal_natCast, mul_one])
  refine ⟨⟨fun ⟨e⟩ ↦ e.hodgeEndpoint_eq, fun hH ↦ ?_⟩, ⟨iso₁.trans iso_p⟩⟩
  rw [hH] at hv₁ iso₁; obtain ⟨iso12⟩ := hmk c₁ c₂ M₂.hodgeEndpoint hv₁ hv₂
  exact ⟨iso₁.trans (iso12.trans iso₂.symm)⟩

/-! ### 3. Unramified Crystalline Frobenius Characteristic Polynomial & Kottwitz Bounds -/

/-- The $k$-fold iterate $\varphi^k : D \simeq_{\sigma^k} D$ of a $\sigma$-semilinear bijection. -/
@[expose] def semilinearIter (φ : D ≃ₛₗ[σ.toRingHom] D) : ∀ k : ℕ, D ≃ₛₗ[(σ ^ k).toRingHom] D
  | 0 => { toFun := id, invFun := id, map_add' _ _ := rfl, map_smul' _ _ := rfl,
           left_inv _ := rfl, right_inv _ := rfl }
  | k + 1 =>
    { toFun x := φ (semilinearIter φ k x), invFun y := (semilinearIter φ k).symm (φ.symm y),
      map_add' _ _ := by rw [map_add, map_add]
      map_smul' a x := by
        rw [(semilinearIter φ k).map_smulₛₗ, φ.map_smulₛₗ]
        change (σ ((σ ^ k) a)) • _ = ((σ ^ (k + 1)) a) • _; rw [pow_succ']; rfl
      left_inv _ := by dsimp only; rw [φ.symm_apply_apply, (semilinearIter φ k).symm_apply_apply]
      right_inv _ := by dsimp only; rw [(semilinearIter φ k).apply_symm_apply, φ.apply_symm_apply] }

/-- When $\sigma^f = \mathrm{id}$, the $f$-th iterate $\varphi^f$ is a $K_0$-linear automorphism. -/
@[expose] def linearizedFrobenius (φ : D ≃ₛₗ[σ.toRingHom] D) (f : ℕ)
    (hσf : ∀ a : K₀, (σ ^ f) a = a) : D ≃ₗ[K₀] D where
  toFun x := semilinearIter φ f x; invFun y := (semilinearIter φ f).symm y
  map_add' := map_add (semilinearIter φ f); left_inv := (semilinearIter φ f).symm_apply_apply
  right_inv := (semilinearIter φ f).apply_symm_apply
  map_smul' a x := by
    rw [(semilinearIter φ f).map_smulₛₗ]
    change ((σ ^ f) a) • semilinearIter φ f x = a • semilinearIter φ f x; rw [hσf a]

section LinearizedCharpoly
variable [FiniteDimensional K₀ D] {v : AddValuation K₀ (WithTop ℤ)}

private lemma intVal_det_semilinearIter (hv : v.IsSigmaInvariant σ.toRingHom)
    (φ : D ≃ₛₗ[σ.toRingHom] D) (k : ℕ) :
    v.intVal ((Module.finBasis K₀ D).semilinearToMatrix (semilinearIter φ k).toLinearMap).det =
      (k : ℤ) * φ.newtonEndpoint v := by
  let b := Module.finBasis K₀ D
  induction k with
  | zero =>
    rw [show b.semilinearToMatrix (semilinearIter φ 0).toLinearMap = 1 by
      ext i j; rw [Module.Basis.semilinearToMatrix_apply, Matrix.one_apply]
      change b.repr (b j) i = if i = j then 1 else 0; rw [b.repr_self, Finsupp.single_apply]
      by_cases hji : j = i <;> simp [hji, Ne.symm], Matrix.det_one, v.intVal_one, Nat.cast_zero,
      zero_mul]
  | succ k ih =>
    have hmat : b.semilinearToMatrix (semilinearIter φ (k + 1)).toLinearMap =
        b.semilinearToMatrix φ.toLinearMap *
          (b.semilinearToMatrix (semilinearIter φ k).toLinearMap).map σ.toRingHom := by
      ext i j; rw [Module.Basis.semilinearToMatrix_apply, Matrix.mul_apply]
      change b.repr (φ ((semilinearIter φ k).toLinearMap (b j))) i = _
      rw [b.apply_eq_sum_semilinearToMatrix (semilinearIter φ k).toLinearMap j,
        map_sum, map_sum, ← Finsupp.applyAddHom_apply, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finsupp.applyAddHom_apply, φ.map_smulₛₗ, map_smul, Finsupp.smul_apply, smul_eq_mul,
        Matrix.map_apply, Module.Basis.semilinearToMatrix_apply, mul_comm]; rfl
    have hdetσ : ((b.semilinearToMatrix (semilinearIter φ k).toLinearMap).map σ.toRingHom).det =
        σ.toRingHom (b.semilinearToMatrix (semilinearIter φ k).toLinearMap).det :=
      (RingHom.map_det σ.toRingHom _).symm
    rw [hmat, Matrix.det_mul, hdetσ,
      v.intVal_mul_of_ne_zero (b.det_semilinearToMatrix_ne_zero φ)
        ((map_ne_zero σ.toRingHom).mpr (b.det_semilinearToMatrix_ne_zero (semilinearIter φ k))),
      hv.intVal_apply, ih, φ.newtonEndpoint_eq_basis hv b, Module.Basis.newtonEndpoint_def]
    push_cast; ring

/-- **Linearized Frobenius Determinant Formula**: $v_0(\det \varphi^f) = f t_{N, v}(\varphi)$. -/
theorem intVal_det_linearizedFrobenius (hv : v.IsSigmaInvariant σ.toRingHom)
    (φ : D ≃ₛₗ[σ.toRingHom] D) (f : ℕ) (hσf : ∀ a : K₀, (σ ^ f) a = a) :
    v.intVal (LinearMap.det (linearizedFrobenius φ f hσf).toLinearMap) =
      (f : ℤ) * φ.newtonEndpoint v := by
  let b := Module.finBasis K₀ D
  rw [← LinearMap.det_toMatrix b,
    show LinearMap.toMatrix b b (linearizedFrobenius φ f hσf).toLinearMap =
      b.semilinearToMatrix (semilinearIter φ f).toLinearMap by
        ext i j; rw [LinearMap.toMatrix_apply, Module.Basis.semilinearToMatrix_apply]; rfl]
  exact intVal_det_semilinearIter hv φ f
/-- **Integer Newton Slope Formula**: $t_{N, v}(M) = v_0(\det \varphi^f) / f$. -/
theorem newtonEndpoint_eq_intVal_det_div (hv : v.IsSigmaInvariant σ.toRingHom)
    (M : FilteredPhiNModule p K₀ σ K D) {f : ℕ} (hf : f ≠ 0) (hσf : ∀ a : K₀, (σ ^ f) a = a) :
    M.newtonEndpoint v =
      v.intVal (LinearMap.det (linearizedFrobenius M.frobenius f hσf).toLinearMap) / (f : ℤ) := by
  rw [intVal_det_linearizedFrobenius hv M.frobenius f hσf,
    Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hf), FilteredPhiNModule.newtonEndpoint_def]
/-- **Rational Newton Slope Formula**: $t_{N, v}(M) = v_0(\det \varphi^f) / f$ in $\mathbb{Q}$. -/
theorem newtonEndpoint_rat_eq_intVal_det_div (hv : v.IsSigmaInvariant σ.toRingHom)
    (M : FilteredPhiNModule p K₀ σ K D) {f : ℕ} (hf : f ≠ 0) (hσf : ∀ a : K₀, (σ ^ f) a = a) :
    (M.newtonEndpoint v : ℚ) =
      (v.intVal (LinearMap.det (linearizedFrobenius M.frobenius f hσf).toLinearMap) : ℚ) /
        (f : ℚ) := by
  have hQ : (v.intVal (LinearMap.det (linearizedFrobenius M.frobenius f hσf).toLinearMap) : ℚ) =
      (f : ℚ) * (M.newtonEndpoint v : ℚ) := by
    exact_mod_cast intVal_det_linearizedFrobenius hv M.frobenius f hσf
  rw [hQ, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hf)]
private lemma intVal_neg_one_pow_mul (n : ℕ) (x : K₀) :
    v.intVal ((-1 : K₀) ^ n * x) = v.intVal x := by
  induction n generalizing x with
  | zero => simp | succ _ ih => rw [pow_succ, mul_assoc, neg_one_mul, ih, v.intVal_neg]
/-- **Characteristic Polynomial Constant Term Matching**: $v_0(\chi_{\varphi^f}(0)) = f t_N$. -/
theorem intVal_charpoly_coeff_zero_linearizedFrobenius (hv : v.IsSigmaInvariant σ.toRingHom)
    (M : FilteredPhiNModule p K₀ σ K D) (f : ℕ) (hσf : ∀ a : K₀, (σ ^ f) a = a) :
    v.intVal ((linearizedFrobenius M.frobenius f hσf).toLinearMap.charpoly.coeff 0) =
      (f : ℤ) * M.newtonEndpoint v := by
  let b := Module.finBasis K₀ D; let Φ := (linearizedFrobenius M.frobenius f hσf).toLinearMap
  rw [show Φ.charpoly.coeff 0 = (-1 : K₀) ^ (Module.finrank K₀ D) * LinearMap.det Φ by
      rw [← LinearMap.charpoly_toMatrix Φ b, ← LinearMap.det_toMatrix b Φ,
        Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, ← mul_assoc, ← mul_pow, neg_one_mul,
        neg_neg, one_pow, one_mul], intVal_neg_one_pow_mul]
  exact intVal_det_linearizedFrobenius hv M.frobenius f hσf
/-- **Reversed Characteristic Polynomial Top Coefficient Matching**. -/
theorem intVal_projectiveCharpolyRev_top_linearizedFrobenius (hv : v.IsSigmaInvariant σ.toRingHom)
    (M : FilteredPhiNModule p K₀ σ K D) (f : ℕ) (hσf : ∀ a : K₀, (σ ^ f) a = a) :
    v.intVal ((linearizedFrobenius M.frobenius f hσf).toLinearMap.projectiveCharpolyRev.coeff
        (Module.finrank K₀ D)) = (f : ℤ) * M.newtonEndpoint v := by
  rw [LinearMap.coeff_projectiveCharpolyRev_finrank, intVal_neg_one_pow_mul]
  exact intVal_det_linearizedFrobenius hv M.frobenius f hσf

/-- **Satake / Eigenvalue Slope Sum Matching** (via `CaraianiLocalGlobal.rationalInvPoly`). -/
theorem newtonEndpoint_mul_eq_sum_intVal_of_projectiveCharpolyRev_eq_rationalInvPoly
    (hv : v.IsSigmaInvariant σ.toRingHom) (M : FilteredPhiNModule p K₀ σ K D) (f : ℕ)
    (hσf : ∀ a : K₀, (σ ^ f) a = a) (β : Fin (Module.finrank K₀ D) → K₀) (hβ0 : ∀ j, β j ≠ 0)
    (hpoly : (linearizedFrobenius M.frobenius f hσf).toLinearMap.projectiveCharpolyRev =
      rationalInvPoly β) :
    (f : ℤ) * M.newtonEndpoint v = ∑ j : Fin (Module.finrank K₀ D), v.intVal (β j) := by
  have htop := intVal_projectiveCharpolyRev_top_linearizedFrobenius hv M f hσf
  have hcard := Matrix.coeff_charpolyRev_card (Matrix.diagonal β); rw [Fintype.card_fin] at hcard
  rw [hpoly, rationalInvPoly_def, ← Matrix.charpolyRev_diagonal, hcard, Matrix.det_diagonal,
    intVal_neg_one_pow_mul] at htop
  rw [← htop, intVal_prod_of_ne_zero v Finset.univ fun j _ ↦ hβ0 j]

end LinearizedCharpoly

/-! #### 3B. Kottwitz Newton-above-Hodge Polygon & Endpoint Bounds -/

/-- Sum of the $k$ lowest weights $\sum_{j \ge n - k} w(j)$ (Hodge polygon height at $k$). -/
@[expose] def tailWeightSum {n : ℕ} (w : Fin n → ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.univ.filter (fun s : Fin n ↦ n - k ≤ s.1), w j

private lemma antitone_le_iff_lt_card {n : ℕ} {w : Fin n → ℤ} (hw : Antitone w) (i : ℤ)
    (s : Fin n) : i ≤ w s ↔ s.1 < (Finset.univ.filter fun t : Fin n ↦ i ≤ w t).card := by
  have hcard : ∀ m ≤ n, (Finset.univ.filter fun r : Fin n ↦ r.1 < m).card = m := fun m hm ↦
    (Finset.card_bij (fun r _ ↦ r.1) (fun _ hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ⟨⟨j, by rw [Finset.mem_range] at hj; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩)).trans
      (Finset.card_range m)
  by_cases hs : i ≤ w s
  · refine ⟨fun _ ↦ ?_, fun _ ↦ hs⟩
    have hle := Finset.card_le_card (s := Finset.univ.filter fun r : Fin n ↦ r.1 < s.1 + 1)
      (t := Finset.univ.filter fun r : Fin n ↦ i ≤ w r) fun r hr ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hs.trans (hw (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hr).2))⟩
    rw [hcard (s.1 + 1) s.2] at hle; omega
  · refine ⟨fun h ↦ absurd h hs, fun hlt ↦ False.elim ?_⟩
    have hle := Finset.card_le_card (s := Finset.univ.filter fun r : Fin n ↦ i ≤ w r)
      (t := Finset.univ.filter fun r : Fin n ↦ r.1 < s.1) fun r hr ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by
          by_contra hge; exact hs ((Finset.mem_filter.mp hr).2.trans (hw (by omega)))⟩
    rw [hcard s.1 (le_of_lt s.2)] at hle; omega

/-- **Hodge Polygon Lower Bound**: $\mathrm{tailWeightSum}\,w\,(\dim V') \le t_H(V' \cap F)$. -/
theorem tailWeightSum_le_hodgeEndpoint_pullback {V : Type*} [AddCommGroup V] [Module K V] {n : ℕ}
    {F : ℤ → Submodule K V} {b : Module.Basis (Fin n) K V} {w : Fin n → ℤ}
    (hb : Submodule.IsAdaptedZBasis F b w) (hw : Antitone w) (V' : Submodule K V) :
    tailWeightSum w (Module.finrank K V') ≤
      Submodule.hodgeEndpoint (Submodule.pullbackZFiltration V'.subtype F) := by
  have _ : FiniteDimensional K V := Module.Finite.of_basis b
  set k := Module.finrank K V'
  have hdimV : Module.finrank K V = n := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hkn : k ≤ n := hdimV ▸ Submodule.finrank_le V'
  let S : Finset (Fin n) := Finset.univ.filter fun s : Fin n ↦ n - k ≤ s.1
  let eS : Fin k ≃ S :=
    { toFun j := ⟨⟨n - k + j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      invFun s := ⟨s.1.1 - (n - k), by have := (Finset.mem_filter.mp s.2).2; have := s.1.2; omega⟩
      left_inv _ := Fin.ext (by dsimp only; omega)
      right_inv s := Subtype.ext (Fin.ext (by have := (Finset.mem_filter.mp s.2).2; dsimp; omega)) }
  let wTail : Fin k → ℤ := fun j ↦ w (eS j).1; let bTail := Pi.basisFun K (Fin k)
  have hsumTail : ∑ j : Fin k, wTail j = tailWeightSum w k := by
    rw [tailWeightSum, ← Finset.sum_coe_sort S]; exact Fintype.sum_equiv eS wTail _ fun _ ↦ rfl
  have hT := (isAdaptedZBasis_basisWeightFiltration bTail wTail).isExhaustiveSeparatedDecreasing
  have hP := hb.isExhaustiveSeparatedDecreasing.pullback_of_injective V'.injective_subtype
  obtain ⟨N₁, _, htop₁, hbot₁⟩ := hT.exists_stabilization
  obtain ⟨N₂, _, htop₂, hbot₂⟩ := hP.exists_stabilization
  let N : ℕ := (max N₁ N₂).toNat
  rw [← hsumTail, ← hodgeEndpoint_basisWeightFiltration bTail wTail,
    Submodule.hodgeEndpoint_eq_neg_mul_finrank_add_sum_range hT.antitone N
      (fun i hi ↦ htop₁ i (by dsimp only [N] at hi; omega))
      (fun i hi ↦ hbot₁ i (by dsimp only [N] at hi; omega)),
    Submodule.hodgeEndpoint_eq_neg_mul_finrank_add_sum_range hP.antitone N
      (fun i hi ↦ htop₂ i (by dsimp only [N] at hi; omega))
      (fun i hi ↦ hbot₂ i (by dsimp only [N] at hi; omega)), Module.finrank_fin_fun K]
  gcongr with m _
  set i := -(N : ℤ) + (m : ℤ) + 1; set d := (Finset.univ.filter fun s : Fin n ↦ i ≤ w s).card
  have hd : d ≤ n := by simpa using Finset.card_le_univ (Finset.univ.filter fun s : Fin n ↦ i ≤ w s)
  have htail_dim : Module.finrank K (basisWeightFiltration bTail wTail i) = k + d - n := by
    rw [(isAdaptedZBasis_basisWeightFiltration bTail wTail).finrank_eq_card i,
      Nat.card_eq_fintype_card, Fintype.card_subtype,
      show (Finset.univ.filter fun j : Fin k ↦ i ≤ wTail j) =
        (Finset.univ.filter fun j : Fin k ↦ n - k + j.1 < d) by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact antitone_le_iff_lt_card hw i (eS j).1, ← Finset.card_range (k + d - n)]
    exact Finset.card_bij (fun j _ ↦ j.1)
      (fun j hj ↦ by have := j.2; rw [Finset.mem_filter] at hj; rw [Finset.mem_range]; omega)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun r hr ↦ by
        rw [Finset.mem_range] at hr
        exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩)
  have hFi : Module.finrank K (F i) = d := by
    rw [hb.finrank_eq_card i, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hpull : Module.finrank K (Submodule.pullbackZFiltration V'.subtype F i) =
      Module.finrank K (V' ⊓ F i : Submodule K V) := by
    have hm := Submodule.finrank_map_subtype_eq V' ((F i).comap V'.subtype)
    rw [Submodule.map_comap_subtype] at hm; exact hm.symm
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq V' (F i)
  have hsup : Module.finrank K (V' ⊔ F i : Submodule K V) ≤ n := hdimV ▸ Submodule.finrank_le _
  rw [htail_dim, hpull]; exact_mod_cast (by omega : k + d - n ≤ Module.finrank K (V' ⊓ F i : _))

/-- **Kottwitz Newton-above-Hodge Comparison for Regular Weights**. -/
theorem kottwitz_newton_above_hodge_subobject [FiniteDimensional K₀ D] {n : ℕ}
    (M : FilteredPhiNModule p K₀ σ K D) {v : AddValuation K₀ (WithTop ℤ)}
    (hW : M.IsWeaklyAdmissible v) (b : Module.Basis (Fin n) K (K ⊗[K₀] D)) {a : Fin n → ℤ}
    (hant : Antitone a) (hb : Submodule.IsAdaptedZBasis M.filtration b (localShiftedWeight a)) :
    M.newtonEndpoint v = ∑ j : Fin n, localShiftedWeight a j ∧
      ∀ (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D'),
        tailWeightSum (localShiftedWeight a) (Module.finrank K₀ D') ≤
          (M.subobject D' hD').newtonEndpoint v := by
  refine ⟨hW.1.trans hb.hodgeEndpoint_eq_sum, fun D' hD' ↦ ?_⟩
  let ιK := D'.subtype.baseChange K; let V' : Submodule K (K ⊗[K₀] D) := LinearMap.range ιK
  let eV' := LinearEquiv.ofInjective ιK (injective_baseChange D'.injective_subtype)
  have hlow := tailWeightSum_le_hodgeEndpoint_pullback hb
    (strictAnti_shiftedHodgeTateWeight_of_antitone (a := fun _ : ℂ →+* ℂ ↦ a)
      (τ := RingHom.id ℂ) hant).antitone V'
  rw [← Submodule.hodgeEndpoint_pullback_linearEquiv eV',
    show Submodule.pullbackZFiltration eV'.toLinearMap
      (Submodule.pullbackZFiltration V'.subtype M.filtration) =
      (M.subobject D' hD').filtration from funext fun i ↦ Submodule.ext fun z ↦ Iff.rfl,
    ← FilteredPhiNModule.hodgeEndpoint_def, ← eV'.finrank_eq, Module.finrank_baseChange] at hlow
  exact hlow.trans (hW.2 D' hD')

/-- **Kottwitz Polarized Regular Endpoint & Characteristic Polynomial Bound**. -/
theorem kottwitz_polarized_endpoint_charpoly [FiniteDimensional K₀ D] {n : ℕ}
    (M : FilteredPhiNModule p K₀ σ K D) {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom) (hW : M.IsWeaklyAdmissible v)
    (b : Module.Basis (Fin n) K (K ⊗[K₀] D)) {a : Fin n → ℤ} (hant : Antitone a)
    (hsd : IsSelfDualWeightTuple a)
    (hb : Submodule.IsAdaptedZBasis M.filtration b (localShiftedWeight a))
    (f : ℕ) (hσf : ∀ x : K₀, (σ ^ f) x = x) :
    2 * M.newtonEndpoint v = (n : ℤ) * ((n : ℤ) - 1) ∧
      2 * v.intVal ((linearizedFrobenius M.frobenius f hσf).toLinearMap.charpoly.coeff 0) =
        (f : ℤ) * ((n : ℤ) * ((n : ℤ) - 1)) ∧
      ∀ (D' : Submodule K₀ D) (hD' : M.IsPhiNStable D'),
        (f : ℤ) * tailWeightSum (localShiftedWeight a) (Module.finrank K₀ D') ≤
          v.intVal ((linearizedFrobenius (M.subobject D' hD').frobenius f
            hσf).toLinearMap.charpoly.coeff 0) := by
  have hkott := kottwitz_newton_above_hodge_subobject M hW b hant hb
  have h2N : 2 * M.newtonEndpoint v = (n : ℤ) * ((n : ℤ) - 1) := by
    rw [hW.1, FilteredPhiNModule.hodgeEndpoint_def, show M.filtration = regularWeightFiltration b a
      from funext hb]; exact (hodgeEndpoint_regularWeightFiltration_of_selfDual b hsd).1
  refine ⟨h2N, ?_, fun D' hD' ↦ ?_⟩
  · rw [intVal_charpoly_coeff_zero_linearizedFrobenius hv M f hσf, ← mul_assoc,
      mul_comm 2 (f : ℤ), mul_assoc, h2N]
  · rw [intVal_charpoly_coeff_zero_linearizedFrobenius hv (M.subobject D' hD') f hσf]
    exact mul_le_mul_of_nonneg_left (hkott.2 D' hD') (Int.natCast_nonneg f)

end FunctorialOperations

/-! ### 4. Concrete Rank-1, Rank-2, and Rank-3 Non-Vacuous Examples -/

section ConcreteExamples
variable (p : ℕ) [hp : Fact p.Prime]

private lemma padic_val_sigmaInv :
    (Padic.addValuation (p := p)).IsSigmaInvariant (RingEquiv.refl ℚ_[p]).toRingHom := fun _ ↦ rfl
/-- Standard rank-1 crystalline filtered $\varphi$-module over $\mathbb{Q}_p$ of slope $h$. -/
@[expose] def rankOnePadic (h : ℤ) :
    FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] ℚ_[p] :=
  FilteredPhiNModule.rankOne p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p]
    (Units.mk0 ((p : ℚ_[p]) ^ h) (zpow_ne_zero h (Nat.cast_ne_zero.mpr hp.out.ne_zero))) h
private lemma isAdaptedZBasis_rankOnePadic (h : ℤ) :
    Submodule.IsAdaptedZBasis (rankOnePadic p h).filtration
      ((Module.Basis.singleton Unit ℚ_[p]).baseChange ℚ_[p]) (fun _ ↦ h) := fun i ↦ by
  let b := (Module.Basis.singleton Unit ℚ_[p]).baseChange ℚ_[p]
  change Submodule.stepZFiltration ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] ℚ_[p]) h i = _
  rw [Submodule.stepZFiltration_apply]; split_ifs with hi
  · rw [eq_comm, Submodule.eq_top_iff_forall_basis_mem (b := b)]
    exact fun _ ↦ Submodule.subset_span (Set.mem_image_of_mem b hi)
  · rw [eq_comm, Submodule.span_eq_bot]; rintro _ ⟨_, hs, rfl⟩; exact absurd hs hi
private lemma rankOnePadic_endpoints (h : ℤ) : (rankOnePadic p h).hodgeEndpoint = h ∧
    (rankOnePadic p h).newtonEndpoint (Padic.addValuation (p := p)) = h := by
  refine ⟨FilteredPhiNModule.hodgeEndpoint_rankOne _ _ _ _ _, ?_⟩
  rw [rankOnePadic, FilteredPhiNModule.newtonEndpoint_rankOne _ _ _ _ _ (padic_val_sigmaInv p)]
  change (Padic.addValuation (p := p)).intVal ((p : ℚ_[p]) ^ h) = h
  rw [intVal_zpow_of_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero),
    (AddValuation.isUnramifiedPadicValuation_padic p).intVal_natCast, mul_one]
/-- **Concrete Rank-1 Polarized Regular Crystalline Example**: $n = 1$, $a = (0)$, $h = (0)$. -/
@[expose] def polarizedRankOneExample :
    FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] ℚ_[p] := rankOnePadic p 0

/-- Verification of `polarizedRankOneExample p` with self-polarization $D \simeq D^\vee(0)$. -/
theorem polarizedRankOneExample_spec : (polarizedRankOneExample p).IsCrystalline ∧
    IsRegularHodgeFiltration (polarizedRankOneExample p).filtration ∧
    (polarizedRankOneExample p).hodgeEndpoint = 0 ∧
    (polarizedRankOneExample p).newtonEndpoint (Padic.addValuation (p := p)) = 0 ∧
    (polarizedRankOneExample p).IsWeaklyAdmissible (Padic.addValuation (p := p)) ∧
    Nonempty (FilteredPhiNIso (polarizedRankOneExample p)
      (tateTwist (dualPhiNModule (polarizedRankOneExample p))
        (Nat.cast_ne_zero.mpr hp.out.ne_zero) (1 - (Module.finrank ℚ_[p] ℚ_[p] : ℤ)))) := by
  let b := Module.Basis.singleton Unit ℚ_[p]; let e := b.equiv b.dualBasis (Equiv.refl _)
  have heval : ∀ u v : ℚ_[p], e.toLinearMap u v = u * v := fun u v ↦ by
    have hu : u = u • b () := by simp [b]
    conv_lhs => rw [hu, map_smul, LinearMap.smul_apply, smul_eq_mul, LinearEquiv.coe_coe,
      Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.dualBasis_apply]
    simp [b]
  have hpol : IsPolarizationPairing (polarizedRankOneExample p) (polarizedRankOneExample p)
      e.toLinearMap :=
    ⟨e.bijective, fun x y ↦ by
      simp only [Module.finrank_self, Nat.cast_one, sub_self, zpow_zero, RingEquiv.coe_refl, id_eq,
        one_mul, heval]
      change ((p : ℚ_[p]) ^ (0 : ℤ) * x) * ((p : ℚ_[p]) ^ (0 : ℤ) * y) = x * y; simp,
     fun x y ↦ by change e.toLinearMap 0 y + e.toLinearMap x 0 = 0; rw [heval, heval]; ring,
     fun i ↦ by
      let eD := dualBaseChangeEquiv (K₀ := ℚ_[p]) (K := ℚ_[p]) (D := ℚ_[p])
      let f := (e.baseChange ℚ_[p] ℚ_[p] ℚ_[p] _).trans eD
      rw [show eD.toLinearMap.comp (e.toLinearMap.baseChange ℚ_[p]) = f.toLinearMap by
        rw [← baseChange_toLinearMap_eq]; rfl]; simp only [Module.finrank_self, Nat.cast_one]
      change (Submodule.stepZFiltration ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] ℚ_[p]) 0 i).map f.toLinearMap =
        (Submodule.stepZFiltration ℚ_[p] (ℚ_[p] ⊗[ℚ_[p]] ℚ_[p]) 0 (1 - i)).dualAnnihilator
      rw [Submodule.stepZFiltration_apply, Submodule.stepZFiltration_apply]
      by_cases hi : i ≤ 0 <;> simp [hi, show (1 - i ≤ 0) ↔ ¬(i ≤ 0) by omega, LinearEquiv.range]⟩
  exact ⟨by rw [FilteredPhiNModule.isCrystalline_iff]; rfl,
    (isRegularHodgeFiltration_iff_injective_of_isAdaptedZBasis
      (isAdaptedZBasis_rankOnePadic p 0)).mpr fun _ _ _ ↦ rfl,
    (rankOnePadic_endpoints p 0).1, (rankOnePadic_endpoints p 0).2,
    FilteredPhiNModule.isWeaklyAdmissible_rankOne_padic_pow p 0,
    ⟨isoOfPolarizationPairing (Nat.cast_ne_zero.mpr hp.out.ne_zero) hpol⟩⟩

/-- **Concrete Rank-2 Polarized Regular Crystalline Family**: $a = (w, -w)$, $h = (w + 1, -w)$. -/
@[expose] def polarizedRankTwoExample (w : ℤ) :
    FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] (ℚ_[p] × ℚ_[p]) :=
  directSumPhiNModule (rankOnePadic p (w + 1)) (rankOnePadic p (-w))

/-- Verification of `polarizedRankTwoExample p w` for all $w \in \mathbb{Z}$. -/
theorem polarizedRankTwoExample_spec (w : ℤ) : (polarizedRankTwoExample p w).IsCrystalline ∧
    IsRegularHodgeFiltration (polarizedRankTwoExample p w).filtration ∧
    (polarizedRankTwoExample p w).hodgeEndpoint = 1 ∧
    (polarizedRankTwoExample p w).newtonEndpoint (Padic.addValuation (p := p)) = 1 ∧
    (polarizedRankTwoExample p w).IsWeaklyAdmissible (Padic.addValuation (p := p)) :=
  ⟨by rw [FilteredPhiNModule.isCrystalline_iff]; exact LinearMap.ext fun _ ↦ rfl,
    (isRegularHodgeFiltration_iff_injective_of_isAdaptedZBasis (isAdaptedZBasis_directSumPhiNModule
      (isAdaptedZBasis_rankOnePadic p (w + 1)) (isAdaptedZBasis_rankOnePadic p (-w)))).mpr
      fun x y h ↦ by cases x <;> cases y <;> simp at h ⊢ <;> omega,
    by rw [polarizedRankTwoExample, hodgeEndpoint_directSumPhiNModule,
        (rankOnePadic_endpoints p _).1, (rankOnePadic_endpoints p _).1]; ring,
    by rw [polarizedRankTwoExample, newtonEndpoint_directSumPhiNModule _ _ (padic_val_sigmaInv p),
        (rankOnePadic_endpoints p _).2, (rankOnePadic_endpoints p _).2]; ring,
    isWeaklyAdmissible_directSumPhiNModule (padic_val_sigmaInv p)
      (FilteredPhiNModule.isWeaklyAdmissible_rankOne_padic_pow p (w + 1))
      (FilteredPhiNModule.isWeaklyAdmissible_rankOne_padic_pow p (-w))⟩

/-- **Concrete Rank-3 Polarized Regular Family**: $a = (w, 0, -w)$, $h = (w + 2, 1, -w)$. -/
@[expose] def polarizedRankThreeExample (w : ℤ) :
    FilteredPhiNModule p ℚ_[p] (RingEquiv.refl ℚ_[p]) ℚ_[p] (ℚ_[p] × (ℚ_[p] × ℚ_[p])) :=
  directSumPhiNModule (rankOnePadic p (w + 2))
    (directSumPhiNModule (rankOnePadic p 1) (rankOnePadic p (-w)))

/-- Verification of `polarizedRankThreeExample p w` ($w \ge 0$). -/
theorem polarizedRankThreeExample_spec {w : ℤ} (hw : 0 ≤ w) :
    (polarizedRankThreeExample p w).IsCrystalline ∧
      IsRegularHodgeFiltration (polarizedRankThreeExample p w).filtration ∧
      (polarizedRankThreeExample p w).hodgeEndpoint = 3 ∧
      (polarizedRankThreeExample p w).newtonEndpoint (Padic.addValuation (p := p)) = 3 ∧
      (polarizedRankThreeExample p w).IsWeaklyAdmissible (Padic.addValuation (p := p)) :=
  ⟨by rw [FilteredPhiNModule.isCrystalline_iff]; exact LinearMap.ext fun _ ↦ rfl,
    (isRegularHodgeFiltration_iff_injective_of_isAdaptedZBasis (isAdaptedZBasis_directSumPhiNModule
      (isAdaptedZBasis_rankOnePadic p (w + 2)) (isAdaptedZBasis_directSumPhiNModule
        (isAdaptedZBasis_rankOnePadic p 1) (isAdaptedZBasis_rankOnePadic p (-w))))).mpr
      fun x y h ↦ by
        rcases x with ⟨⟩ | ⟨⟨⟩ | ⟨⟩⟩ <;> rcases y with ⟨⟩ | ⟨⟨⟩ | ⟨⟩⟩ <;> simp at h ⊢ <;> omega,
    by rw [polarizedRankThreeExample, hodgeEndpoint_directSumPhiNModule,
        hodgeEndpoint_directSumPhiNModule, (rankOnePadic_endpoints p _).1,
        (rankOnePadic_endpoints p _).1, (rankOnePadic_endpoints p _).1]; ring,
    by rw [polarizedRankThreeExample, newtonEndpoint_directSumPhiNModule _ _ (padic_val_sigmaInv p),
        newtonEndpoint_directSumPhiNModule _ _ (padic_val_sigmaInv p),
        (rankOnePadic_endpoints p _).2, (rankOnePadic_endpoints p _).2,
        (rankOnePadic_endpoints p _).2]; ring,
    isWeaklyAdmissible_directSumPhiNModule (padic_val_sigmaInv p)
      (FilteredPhiNModule.isWeaklyAdmissible_rankOne_padic_pow p (w + 2))
      (isWeaklyAdmissible_directSumPhiNModule (padic_val_sigmaInv p)
        (FilteredPhiNModule.isWeaklyAdmissible_rankOne_padic_pow p 1)
        (FilteredPhiNModule.isWeaklyAdmissible_rankOne_padic_pow p (-w)))⟩

end ConcreteExamples

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
