module

public import PaperLib.NumberTheory.ModularityLifting.FilteredPhiModule.NewtonEndpoint
public import PaperLib.NumberTheory.ModularityLifting.FilteredPhiModule.PadicRealizations
public import PaperLib.NumberTheory.ModularityLifting.FilteredPhiModule.WeakAdmissibility
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
public import TauCeti.Order.Hom.PowersetCard

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Sorted Hodge Jumps, Filtered $(\varphi, N)$-Morphisms, and Exterior Powers

Sorted Hodge jump tuples of decreasing $\mathbb{Z}$-filtrations, morphisms and isomorphisms of
filtered $(\varphi, N)$-modules, exterior powers and determinants, and the determinant Frobenius
eigenvalue slope identity.

## Main declarations

* `Submodule.IsSortedFiltrationJumpTuple`, `Submodule.eq_of_monotone_of_card_filter_eq`,
  `Submodule.HasCovariantHodgeJumpBounds`: sorted jump tuples, uniqueness, jump-sum formula, and
  $2$-dimensional covariant jump bounds.
* `FilteredPhiNModule.IsMorphism`, `FilteredPhiNModule.IsIso`,
  `FilteredPhiNModule.IsIso.isWeaklyAdmissible_iff`: morphisms, isomorphisms, and invariance of
  Hodge/Newton endpoints and weak admissibility.
* `LinearEquiv.semilinearExteriorPowerEquiv`, `LinearMap.exteriorPowerDerivation`,
  `Submodule.exteriorZFiltration`: semilinear exterior powers, nilpotent monodromy derivations,
  and Cauchy exterior filtrations.
* `FilteredPhiNModule.exteriorPower`, `FilteredPhiNModule.det`,
  `FilteredPhiNModule.isWeaklyAdmissible_iff_of_finrank_eq_one`,
  `FilteredPhiNModule.intVal_eigenvalue_det_frobenius_eq_sum_sortedJumps`: exterior powers,
  determinants, rank-$1$ weak admissibility, slope–jump-sum identity, and $\mathbb{Q}_p$ witnesses.
-/

@[expose] public section

open scoped ExteriorAlgebra TensorProduct

/-! ### 1. Sorted Hodge jump tuples and covariant $2$-dimensional jump bounds -/

namespace Submodule

section SortedJumpRing
variable {K V : Type*} [Ring K] [AddCommGroup V] [Module K V]

/-- A tuple $r : \mathrm{Fin}(\dim_K V) \to \mathbb{Z}$ is a **sorted Hodge jump tuple** of $F$
if $r$ is monotone and every $i \in \mathbb{Z}$ has fiber cardinality `zGradedDim F i`. -/
def IsSortedFiltrationJumpTuple (F : ℤ → Submodule K V) (r : Fin (Module.finrank K V) → ℤ) : Prop :=
  Monotone r ∧ ∀ i : ℤ, (Finset.univ.filter fun j ↦ r j = i).card = zGradedDim F i

/-- Unfolded definition of `Submodule.IsSortedFiltrationJumpTuple`. -/
theorem isSortedFiltrationJumpTuple_def (F : ℤ → Submodule K V) (r : Fin (Module.finrank K V) → ℤ) :
    IsSortedFiltrationJumpTuple F r =
      (Monotone r ∧ ∀ i : ℤ, (Finset.univ.filter fun j ↦ r j = i).card = zGradedDim F i) := rfl

/-- Equivalence characterization of `Submodule.IsSortedFiltrationJumpTuple`. -/
@[simp, grind =] theorem isSortedFiltrationJumpTuple_iff {F : ℤ → Submodule K V}
    {r : Fin (Module.finrank K V) → ℤ} : IsSortedFiltrationJumpTuple F r ↔
      Monotone r ∧ ∀ i : ℤ, (Finset.univ.filter fun j ↦ r j = i).card = zGradedDim F i := Iff.rfl

/-- Exact covariant Hodge jump bounds $\{-(k - 1), 0\}$ ($k \ge 2$) on a $2$-dimensional antitone
$\mathbb{Z}$-filtration $F$. -/
def HasCovariantHodgeJumpBounds (F : ℤ → Submodule K V) (k : ℕ) : Prop :=
  2 ≤ k ∧ Module.finrank K V = 2 ∧ Antitone F ∧ F (-((k : ℤ) - 1)) = ⊤ ∧
    F (-((k : ℤ) - 1) + 1) = F 0 ∧ Module.finrank K (F 0) = 1 ∧ F 1 = ⊥

/-- Unfolded definition of `Submodule.HasCovariantHodgeJumpBounds`. -/
theorem hasCovariantHodgeJumpBounds_def (F : ℤ → Submodule K V) (k : ℕ) :
    HasCovariantHodgeJumpBounds F k = (2 ≤ k ∧ Module.finrank K V = 2 ∧ Antitone F ∧
      F (-((k : ℤ) - 1)) = ⊤ ∧ F (-((k : ℤ) - 1) + 1) = F 0 ∧ Module.finrank K (F 0) = 1 ∧
      F 1 = ⊥) := rfl

/-- Equivalence characterization of `Submodule.HasCovariantHodgeJumpBounds`. -/
@[simp, grind =] theorem hasCovariantHodgeJumpBounds_iff {F : ℤ → Submodule K V} {k : ℕ} :
    HasCovariantHodgeJumpBounds F k ↔ 2 ≤ k ∧ Module.finrank K V = 2 ∧ Antitone F ∧
      F (-((k : ℤ) - 1)) = ⊤ ∧ F (-((k : ℤ) - 1) + 1) = F 0 ∧ Module.finrank K (F 0) = 1 ∧
      F 1 = ⊥ := Iff.rfl

/-- Any filtration with `HasCovariantHodgeJumpBounds` is exhaustive, separated, and decreasing. -/
theorem HasCovariantHodgeJumpBounds.isExhaustiveSeparatedDecreasing {F : ℤ → Submodule K V}
    {k : ℕ} (h : HasCovariantHodgeJumpBounds F k) : IsExhaustiveSeparatedDecreasing F :=
  let ⟨_, _, hanti, htop, _, _, hbot⟩ := h
  ⟨hanti, top_unique (htop.symm.trans_le (le_iSup F _)), bot_unique ((iInf_le F 1).trans_eq hbot)⟩

end SortedJumpRing

/-- Two monotone integer tuples `r₁, r₂ : Fin d → ℤ` with equal fiber counts are equal. -/
theorem eq_of_monotone_of_card_filter_eq {d : ℕ} {r₁ r₂ : Fin d → ℤ}
    (hm₁ : Monotone r₁) (hm₂ : Monotone r₂)
    (hc : ∀ i : ℤ, (Finset.univ.filter fun j ↦ r₁ j = i).card =
      (Finset.univ.filter fun j ↦ r₂ j = i).card) : r₁ = r₂ := by
  have hlt : ∀ m : ℤ, (Finset.univ.filter fun j ↦ r₁ j < m).card =
      (Finset.univ.filter fun j ↦ r₂ j < m).card := fun m ↦ by
    let S := (Finset.univ.image r₁ ∪ Finset.univ.image r₂).filter (· < m)
    have hpart : ∀ (r : Fin d → ℤ), (∀ j, r j < m → r j ∈ S) →
        (Finset.univ.filter fun j ↦ r j < m).card =
          ∑ i ∈ S, (Finset.univ.filter fun j ↦ r j = i).card := fun r hr ↦ by
      rw [Finset.card_eq_sum_card_fiberwise (f := r) (t := S)
        fun j hj ↦ hr j (Finset.mem_filter.mp hj).2]
      refine Finset.sum_congr rfl fun i hi ↦ congrArg Finset.card (by
        ext j; have := (Finset.mem_filter.mp hi).2; simp only [Finset.mem_filter,
          Finset.mem_univ, true_and, and_iff_right_iff_imp]; omega)
    rw [hpart r₁ fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ j)), hj⟩,
        hpart r₂ fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ j)), hj⟩]
    exact Finset.sum_congr rfl fun i _ ↦ hc i
  funext j; by_contra hne
  wlog hlt_j : r₁ j < r₂ j generalizing r₁ r₂
  · exact this hm₂ hm₁ (fun i ↦ (hc i).symm) (fun m ↦ (hlt m).symm) (Ne.symm hne)
      (lt_of_le_of_ne (not_lt.mp hlt_j) (Ne.symm hne))
  exact ne_of_lt (Finset.card_lt_card <| (Finset.ssubset_iff_of_subset fun s hs ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact (hm₁ (by by_contra hge; exact not_lt_of_ge (hm₂ (not_le.mp hge).le) hs)).trans_lt
      hlt_j).mpr ⟨j, by simp [hlt_j], by simp⟩) (hlt (r₂ j)).symm

private lemma card_filter_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (w : β → ℤ) (e : α ≃ β) (i : ℤ) : (Finset.univ.filter fun r ↦ (w ∘ e) r = i).card =
      (Finset.univ.filter fun s ↦ w s = i).card :=
  Finset.card_bij (fun r _ ↦ e r) (fun _ hr ↦ by simpa [Function.comp_apply] using hr)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun s hs ↦ ⟨e.symm s, by simpa [e.apply_symm_apply] using (Finset.mem_filter.mp hs).2,
      e.apply_symm_apply s⟩)

section SortedJumpDivisionRing
variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- For an adapted basis $(b, w)$ of $F$, the multiplicity of $i$ in $w$ is `zGradedDim F i`. -/
theorem IsAdaptedZBasis.card_filter_eq_zGradedDim {F : ℤ → Submodule K V} {I : Type*} [Fintype I]
    {b : Module.Basis I K V} {w : I → ℤ} (h : IsAdaptedZBasis F b w) (i : ℤ) :
    (Finset.univ.filter fun s : I ↦ w s = i).card = zGradedDim F i := by
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have hadd := finrank_succ_add_zGradedDim
    (h.isExhaustiveSeparatedDecreasing.antitone (show i ≤ i + 1 by omega))
  have hcard : ∀ j, Module.finrank K (F j) = (Finset.univ.filter fun s : I ↦ j ≤ w s).card :=
    fun j ↦ by rw [h.finrank_eq_card j, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsplit : (Finset.univ.filter fun s : I ↦ i ≤ w s).card =
      (Finset.univ.filter fun s : I ↦ w s = i).card +
        (Finset.univ.filter fun s : I ↦ i + 1 ≤ w s).card := by
    simp only [Finset.card_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> omega
  rw [hcard i, hcard (i + 1)] at hadd; omega

private lemma IsAdaptedZBasis.isSortedFiltrationJumpTuple_sort {F : ℤ → Submodule K V}
    {b : Module.Basis (Fin (Module.finrank K V)) K V} {w : Fin (Module.finrank K V) → ℤ}
    (hb : IsAdaptedZBasis F b w) : IsSortedFiltrationJumpTuple F (w ∘ Tuple.sort w) :=
  ⟨Tuple.monotone_sort w, fun i ↦ by
    rw [card_filter_comp_equiv w (Tuple.sort w), hb.card_filter_eq_zGradedDim]⟩

/-- Every exhaustive separated decreasing filtration on a finite-dimensional space admits a
unique sorted Hodge jump tuple. -/
theorem IsExhaustiveSeparatedDecreasing.existsUnique_isSortedFiltrationJumpTuple
    [FiniteDimensional K V] {F : ℤ → Submodule K V} (hF : IsExhaustiveSeparatedDecreasing F) :
    ∃! r : Fin (Module.finrank K V) → ℤ, IsSortedFiltrationJumpTuple F r := by
  obtain ⟨_, w, hb⟩ := hF.exists_isAdaptedZBasis; have hs := hb.isSortedFiltrationJumpTuple_sort
  exact ⟨w ∘ Tuple.sort w, hs, fun r' hr' ↦
    eq_of_monotone_of_card_filter_eq hr'.1 hs.1 fun i ↦ (hr'.2 i).trans (hs.2 i).symm⟩

/-- `Submodule.hodgeEndpoint F` equals the sum of the sorted Hodge jump tuple of $F$. -/
theorem IsSortedFiltrationJumpTuple.hodgeEndpoint_eq_sum [FiniteDimensional K V]
    {F : ℤ → Submodule K V} (hF : IsExhaustiveSeparatedDecreasing F)
    {r : Fin (Module.finrank K V) → ℤ} (hr : IsSortedFiltrationJumpTuple F r) :
    hodgeEndpoint F = ∑ j, r j := by
  obtain ⟨_, w, hb⟩ := hF.exists_isAdaptedZBasis
  rw [hb.hodgeEndpoint_eq_sum,
    hF.existsUnique_isSortedFiltrationJumpTuple.unique hr hb.isSortedFiltrationJumpTuple_sort]
  exact (Equiv.sum_comp (Tuple.sort w) w).symm

/-- Graded-dimension characterization of `HasCovariantHodgeJumpBounds`. -/
theorem HasCovariantHodgeJumpBounds.zGradedDim_eq {F : ℤ → Submodule K V} {k : ℕ}
    (h : HasCovariantHodgeJumpBounds F k) (i : ℤ) :
    zGradedDim F i = (if i = -((k : ℤ) - 1) then 1 else 0) + (if i = 0 then 1 else 0) := by
  rcases h with ⟨hk, hdim, hanti, htop, hmid, h0, hbot⟩
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have hstep : ∀ j : ℤ, Module.finrank K (F j) =
      if j ≤ -((k : ℤ) - 1) then 2 else if j ≤ 0 then 1 else 0 := fun j ↦ by
    split_ifs with h1 h2
    · rw [top_unique (htop.symm.trans_le (hanti h1)), finrank_top, hdim]
    · rw [le_antisymm (hmid ▸ hanti (by omega)) (hanti h2), h0]
    · rw [bot_unique ((hanti (by omega)).trans_eq hbot), finrank_bot]
  rw [zGradedDim_eq_sub (hanti (show i ≤ i + 1 by omega)), hstep i, hstep (i + 1)]
  split_ifs <;> omega

/-- A filtration satisfying `HasCovariantHodgeJumpBounds F k` has sorted jumps $(-(k - 1), 0)$. -/
theorem HasCovariantHodgeJumpBounds.isSortedFiltrationJumpTuple {F : ℤ → Submodule K V} {k : ℕ}
    (h : HasCovariantHodgeJumpBounds F k) : IsSortedFiltrationJumpTuple F
      (fun j : Fin (Module.finrank K V) ↦ if j.1 = 0 then -((k : ℤ) - 1) else 0) := by
  have hk := h.1
  refine ⟨fun a b hab ↦ by
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0 <;> simp [ha, hb] <;> omega, fun i ↦ ?_⟩
  have hcard := card_filter_comp_equiv
    (fun j : Fin 2 ↦ if j.1 = 0 then -((k : ℤ) - 1) else 0) (finCongr h.2.1) i
  simp only [Function.comp_apply, finCongr_apply, Fin.val_cast] at hcard
  rw [h.zGradedDim_eq i, hcard, Finset.card_filter, Fin.sum_univ_two]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]; split_ifs <;> omega

/-- A filtration with `HasCovariantHodgeJumpBounds F k` has Hodge endpoint $-(k - 1)$. -/
theorem HasCovariantHodgeJumpBounds.hodgeEndpoint_eq_neg_sub_one {F : ℤ → Submodule K V} {k : ℕ}
    (h : HasCovariantHodgeJumpBounds F k) : hodgeEndpoint F = -((k : ℤ) - 1) := by
  have hdim := h.2.1; have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  rw [h.isSortedFiltrationJumpTuple.hodgeEndpoint_eq_sum h.isExhaustiveSeparatedDecreasing,
    ← Equiv.sum_comp (finCongr hdim).symm
      (fun j : Fin (Module.finrank K V) ↦ if j.1 = 0 then -((k : ℤ) - 1) else 0),
    Fin.sum_univ_two]; simp

end SortedJumpDivisionRing

/-- Non-vacuity witness for `Submodule.HasCovariantHodgeJumpBounds` at weight $k = 2$. -/
theorem exists_hasCovariantHodgeJumpBounds_fin_two_rat :
    ∃ F : ℤ → Submodule ℚ (Fin 2 → ℚ), HasCovariantHodgeJumpBounds F 2 := by
  let L : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {![(0 : ℚ), 1]}
  let F : ℤ → Submodule ℚ (Fin 2 → ℚ) := fun i ↦ if i ≤ -1 then ⊤ else if i ≤ 0 then L else ⊥
  refine ⟨F, le_rfl, Module.finrank_fin_fun ℚ, fun i j hij ↦ ?_, by simp [F], by simp [F],
    by rw [show F 0 = L by simp [F]]; exact finrank_span_singleton (by decide), by simp [F]⟩
  dsimp only [F]; split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | omega

/-- Non-tautology witness for `Submodule.HasCovariantHodgeJumpBounds`. -/
theorem exists_not_hasCovariantHodgeJumpBounds_fin_two_rat :
    ∃ F : ℤ → Submodule ℚ (Fin 2 → ℚ), ¬ HasCovariantHodgeJumpBounds F 2 :=
  ⟨stepZFiltration ℚ (Fin 2 → ℚ) 0, fun h ↦ by
    have h0 := h.2.2.2.2.2.1
    rw [stepZFiltration_of_le le_rfl, finrank_top, Module.finrank_fin_fun] at h0; omega⟩

/-- Non-vacuity witness for `Submodule.IsSortedFiltrationJumpTuple`. -/
theorem exists_isSortedFiltrationJumpTuple_fin_two_rat :
    ∃ (F : ℤ → Submodule ℚ (Fin 2 → ℚ)) (r : Fin (Module.finrank ℚ (Fin 2 → ℚ)) → ℤ),
      IsSortedFiltrationJumpTuple F r :=
  let ⟨F, hF⟩ := exists_hasCovariantHodgeJumpBounds_fin_two_rat
  ⟨F, _, hF.isSortedFiltrationJumpTuple⟩

/-- Non-tautology witness for `Submodule.IsSortedFiltrationJumpTuple`. -/
theorem exists_not_isSortedFiltrationJumpTuple_fin_two_rat :
    ∃ (F : ℤ → Submodule ℚ (Fin 2 → ℚ)) (r : Fin (Module.finrank ℚ (Fin 2 → ℚ)) → ℤ),
      ¬ IsSortedFiltrationJumpTuple F r := by
  obtain ⟨r, _, huniq⟩ := (isExhaustiveSeparatedDecreasing_stepZFiltration
    (K := ℚ) (V := Fin 2 → ℚ) 1).existsUnique_isSortedFiltrationJumpTuple
  refine ⟨stepZFiltration ℚ (Fin 2 → ℚ) 1, fun j ↦ r j + 1, fun hr' ↦ ?_⟩
  have := congrFun (huniq (fun j ↦ r j + 1) hr') ⟨0, by rw [Module.finrank_fin_fun]; omega⟩; omega

end Submodule

/-! ### 2. Morphisms and isomorphisms of filtered $(\varphi, N)$-modules -/

namespace FilteredPhiNModule

section MorphismIso
variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀} {K : Type*} [Field K] [Algebra K₀ K]
  {D₁ D₂ D₃ : Type*} [AddCommGroup D₁] [Module K₀ D₁] [AddCommGroup D₂] [Module K₀ D₂]
  [AddCommGroup D₃] [Module K₀ D₃]

/-- A $K_0$-linear map $f : D_1 \to D_2$ is a **morphism of filtered $(\varphi, N)$-modules**
if it intertwines $\varphi$ and $N$ and $\mathrm{id}_K \otimes f$ preserves every filtration
step. -/
def IsMorphism (M₁ : FilteredPhiNModule p K₀ σ K D₁) (M₂ : FilteredPhiNModule p K₀ σ K D₂)
    (f : D₁ →ₗ[K₀] D₂) : Prop :=
  (∀ x : D₁, f (M₁.frobenius x) = M₂.frobenius (f x)) ∧
    (∀ x : D₁, f (M₁.monodromy x) = M₂.monodromy (f x)) ∧
    (∀ i : ℤ, (M₁.filtration i).map (f.baseChange K) ≤ M₂.filtration i)

/-- Unfolded definition of `FilteredPhiNModule.IsMorphism`. -/
theorem isMorphism_def (M₁ : FilteredPhiNModule p K₀ σ K D₁) (M₂ : FilteredPhiNModule p K₀ σ K D₂)
    (f : D₁ →ₗ[K₀] D₂) : M₁.IsMorphism M₂ f =
      ((∀ x : D₁, f (M₁.frobenius x) = M₂.frobenius (f x)) ∧
        (∀ x : D₁, f (M₁.monodromy x) = M₂.monodromy (f x)) ∧
        (∀ i : ℤ, (M₁.filtration i).map (f.baseChange K) ≤ M₂.filtration i)) := rfl

/-- A $K_0$-linear equivalence $e : D_1 \simeq_{K_0} D_2$ is an **isomorphism of filtered
$(\varphi, N)$-modules** if it intertwines $\varphi$ and $N$ and its scalar extension maps
$M_1.\mathrm{filtration}\,i$ onto $M_2.\mathrm{filtration}\,i$ for all $i \in \mathbb{Z}$. -/
def IsIso (M₁ : FilteredPhiNModule p K₀ σ K D₁) (M₂ : FilteredPhiNModule p K₀ σ K D₂)
    (e : D₁ ≃ₗ[K₀] D₂) : Prop :=
  (∀ x : D₁, e (M₁.frobenius x) = M₂.frobenius (e x)) ∧
    (∀ x : D₁, e (M₁.monodromy x) = M₂.monodromy (e x)) ∧
    (∀ i : ℤ, (M₁.filtration i).map (e.toLinearMap.baseChange K) = M₂.filtration i)

/-- Unfolded definition of `FilteredPhiNModule.IsIso`. -/
theorem isIso_def (M₁ : FilteredPhiNModule p K₀ σ K D₁) (M₂ : FilteredPhiNModule p K₀ σ K D₂)
    (e : D₁ ≃ₗ[K₀] D₂) : M₁.IsIso M₂ e =
      ((∀ x : D₁, e (M₁.frobenius x) = M₂.frobenius (e x)) ∧
        (∀ x : D₁, e (M₁.monodromy x) = M₂.monodromy (e x)) ∧
        (∀ i : ℤ, (M₁.filtration i).map (e.toLinearMap.baseChange K) = M₂.filtration i)) := rfl

section MorphismIsoLemmas
variable {M₁ : FilteredPhiNModule p K₀ σ K D₁} {M₂ : FilteredPhiNModule p K₀ σ K D₂}
  {M₃ : FilteredPhiNModule p K₀ σ K D₃}

/-- Equivalence characterization of `FilteredPhiNModule.IsMorphism`. -/
@[simp, grind =] theorem isMorphism_iff {f : D₁ →ₗ[K₀] D₂} : M₁.IsMorphism M₂ f ↔
    (∀ x : D₁, f (M₁.frobenius x) = M₂.frobenius (f x)) ∧
      (∀ x : D₁, f (M₁.monodromy x) = M₂.monodromy (f x)) ∧
      (∀ i : ℤ, (M₁.filtration i).map (f.baseChange K) ≤ M₂.filtration i) := Iff.rfl

/-- Equivalence characterization of `FilteredPhiNModule.IsIso`. -/
@[simp, grind =] theorem isIso_iff {e : D₁ ≃ₗ[K₀] D₂} : M₁.IsIso M₂ e ↔
    (∀ x : D₁, e (M₁.frobenius x) = M₂.frobenius (e x)) ∧
      (∀ x : D₁, e (M₁.monodromy x) = M₂.monodromy (e x)) ∧
      (∀ i : ℤ, (M₁.filtration i).map (e.toLinearMap.baseChange K) = M₂.filtration i) := Iff.rfl

/-- The identity $K_0$-linear map is a filtered $(\varphi, N)$-morphism. -/
theorem IsMorphism.id (M : FilteredPhiNModule p K₀ σ K D₁) : M.IsMorphism M LinearMap.id :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ by rw [LinearMap.baseChange_id, Submodule.map_id]⟩

/-- Composition of filtered $(\varphi, N)$-morphisms is a filtered $(\varphi, N)$-morphism. -/
theorem IsMorphism.comp {g : D₂ →ₗ[K₀] D₃} {f : D₁ →ₗ[K₀] D₂}
    (hg : M₂.IsMorphism M₃ g) (hf : M₁.IsMorphism M₂ f) : M₁.IsMorphism M₃ (g.comp f) :=
  ⟨fun x ↦ by simp only [LinearMap.comp_apply, hf.1, hg.1],
   fun x ↦ by simp only [LinearMap.comp_apply, hf.2.1, hg.2.1], fun i ↦ by
     rw [LinearMap.baseChange_comp, Submodule.map_comp]
     exact (Submodule.map_mono (hf.2.2 i)).trans (hg.2.2 i)⟩

/-- Every filtered $(\varphi, N)$-isomorphism is a filtered $(\varphi, N)$-morphism. -/
theorem IsIso.isMorphism {e : D₁ ≃ₗ[K₀] D₂} (he : M₁.IsIso M₂ e) :
    M₁.IsMorphism M₂ e.toLinearMap := ⟨he.1, he.2.1, fun i ↦ (he.2.2 i).le⟩

/-- Reflexivity of filtered $(\varphi, N)$-isomorphism. -/
theorem IsIso.refl (M : FilteredPhiNModule p K₀ σ K D₁) : M.IsIso M (LinearEquiv.refl K₀ D₁) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun i ↦ by
    change (M.filtration i).map ((LinearMap.id : D₁ →ₗ[K₀] D₁).baseChange K) = M.filtration i
    rw [LinearMap.baseChange_id, Submodule.map_id]⟩

/-- Symmetry of filtered $(\varphi, N)$-isomorphism. -/
theorem IsIso.symm {e : D₁ ≃ₗ[K₀] D₂} (he : M₁.IsIso M₂ e) : M₂.IsIso M₁ e.symm :=
  ⟨fun y ↦ e.injective (by rw [e.apply_symm_apply, he.1, e.apply_symm_apply]),
   fun y ↦ e.injective (by rw [e.apply_symm_apply, he.2.1, e.apply_symm_apply]), fun i ↦ by
     have hid : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id :=
       LinearMap.ext e.symm_apply_apply
     rw [← he.2.2 i, ← Submodule.map_comp, ← LinearMap.baseChange_comp, hid,
       LinearMap.baseChange_id, Submodule.map_id]⟩

/-- Transitivity of filtered $(\varphi, N)$-isomorphism. -/
theorem IsIso.trans {e₁ : D₁ ≃ₗ[K₀] D₂} {e₂ : D₂ ≃ₗ[K₀] D₃}
    (he₁ : M₁.IsIso M₂ e₁) (he₂ : M₂.IsIso M₃ e₂) : M₁.IsIso M₃ (e₁.trans e₂) :=
  ⟨fun x ↦ by simp only [LinearEquiv.trans_apply, he₁.1, he₂.1],
   fun x ↦ by simp only [LinearEquiv.trans_apply, he₁.2.1, he₂.2.1], fun i ↦ by
     change (M₁.filtration i).map ((e₂.toLinearMap.comp e₁.toLinearMap).baseChange K) = _
     rw [LinearMap.baseChange_comp, Submodule.map_comp, he₁.2.2 i, he₂.2.2 i]⟩

/-- Filtered $(\varphi, N)$-isomorphic modules have identical Hodge endpoints. -/
theorem IsIso.hodgeEndpoint_eq {e : D₁ ≃ₗ[K₀] D₂} (he : M₁.IsIso M₂ e) :
    M₁.hodgeEndpoint = M₂.hodgeEndpoint := by
  have hEq : Submodule.pushforwardZFiltration (e.baseChange K₀ K D₁ D₂).toLinearMap M₁.filtration =
      M₂.filtration := funext he.2.2
  rw [hodgeEndpoint_def, hodgeEndpoint_def, ← hEq, Submodule.hodgeEndpoint_pushforward_linearEquiv]

section FiniteDimensionalIso
variable [FiniteDimensional K₀ D₁] [FiniteDimensional K₀ D₂]

/-- Filtered $(\varphi, N)$-isomorphic finite-dimensional modules have identical Newton
endpoints under any $\sigma$-invariant additive valuation $v$. -/
theorem IsIso.newtonEndpoint_eq {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom) {e : D₁ ≃ₗ[K₀] D₂} (he : M₁.IsIso M₂ e) :
    M₁.newtonEndpoint v = M₂.newtonEndpoint v := by
  let b := Module.finBasis K₀ D₁
  rw [newtonEndpoint_def, newtonEndpoint_def, M₁.frobenius.newtonEndpoint_eq_basis hv b,
    M₂.frobenius.newtonEndpoint_eq_basis hv (b.map e), Module.Basis.newtonEndpoint_def,
    Module.Basis.newtonEndpoint_def]
  congr 2; ext i j
  simp only [Module.Basis.semilinearToMatrix_apply, Module.Basis.map_apply, LinearEquiv.coe_coe]
  rw [← he.1 (b j), Module.Basis.map_repr, LinearEquiv.trans_apply, e.symm_apply_apply]

private lemma IsIso.isWeaklyAdmissible_of_right {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom) {e : D₁ ≃ₗ[K₀] D₂} (he : M₁.IsIso M₂ e)
    (h₂ : M₂.IsWeaklyAdmissible v) : M₁.IsWeaklyAdmissible v := by
  refine ⟨by rw [he.newtonEndpoint_eq hv, he.hodgeEndpoint_eq]; exact h₂.1, fun D' hD' ↦ ?_⟩
  let D'₂ := D'.map e.toLinearMap; let eSub : D' ≃ₗ[K₀] D'₂ := e.submoduleMap D'
  have hD'₂ : M₂.IsPhiNStable D'₂ :=
    ⟨by rintro _ ⟨x, hx, rfl⟩; exact ⟨M₁.frobenius x, hD'.1 x hx, he.1 x⟩,
     by rintro _ ⟨x, hx, rfl⟩; exact ⟨M₁.monodromy x, hD'.2 x hx, he.2.1 x⟩⟩
  have hcomm : (e.toLinearMap.baseChange K).comp (D'.subtype.baseChange K) =
      (D'₂.subtype.baseChange K).comp (eSub.toLinearMap.baseChange K) := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp]; congr 1
  have heSub : (M₁.subobject D' hD').IsIso (M₂.subobject D'₂ hD'₂) eSub :=
    ⟨fun x ↦ Subtype.ext (he.1 x.1), fun x ↦ Subtype.ext (he.2.1 x.1), fun i ↦ by
      let eK := e.baseChange K₀ K D₁ D₂; let eSubK := eSub.baseChange K₀ K D' D'₂
      ext z; obtain ⟨u, rfl⟩ := eSubK.surjective z
      have hcu : eK (D'.subtype.baseChange K u) = D'₂.subtype.baseChange K (eSubK u) :=
        LinearMap.congr_fun hcomm u
      simp only [subobject_filtration, Submodule.pullbackZFiltration_apply, Submodule.mem_map,
        Submodule.mem_comap]
      exact ⟨by rintro ⟨w, hw, hwu⟩; obtain rfl := eSubK.injective hwu
                rw [← he.2.2 i, ← hcu]; exact Submodule.mem_map_of_mem hw,
             fun hz ↦ by rw [← he.2.2 i] at hz; obtain ⟨v₀, hv₀, hv₀eq⟩ := hz
                         exact ⟨u, (eK.injective (hv₀eq.trans hcu.symm)) ▸ hv₀, rfl⟩⟩⟩
  rw [heSub.hodgeEndpoint_eq, heSub.newtonEndpoint_eq hv]; exact h₂.2 D'₂ hD'₂

/-- **Invariance of weak admissibility under filtered $(\varphi, N)$-isomorphism**. -/
theorem IsIso.isWeaklyAdmissible_iff {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom) {e : D₁ ≃ₗ[K₀] D₂} (he : M₁.IsIso M₂ e) :
    M₁.IsWeaklyAdmissible v ↔ M₂.IsWeaklyAdmissible v :=
  ⟨fun h₁ ↦ he.symm.isWeaklyAdmissible_of_right hv h₁,
   fun h₂ ↦ he.isWeaklyAdmissible_of_right hv h₂⟩

end FiniteDimensionalIso
end MorphismIsoLemmas

/-- Non-vacuity witness for `FilteredPhiNModule.IsMorphism` and `FilteredPhiNModule.IsIso`. -/
theorem exists_isIso_padic (p : ℕ) [Fact p.Prime] :
    ∃ e : (Fin 2 → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin 2 → ℚ_[p]),
      (steinbergPadicModule p).IsIso (steinbergPadicModule p) e :=
  ⟨LinearEquiv.refl ℚ_[p] _, IsIso.refl (steinbergPadicModule p)⟩

/-- Non-tautology witness for `FilteredPhiNModule.IsMorphism` and `FilteredPhiNModule.IsIso`. -/
theorem exists_not_isMorphism_padic (p : ℕ) [hp : Fact p.Prime] :
    ∃ e : (Fin 2 → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin 2 → ℚ_[p]),
      ¬ (steinbergPadicModule p).IsMorphism (steinbergPadicModule p) e.toLinearMap := by
  refine ⟨{ (swapPadicModule p).frobenius with
    map_smul' := (swapPadicModule p).frobenius.map_smul }, fun h ↦ ?_⟩
  have h1 := congrFun (h.1 ![1, 0]) 1
  change (1 : ℚ_[p]) = (p : ℚ_[p]) * 1 at h1; rw [mul_one] at h1
  exact (by exact_mod_cast hp.out.ne_one : (p : ℚ_[p]) ≠ 1) h1.symm

end MorphismIso
end FilteredPhiNModule

/-! ### 3. Semilinear exterior powers, monodromy derivations, and exterior filtrations -/

namespace LinearMap

section SemilinearExteriorPower
variable {R S D₁ D₂ : Type*} [CommRing R] [CommRing S] {σ : R →+* S}
  [AddCommGroup D₁] [Module R D₁] [AddCommGroup D₂] [Module S D₂]

/-- The $\sigma$-semilinear $n$-th exterior power $\bigwedge^n \varphi$. -/
noncomputable def semilinearExteriorPower (n : ℕ) (φ : D₁ →ₛₗ[σ] D₂) :
    (⋀[R]^n D₁) →ₛₗ[σ] (⋀[S]^n D₂) :=
  let _ : Module R (⋀[S]^n D₂) := Module.compHom (⋀[S]^n D₂) σ
  let lin : (⋀[R]^n D₁) →ₗ[R] (⋀[S]^n D₂) := exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v ↦ exteriorPower.ιMulti S n (φ ∘ v)
      map_update_add' := fun _ _ _ _ ↦ by
        simp only [Function.comp_update, map_add, (exteriorPower.ιMulti S n).map_update_add]
      map_update_smul' := fun m i c x ↦ by
        simp only [Function.comp_update, φ.map_smulₛₗ]
        exact (exteriorPower.ιMulti S n).map_update_smul (φ ∘ m) i (σ c) (φ x)
      map_eq_zero_of_eq' := fun v _ _ hv hij ↦
        (exteriorPower.ιMulti S n).map_eq_zero_of_eq (φ ∘ v) (congrArg φ hv) hij }
  { toFun := lin.toFun, map_add' := lin.map_add', map_smul' := lin.map_smul' }

/-- Action of `LinearMap.semilinearExteriorPower n φ` on decomposable $n$-vectors. -/
@[simp, grind =] theorem semilinearExteriorPower_ιMulti (n : ℕ) (φ : D₁ →ₛₗ[σ] D₂)
    (v : Fin n → D₁) : semilinearExteriorPower n φ (exteriorPower.ιMulti R n v) =
      exteriorPower.ιMulti S n (φ ∘ v) := by
  let _ : Module R (⋀[S]^n D₂) := Module.compHom (⋀[S]^n D₂) σ
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v

end SemilinearExteriorPower

section ExteriorPowerDerivation
variable {R D : Type*} [CommRing R] [AddCommGroup D] [Module R D]

/-- The **exterior-power derivation** $N_{\wedge^n}(x_1 \wedge \dots \wedge x_n) =
\sum_r x_1 \wedge \dots \wedge N(x_r) \wedge \dots \wedge x_n$. -/
noncomputable def exteriorPowerDerivation (n : ℕ) (N : D →ₗ[R] D) : (⋀[R]^n D) →ₗ[R] (⋀[R]^n D) :=
  let ι := exteriorPower.ιMulti R n
  exteriorPower.alternatingMapLinearEquiv
    { toFun := fun v ↦ ∑ r : Fin n, ι (Function.update v r (N (v r)))
      map_update_add' := fun {inst} m i x y ↦ by
        rcases Subsingleton.elim inst (instDecidableEqFin n) with rfl
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rcases eq_or_ne r i with rfl | hri
        · simp only [Function.update_self, Function.update_idem, map_add, ι.map_update_add]
        · simp_rw [Function.update_of_ne hri, Function.update_comm hri.symm]
          exact ι.map_update_add ..
      map_update_smul' := fun {inst} m i c x ↦ by
        rcases Subsingleton.elim inst (instDecidableEqFin n) with rfl
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rcases eq_or_ne r i with rfl | hri
        · simp only [Function.update_self, Function.update_idem, map_smul, ι.map_update_smul,
            RingHom.id_apply]
        · simp_rw [Function.update_of_ne hri, Function.update_comm hri.symm]
          exact ι.map_update_smul ..
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        rw [← Finset.sum_sdiff (Finset.subset_univ ({i, j} : Finset (Fin n))), Finset.sum_pair hij]
        have hrest : ∑ r ∈ Finset.univ \ {i, j}, ι (Function.update v r (N (v r))) = 0 :=
          Finset.sum_eq_zero fun r hr ↦ by
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
            exact ι.map_eq_zero_of_eq _ (by
              rw [Function.update_of_ne (Ne.symm hr.2.1), Function.update_of_ne (Ne.symm hr.2.2),
                hv]) hij
        have hswap : Function.update v j (N (v j)) =
            (Function.update v i (N (v i))) ∘ Equiv.swap i j := by
          ext k; rcases eq_or_ne k i with rfl | hki
          · simp [Function.update_of_ne hij, Function.update_of_ne hij.symm, hv]
          · rcases eq_or_ne k j with rfl | hkj <;> simp [Equiv.swap_apply_of_ne_of_ne, *]
        rw [hrest, zero_add, hswap, ι.map_swap _ hij, add_neg_cancel] }

/-- Action of `LinearMap.exteriorPowerDerivation n N` on decomposable $n$-vectors. -/
@[simp, grind =] theorem exteriorPowerDerivation_ιMulti (n : ℕ) (N : D →ₗ[R] D) (v : Fin n → D) :
    exteriorPowerDerivation n N (exteriorPower.ιMulti R n v) =
      ∑ r : Fin n, exteriorPower.ιMulti R n (Function.update v r (N (v r))) :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ v

/-- If $N : D \to_R D$ is nilpotent, then `exteriorPowerDerivation n N` is also nilpotent. -/
theorem isNilpotent_exteriorPowerDerivation (n : ℕ) {N : D →ₗ[R] D} (hN : IsNilpotent N) :
    IsNilpotent (exteriorPowerDerivation n N) := by
  obtain ⟨k, hk⟩ := hN
  have hstep : ∀ (t : ℕ) (v : Fin n → D),
      ((exteriorPowerDerivation n N) ^ t) (exteriorPower.ιMulti R n v) =
        ∑ f : Fin t → Fin n, exteriorPower.ιMulti R n
          (fun r ↦ (N ^ (Finset.univ.filter fun s ↦ f s = r).card) (v r)) := fun t ↦ by
    induction t with
    | zero => intro v; simp
    | succ m ih =>
      intro v; rw [pow_succ', mul_apply_eq_comp, ih v, map_sum]
      simp_rw [exteriorPowerDerivation_ιMulti]; rw [Finset.sum_comm]; symm
      rw [← (Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin n)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r₀ _ ↦ Finset.sum_congr rfl fun f _ ↦
        congrArg _ (funext fun r ↦ ?_)
      have hfilt : (Finset.univ.filter fun s : Fin (m + 1) ↦
          Fin.consEquiv (fun _ : Fin (m + 1) ↦ Fin n) (r₀, f) s = r).card =
          (if r₀ = r then 1 else 0) + (Finset.univ.filter fun s : Fin m ↦ f s = r).card := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
        simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
      rcases eq_or_ne r r₀ with rfl | hrr
      · rw [Function.update_self, hfilt]; simp only [↓reduceIte]
        rw [add_comm, pow_succ', mul_apply_eq_comp]
      · rw [Function.update_of_ne hrr, hfilt]; simp [hrr.symm]
  refine ⟨n * k + 1, exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ ?_⟩
  rw [compAlternatingMap_apply, compAlternatingMap_apply, LinearMap.zero_apply, hstep]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  have hsum : ∑ r : Fin n, (Finset.univ.filter fun s : Fin (n * k + 1) ↦ f s = r).card =
      n * k + 1 := by simpa using (Finset.card_eq_sum_card_fiberwise
    (f := f) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
  obtain ⟨r, -, hr⟩ : ∃ r ∈ (Finset.univ : Finset (Fin n)),
      k ≤ (Finset.univ.filter fun s ↦ f s = r).card := by
    by_contra! hlt; rcases eq_or_ne k 0 with rfl | hk0
    · exact absurd (hlt (f 0) (Finset.mem_univ _)) (Nat.not_lt_zero _)
    · have hle := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦
        Nat.le_sub_one_of_lt (hlt r (Finset.mem_univ r))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      have hmul : n * (k - 1) + n = n * k := by
        rw [← Nat.mul_add_one, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
      have := Fin.pos (f 0); omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr
  exact (exteriorPower.ιMulti R n).map_coord_zero r
    (by rw [hd, pow_add, mul_apply_eq_comp, hk, LinearMap.zero_apply])

end ExteriorPowerDerivation

/-- Every nilpotent linear endomorphism of a space of dimension at most $1$ over a field is $0$. -/
theorem eq_zero_of_isNilpotent_of_finrank_le_one {F D : Type*} [Field F] [AddCommGroup D]
    [Module F D] [FiniteDimensional F D] (hdim : Module.finrank F D ≤ 1)
    {N : D →ₗ[F] D} (hN : IsNilpotent N) : N = 0 := by
  by_contra hne
  have hfr_lt := Submodule.finrank_lt (mt LinearMap.ker_eq_top.mp hne)
  have hinj : Function.Injective N :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  obtain ⟨k, hk⟩ := hN; obtain ⟨x, hx⟩ := DFunLike.ne_iff.mp hne
  have hx0 : x ≠ 0 := fun h0 ↦ hx (by rw [h0, map_zero, LinearMap.zero_apply])
  have hpow : Function.Injective (N ^ k) := fun a b hab ↦
    hinj.iterate k (by simpa only [pow_apply_eq_iterate] using hab)
  exact hx0 (hpow (by rw [hk, LinearMap.zero_apply, map_zero]))

end LinearMap

namespace LinearEquiv

section SemilinearExteriorPowerEquiv
variable {K₀ D : Type*} [CommRing K₀] {σ : K₀ ≃+* K₀} [AddCommGroup D] [Module K₀ D]

/-- The $\sigma$-semilinear $n$-th exterior power equivalence $\bigwedge^n \varphi$. -/
noncomputable def semilinearExteriorPowerEquiv (n : ℕ) (φ : D ≃ₛₗ[σ.toRingHom] D) :
    (⋀[K₀]^n D) ≃ₛₗ[σ.toRingHom] (⋀[K₀]^n D) :=
  LinearEquiv.ofLinearMap (LinearMap.semilinearExteriorPower n φ.toLinearMap)
    (LinearMap.semilinearExteriorPower n φ.symm.toLinearMap)
    (exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ by
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
        LinearMap.semilinearExteriorPower_ιMulti]; congr 1; ext i; exact φ.apply_symm_apply (v i))
    (exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ by
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
        LinearMap.semilinearExteriorPower_ιMulti]; congr 1; ext i; exact φ.symm_apply_apply (v i))

/-- Action of `LinearEquiv.semilinearExteriorPowerEquiv n φ` on decomposable $n$-vectors. -/
@[simp, grind =] theorem semilinearExteriorPowerEquiv_ιMulti (n : ℕ) (φ : D ≃ₛₗ[σ.toRingHom] D)
    (v : Fin n → D) : semilinearExteriorPowerEquiv n φ (exteriorPower.ιMulti K₀ n v) =
      exteriorPower.ιMulti K₀ n (φ ∘ v) :=
  LinearMap.semilinearExteriorPower_ιMulti n φ.toLinearMap v

end SemilinearExteriorPowerEquiv

section SemilinearExteriorField
variable {K₀ D : Type*} [Field K₀] {σ : K₀ ≃+* K₀} [AddCommGroup D] [Module K₀ D]

/-- The Frobenius–monodromy relation $N(\varphi(x)) = p \cdot \varphi(N(x))$ passes to
$\bigwedge^n_{K_0} D$. -/
theorem exteriorPowerDerivation_semilinearExteriorPowerEquiv [FiniteDimensional K₀ D]
    (p : ℕ) (φ : D ≃ₛₗ[σ.toRingHom] D) (N : D →ₗ[K₀] D)
    (hcomm : ∀ x : D, N (φ x) = (p : K₀) • φ (N x)) (n : ℕ) (z : ⋀[K₀]^n D) :
    LinearMap.exteriorPowerDerivation n N (semilinearExteriorPowerEquiv n φ z) =
      (p : K₀) • semilinearExteriorPowerEquiv n φ (LinearMap.exteriorPowerDerivation n N z) := by
  let b := (Module.finBasis K₀ D).exteriorPower n
  let Φ := semilinearExteriorPowerEquiv n φ; let N' := LinearMap.exteriorPowerDerivation n N
  have hbasis : ∀ s, N' (Φ (b s)) = (p : K₀) • Φ (N' (b s)) := fun s ↦ by
    have hb : b s = exteriorPower.ιMulti K₀ n
        (Module.finBasis K₀ D ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := by
      simp [b, Module.Basis.exteriorPower, exteriorPower.ιMulti_family]
    rw [hb]; simp only [Φ, N', semilinearExteriorPowerEquiv_ιMulti,
      LinearMap.exteriorPowerDerivation_ιMulti, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      simp only [Function.comp_apply, hcomm, (exteriorPower.ιMulti K₀ n).map_update_smul,
        Function.comp_update]
  change N' (Φ z) = (p : K₀) • Φ (N' z)
  conv_lhs => rw [← b.sum_repr z]
  conv_rhs => rw [← b.sum_repr z]
  rw [map_sum, map_sum, map_sum, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [Φ.map_smulₛₗ, N'.map_smul, hbasis s, N'.map_smul, Φ.map_smulₛₗ, smul_comm]

/-- On $\bigwedge^d_{K_0} D$, $\bigwedge^d \varphi$ scales $b_0 \wedge \dots \wedge b_{d-1}$ by
$\det A_b(\varphi)$. -/
theorem semilinearExteriorPowerEquiv_basis_eq_det_smul {d : ℕ}
    (b : Module.Basis (Fin d) K₀ D) (φ : D ≃ₛₗ[σ.toRingHom] D) :
    semilinearExteriorPowerEquiv d φ (exteriorPower.ιMulti K₀ d b) =
      (b.semilinearToMatrix φ.toLinearMap).det • exteriorPower.ιMulti K₀ d b := by
  rw [semilinearExteriorPowerEquiv_ιMulti, b.exteriorPower_ιMulti_eq_det_smul (φ ∘ b),
    Module.Basis.det_apply]; rfl

private lemma topExteriorPowerEquiv_mul_eq {d : ℕ}
    (b : Module.Basis (Fin d) K₀ D) (φ : D ≃ₛₗ[σ.toRingHom] D)
    {w : ⋀[K₀]^d D} {lam : K₀} (heig : semilinearExteriorPowerEquiv d φ w = lam • w) :
    lam * b.exteriorPowerTopEquiv w =
      σ.toRingHom (b.exteriorPowerTopEquiv w) * (b.semilinearToMatrix φ.toLinearMap).det := by
  let c := b.exteriorPowerTopEquiv w
  have hw : w = c • exteriorPower.ιMulti K₀ d b :=
    (b.exteriorPowerTopEquiv.symm_apply_apply w).symm.trans (b.exteriorPowerTopEquiv_symm_apply c)
  have h1 : semilinearExteriorPowerEquiv d φ w =
      (σ.toRingHom c * (b.semilinearToMatrix φ.toLinearMap).det) • exteriorPower.ιMulti K₀ d b := by
    rw [hw, (semilinearExteriorPowerEquiv d φ).map_smulₛₗ,
      semilinearExteriorPowerEquiv_basis_eq_det_smul, smul_smul]
  have h3 := congrArg b.exteriorPowerTopEquiv (heig.symm.trans h1)
  rw [show lam • w = (lam * c) • exteriorPower.ιMulti K₀ d b by rw [hw, smul_smul], map_smul,
    map_smul, b.exteriorPowerTopEquiv_apply_ιMulti, b.det_self] at h3
  simpa only [smul_eq_mul, mul_one] using h3

/-- Any eigenvalue of $\bigwedge^d \varphi$ on a nonzero $w \in \bigwedge^d_{K_0} D$ is nonzero. -/
theorem eigenvalue_semilinearExteriorPowerEquiv_ne_zero {d : ℕ}
    (b : Module.Basis (Fin d) K₀ D) (φ : D ≃ₛₗ[σ.toRingHom] D)
    {w : ⋀[K₀]^d D} (hw : w ≠ 0) {lam : K₀}
    (heig : semilinearExteriorPowerEquiv d φ w = lam • w) : lam ≠ 0 :=
  left_ne_zero_of_mul <| (topExteriorPowerEquiv_mul_eq b φ heig).symm ▸
    mul_ne_zero ((map_ne_zero σ.toRingHom).mpr (mt b.exteriorPowerTopEquiv.map_eq_zero_iff.mp hw))
      (b.det_semilinearToMatrix_ne_zero φ)

/-- Under a $\sigma$-invariant valuation $v$, `v.intVal lam` for an eigenvalue $\lambda$ of
$\bigwedge^d \varphi$ on a nonzero $w$ equals `b.newtonEndpoint v φ.toLinearMap`. -/
theorem intVal_eigenvalue_semilinearExteriorPowerEquiv {v : AddValuation K₀ (WithTop ℤ)}
    (hv : v.IsSigmaInvariant σ.toRingHom) {d : ℕ} (b : Module.Basis (Fin d) K₀ D)
    (φ : D ≃ₛₗ[σ.toRingHom] D) {w : ⋀[K₀]^d D} (hw : w ≠ 0) {lam : K₀}
    (heig : semilinearExteriorPowerEquiv d φ w = lam • w) :
    v.intVal lam = b.newtonEndpoint v φ.toLinearMap := by
  have hc0 : b.exteriorPowerTopEquiv w ≠ 0 := mt b.exteriorPowerTopEquiv.map_eq_zero_iff.mp hw
  have hval := congrArg v.intVal (topExteriorPowerEquiv_mul_eq b φ heig)
  rw [v.intVal_mul_of_ne_zero (eigenvalue_semilinearExteriorPowerEquiv_ne_zero b φ hw heig) hc0,
    v.intVal_mul_of_ne_zero ((map_ne_zero σ.toRingHom).mpr hc0)
      (b.det_semilinearToMatrix_ne_zero φ),
    hv.intVal_apply, ← b.newtonEndpoint_def v φ.toLinearMap] at hval; omega

end SemilinearExteriorField
end LinearEquiv

namespace Submodule

section ExteriorFiltration
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The **Cauchy exterior filtration** on $\bigwedge^n_K V$ induced by a $\mathbb{Z}$-filtration
$F : \mathbb{Z} \to \mathrm{Submodule}\,K\,V$. -/
noncomputable def exteriorZFiltration (n : ℕ) (F : ℤ → Submodule K V) :
    ℤ → Submodule K (⋀[K]^n V) := fun m ↦ ⨆ (u : Fin n → ℤ) (_ : m ≤ ∑ r, u r), Submodule.span K
  (Set.range fun v : (r : Fin n) → F (u r) ↦ exteriorPower.ιMulti K n (fun r ↦ (v r).1))

/-- Unfolded definition of `Submodule.exteriorZFiltration`. -/
theorem exteriorZFiltration_def (n : ℕ) (F : ℤ → Submodule K V) :
    exteriorZFiltration n F = fun m ↦ ⨆ (u : Fin n → ℤ) (_ : m ≤ ∑ r, u r), Submodule.span K
      (Set.range fun v : (r : Fin n) → F (u r) ↦ exteriorPower.ιMulti K n (fun r ↦ (v r).1)) := rfl

/-- Evaluation of `Submodule.exteriorZFiltration` at degree $m \in \mathbb{Z}$. -/
@[simp, grind =] theorem exteriorZFiltration_apply (n : ℕ) (F : ℤ → Submodule K V) (m : ℤ) :
    exteriorZFiltration n F m = ⨆ (u : Fin n → ℤ) (_ : m ≤ ∑ r, u r), Submodule.span K
      (Set.range fun v : (r : Fin n) → F (u r) ↦ exteriorPower.ιMulti K n (fun r ↦ (v r).1)) := rfl

/-- An adapted basis $(b, w)$ of $F$ induces an adapted basis `b.exteriorPower n` of
`exteriorZFiltration n F` with summed weights. -/
theorem IsAdaptedZBasis.exteriorPower {d n : ℕ} {b : Module.Basis (Fin d) K V} {w : Fin d → ℤ}
    {F : ℤ → Submodule K V} (hb : IsAdaptedZBasis F b w) :
    IsAdaptedZBasis (exteriorZFiltration n F) (b.exteriorPower n)
      (fun s : ↑(Set.powersetCard (Fin d) n) ↦
        ∑ r : Fin n, w (Set.powersetCard.ofFinEmbEquiv.symm s r)) := by
  let ι := exteriorPower.ιMulti K (M := V) n; intro m; apply le_antisymm
  · rw [exteriorZFiltration_apply, iSup_le_iff]; intro u; rw [iSup_le_iff]; intro hu
    rw [Submodule.span_le]; rintro _ ⟨v, rfl⟩; rw [SetLike.mem_coe]
    have hv_sum : ι (fun r ↦ (v r).1) = ι (fun r ↦ ∑ j : Fin d, b.repr (v r).1 j • b j) :=
      congrArg _ (funext fun r ↦ (b.sum_repr (v r).1).symm)
    change ι _ ∈ _; rw [hv_sum, ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum_finset]
    refine Submodule.sum_mem _ fun f _ ↦ ?_
    rw [MultilinearMap.map_smul_univ, AlternatingMap.coe_multilinearMap]
    by_cases hinj : Function.Injective f
    · by_cases hsupp : ∀ r, b.repr (v r).1 (f r) ≠ 0
      · have hle : ∀ r, u r ≤ w (f r) := fun r ↦ by
          by_contra hlt; exact hsupp r
            (((isAdaptedZBasis_iff_repr b w).mp hb (u r) (v r).1).mp (v r).2 (f r) (not_le.mp hlt))
        let τ := Tuple.sort f
        let emb : Fin n ↪o Fin d := OrderEmbedding.ofStrictMono (f ∘ τ)
          ((Tuple.monotone_sort f).strictMono_of_injective (hinj.comp τ.injective))
        let s := Set.powersetCard.ofFinEmbEquiv emb
        have hs_eq : Set.powersetCard.ofFinEmbEquiv.symm s = emb :=
          Set.powersetCard.ofFinEmbEquiv.symm_apply_apply emb
        have hperm : ι (b ∘ f) = Equiv.Perm.sign τ • b.exteriorPower n s := by
          have hb_ext : b.exteriorPower n s = ι (b ∘ emb) := by
            simp [ι, Module.Basis.exteriorPower, exteriorPower.ιMulti_family, hs_eq]
          rw [hb_ext, show (b ∘ emb : Fin n → V) = (b ∘ f) ∘ τ from rfl,
            AlternatingMap.map_perm, smul_smul, Int.units_mul_self, one_smul]
        rw [show (fun r ↦ b (f r)) = b ∘ f from rfl, hperm, smul_comm]
        refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, ?_, rfl⟩))
        simp only [Set.mem_ofPred_eq, hs_eq]
        exact hu.trans ((Finset.sum_le_sum fun r _ ↦ hle r).trans_eq
          (Equiv.sum_comp τ (fun j ↦ w (f j))).symm)
      · push Not at hsupp; obtain ⟨r, hr⟩ := hsupp
        rw [Finset.prod_eq_zero (Finset.mem_univ r) hr, zero_smul]; exact Submodule.zero_mem _
    · obtain ⟨i, j, hij_eq, hij_ne⟩ := Function.not_injective_iff.mp hinj
      rw [ι.map_eq_zero_of_eq _ (congrArg b hij_eq) hij_ne, smul_zero]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]; rintro _ ⟨s, hs, rfl⟩; rw [SetLike.mem_coe]
    let emb := Set.powersetCard.ofFinEmbEquiv.symm s
    have hb_ext : b.exteriorPower n s = ι (b ∘ emb) := by
      simp [ι, Module.Basis.exteriorPower, exteriorPower.ιMulti_family, emb]
    rw [hb_ext, exteriorZFiltration_apply]
    refine Submodule.mem_iSup_of_mem (fun r ↦ w (emb r)) (Submodule.mem_iSup_of_mem hs ?_)
    exact Submodule.subset_span ⟨fun r ↦ ⟨b (emb r),
      hb (w (emb r)) ▸ Submodule.subset_span ⟨emb r, Set.mem_ofPred_eq.mpr le_rfl, rfl⟩⟩, rfl⟩

/-- `exteriorZFiltration n F` preserves exhaustiveness, separatedness, and antitonicity. -/
theorem IsExhaustiveSeparatedDecreasing.exteriorZFiltration [FiniteDimensional K V] (n : ℕ)
    {F : ℤ → Submodule K V} (hF : IsExhaustiveSeparatedDecreasing F) :
    IsExhaustiveSeparatedDecreasing (exteriorZFiltration n F) :=
  let ⟨_, _, hb⟩ := hF.exists_isAdaptedZBasis
  (hb.exteriorPower (n := n)).isExhaustiveSeparatedDecreasing

/-- The top Cauchy exterior filtration on $\bigwedge^{\dim_K V}_K V$ has Hodge endpoint $t_H(F)$. -/
theorem hodgeEndpoint_exteriorZFiltration_top [FiniteDimensional K V]
    {F : ℤ → Submodule K V} (hF : IsExhaustiveSeparatedDecreasing F) :
    hodgeEndpoint (exteriorZFiltration (Module.finrank K V) F) = hodgeEndpoint F := by
  obtain ⟨_, w, hb⟩ := hF.exists_isAdaptedZBasis; let d := Module.finrank K V
  let embId : Fin d ↪o Fin d := OrderEmbedding.ofStrictMono id strictMono_id
  let s₀ := Set.powersetCard.ofFinEmbEquiv embId
  have huniq : ∀ s : ↑(Set.powersetCard (Fin d) d), s = s₀ := fun s ↦ Subtype.ext <|
    (Finset.eq_univ_of_card (s : Finset (Fin d)) (by simp [Set.powersetCard.card_eq])).trans
      (Finset.eq_univ_of_card (s₀ : Finset (Fin d)) (by simp [Set.powersetCard.card_eq])).symm
  rw [(hb.exteriorPower (n := d)).hodgeEndpoint_eq_sum, hb.hodgeEndpoint_eq_sum,
    Finset.sum_eq_single s₀ (fun s _ hs ↦ absurd (huniq s) hs)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  dsimp only [s₀, embId]; rw [Equiv.symm_apply_apply]; rfl

end ExteriorFiltration
end Submodule

/-! ### 4. Exterior powers, determinant, rank-$1$ criterion, and Frobenius slope identity -/

namespace FilteredPhiNModule

section ExteriorAndDeterminant
variable {p : ℕ} {K₀ : Type*} [Field K₀] {σ : K₀ ≃+* K₀} {K : Type*} [Field K] [Algebra K₀ K]
  {D : Type*} [AddCommGroup D] [Module K₀ D] [FiniteDimensional K₀ D]

private lemma finrank_topExteriorPower :
    Module.finrank K₀ (⋀[K₀]^(Module.finrank K₀ D) D) = 1 := by
  rw [(Module.finBasis K₀ D).exteriorPowerTopEquiv.finrank_eq, Module.finrank_self]

variable (M : FilteredPhiNModule p K₀ σ K D)

/-- The **$n$-th exterior power** $\bigwedge^n_{K_0} \underline{D}$ of a finite-dimensional
filtered $(\varphi, N)$-module, with $\bigwedge^n \varphi$, $N_{\wedge^n}$, and the Cauchy exterior
filtration pushed forward along `TauCeti.exteriorPower.equivBaseChange`. -/
noncomputable def exteriorPower (n : ℕ) : FilteredPhiNModule p K₀ σ K (⋀[K₀]^n D) where
  frobenius := LinearEquiv.semilinearExteriorPowerEquiv n M.frobenius
  monodromy := LinearMap.exteriorPowerDerivation n M.monodromy
  filtration := Submodule.pushforwardZFiltration
    (TauCeti.exteriorPower.equivBaseChange (R := K₀) (M := D) K n).toLinearMap
    (Submodule.exteriorZFiltration n M.filtration)
  monodromy_nilpotent := LinearMap.isNilpotent_exteriorPowerDerivation n M.monodromy_nilpotent
  monodromy_frobenius :=
    LinearEquiv.exteriorPowerDerivation_semilinearExteriorPowerEquiv p M.frobenius M.monodromy
      M.monodromy_frobenius n
  filtration_exhaustiveSeparatedDecreasing :=
    (M.filtration_exhaustiveSeparatedDecreasing.exteriorZFiltration n).pushforward_linearEquiv
      (TauCeti.exteriorPower.equivBaseChange (R := K₀) (M := D) K n)

/-- The Frobenius bijection on `M.exteriorPower n` is the $n$-th semilinear exterior power of
`M.frobenius`. -/
@[simp] theorem exteriorPower_frobenius (n : ℕ) :
    (M.exteriorPower n).frobenius = LinearEquiv.semilinearExteriorPowerEquiv n M.frobenius := rfl

/-- The monodromy operator on `M.exteriorPower n` is the $n$-th exterior power derivation of
`M.monodromy`. -/
@[simp] theorem exteriorPower_monodromy (n : ℕ) :
    (M.exteriorPower n).monodromy = LinearMap.exteriorPowerDerivation n M.monodromy := rfl

/-- The Hodge filtration on `M.exteriorPower n` is the pushforward of the exterior filtration along
the base-change equivalence. -/
@[simp] theorem exteriorPower_filtration (n : ℕ) :
    (M.exteriorPower n).filtration = Submodule.pushforwardZFiltration
      (TauCeti.exteriorPower.equivBaseChange (R := K₀) (M := D) K n).toLinearMap
      (Submodule.exteriorZFiltration n M.filtration) := rfl

/-- The **determinant** $\det_{K_0} \underline{D} = \bigwedge^{\dim_{K_0} D}_{K_0} \underline{D}$
of a finite-dimensional filtered $(\varphi, N)$-module. -/
noncomputable def det : FilteredPhiNModule p K₀ σ K (⋀[K₀]^(Module.finrank K₀ D) D) :=
  M.exteriorPower (Module.finrank K₀ D)

/-- Unfolded definition of `FilteredPhiNModule.det`. -/
theorem det_def : M.det = M.exteriorPower (Module.finrank K₀ D) := rfl

/-- The Frobenius bijection on `M.det` is the top semilinear exterior power of `M.frobenius`. -/
@[simp] theorem det_frobenius : M.det.frobenius =
    LinearEquiv.semilinearExteriorPowerEquiv (Module.finrank K₀ D) M.frobenius := rfl

/-- The monodromy operator on `M.det` is the top exterior power derivation of `M.monodromy`. -/
@[simp] theorem det_monodromy : M.det.monodromy =
    LinearMap.exteriorPowerDerivation (Module.finrank K₀ D) M.monodromy := rfl

/-- The Hodge filtration on `M.det` is the pushforward of the top exterior filtration along the
base-change equivalence. -/
@[simp] theorem det_filtration : M.det.filtration = Submodule.pushforwardZFiltration
    (TauCeti.exteriorPower.equivBaseChange (R := K₀) (M := D) K (Module.finrank K₀ D)).toLinearMap
    (Submodule.exteriorZFiltration (Module.finrank K₀ D) M.filtration) := rfl

/-- The monodromy operator on $\det_{K_0} \underline{D}$ vanishes identically. -/
theorem det_monodromy_eq_zero : M.det.monodromy = 0 :=
  LinearMap.eq_zero_of_isNilpotent_of_finrank_le_one
    (finrank_topExteriorPower (K₀ := K₀) (D := D)).le M.det.monodromy_nilpotent

/-- The determinant filtered $(\varphi, N)$-module has the same Hodge endpoint as $M$. -/
theorem hodgeEndpoint_det : M.det.hodgeEndpoint = M.hodgeEndpoint := by
  rw [hodgeEndpoint_def, hodgeEndpoint_def, det_filtration,
    Submodule.hodgeEndpoint_pushforward_linearEquiv,
    show Module.finrank K₀ D = Module.finrank K (K ⊗[K₀] D) from Module.finrank_baseChange.symm]
  exact Submodule.hodgeEndpoint_exteriorZFiltration_top M.filtration_exhaustiveSeparatedDecreasing

section WithValuation
variable {v : AddValuation K₀ (WithTop ℤ)}

/-- Under a $\sigma$-invariant valuation $v$, $\det_{K_0} M$ has Newton endpoint $t_{N, v}(M)$. -/
theorem newtonEndpoint_det (hv : v.IsSigmaInvariant σ.toRingHom) :
    M.det.newtonEndpoint v = M.newtonEndpoint v := by
  let b := Module.finBasis K₀ D
  let bDet := (Module.Basis.singleton Unit K₀).map b.exteriorPowerTopEquiv.symm
  have hb0 : bDet () = exteriorPower.ιMulti K₀ (Module.finrank K₀ D) b := by simp [bDet]
  have hmat : (bDet.semilinearToMatrix M.det.frobenius.toLinearMap).det =
      (b.semilinearToMatrix M.frobenius.toLinearMap).det := by
    rw [Matrix.det_unique, Module.Basis.semilinearToMatrix_apply, LinearEquiv.coe_coe,
      det_frobenius, hb0, LinearEquiv.semilinearExteriorPowerEquiv_basis_eq_det_smul, ← hb0,
      LinearEquiv.map_smul, bDet.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  rw [newtonEndpoint_def, M.det.frobenius.newtonEndpoint_eq_basis hv bDet,
    Module.Basis.newtonEndpoint_def, hmat, newtonEndpoint_def,
    M.frobenius.newtonEndpoint_eq_basis hv b, Module.Basis.newtonEndpoint_def]

/-- **Rank-$1$ weak admissibility criterion**: when $\dim_{K_0} D = 1$, $M$ is weakly admissible
relative to $v$ iff $t_{N, v}(M) = t_H(M)$. -/
theorem isWeaklyAdmissible_iff_of_finrank_eq_one (hv : v.IsSigmaInvariant σ.toRingHom)
    (hdim : Module.finrank K₀ D = 1) :
    M.IsWeaklyAdmissible v ↔ M.newtonEndpoint v = M.hodgeEndpoint := by
  refine ⟨fun h ↦ h.1, fun hEq ↦ ⟨hEq, fun D' hD' ↦ ?_⟩⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hdim ▸ Submodule.finrank_le D') with h0 | h1
  · have hbot : D' = ⊥ := Submodule.finrank_eq_zero.mp h0
    have : Subsingleton D' := by subst hbot; infer_instance
    have : IsEmpty (Fin (Module.finrank K₀ D')) := by
      rw [Module.finrank_zero_of_subsingleton]; infer_instance
    have hfil : (M.subobject D' hD').filtration = Submodule.stepZFiltration K (K ⊗[K₀] D') 0 := by
      funext i; ext x; rw [Subsingleton.elim x 0]; simp [Submodule.stepZFiltration_apply]
    rw [hodgeEndpoint_def, hfil, Submodule.hodgeEndpoint_stepZFiltration, zero_mul,
      newtonEndpoint_def, LinearEquiv.newtonEndpoint_def, Module.Basis.newtonEndpoint_def,
      Matrix.det_isEmpty, v.intVal_one]
  · let e : D' ≃ₗ[K₀] D := (LinearEquiv.ofEq D' ⊤
      (Submodule.eq_top_of_finrank_eq (h1.trans hdim.symm))).trans Submodule.topEquiv
    have he_map : e.toLinearMap = D'.subtype := LinearMap.ext fun _ ↦ rfl
    have hiso : (M.subobject D' hD').IsIso M e := ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun i ↦ by
      rw [he_map, subobject_filtration, Submodule.pullbackZFiltration_apply]
      have hsurj : Function.Surjective (D'.subtype.baseChange K) :=
        LinearMap.lTensor_surjective K (he_map ▸ e.surjective)
      exact Submodule.map_comap_eq_self (by rw [LinearMap.range_eq_top.mpr hsurj]; exact le_top)⟩
    rw [hiso.hodgeEndpoint_eq, hiso.newtonEndpoint_eq hv, hEq]

/-- If $M$ is weakly admissible relative to $v$, then $\det_{K_0} M$ is weakly admissible. -/
theorem isWeaklyAdmissible_det (hv : v.IsSigmaInvariant σ.toRingHom)
    (hM : M.IsWeaklyAdmissible v) : M.det.IsWeaklyAdmissible v :=
  (M.det.isWeaklyAdmissible_iff_of_finrank_eq_one hv
    (finrank_topExteriorPower (K₀ := K₀) (D := D))).mpr
    (by rw [M.newtonEndpoint_det hv, M.hodgeEndpoint_det]; exact hM.1)

/-- **Determinant Frobenius eigenvalue Newton identity**: $v_0(\lambda) = t_{N, v}(M)$. -/
theorem intVal_eigenvalue_det_frobenius (hv : v.IsSigmaInvariant σ.toRingHom)
    {w : ⋀[K₀]^(Module.finrank K₀ D) D} (hw : w ≠ 0) {lam : K₀}
    (heig : M.det.frobenius w = lam • w) : v.intVal lam = M.newtonEndpoint v := by
  rw [LinearEquiv.intVal_eigenvalue_semilinearExteriorPowerEquiv hv (Module.finBasis K₀ D)
    M.frobenius hw heig, newtonEndpoint_def,
    M.frobenius.newtonEndpoint_eq_basis hv (Module.finBasis K₀ D)]

/-- **Determinant Frobenius eigenvalue slope identity**: $v_0(\lambda) = t_H(M)$. -/
theorem intVal_eigenvalue_det_frobenius_eq_hodgeEndpoint (hv : v.IsSigmaInvariant σ.toRingHom)
    (hM : M.IsWeaklyAdmissible v) {w : ⋀[K₀]^(Module.finrank K₀ D) D} (hw : w ≠ 0) {lam : K₀}
    (heig : M.det.frobenius w = lam • w) : v.intVal lam = M.hodgeEndpoint :=
  (M.intVal_eigenvalue_det_frobenius hv hw heig).trans hM.1

/-- **Determinant Frobenius slope–jump-sum identity**: $v_0(\lambda) = \sum_j r_j$. -/
theorem intVal_eigenvalue_det_frobenius_eq_sum_sortedJumps (hv : v.IsSigmaInvariant σ.toRingHom)
    (hM : M.IsWeaklyAdmissible v) {r : Fin (Module.finrank K (K ⊗[K₀] D)) → ℤ}
    (hr : Submodule.IsSortedFiltrationJumpTuple M.filtration r)
    {w : ⋀[K₀]^(Module.finrank K₀ D) D} (hw : w ≠ 0) {lam : K₀}
    (heig : M.det.frobenius w = lam • w) : v.intVal lam = ∑ j, r j := by
  rw [M.intVal_eigenvalue_det_frobenius_eq_hodgeEndpoint hv hM hw heig, hodgeEndpoint_def,
    hr.hodgeEndpoint_eq_sum M.filtration_exhaustiveSeparatedDecreasing]

end WithValuation
end ExteriorAndDeterminant

/-- Concrete $\mathbb{Q}_p$ witness: `(steinbergPadicModule p).det` has zero monodromy. -/
theorem steinbergPadicModule_det_monodromy_eq_zero (p : ℕ) [Fact p.Prime] :
    (steinbergPadicModule p).det.monodromy = 0 := (steinbergPadicModule p).det_monodromy_eq_zero

/-- Concrete $\mathbb{Q}_p$ witness: `(swapPadicModule p).det` is weakly admissible. -/
theorem isWeaklyAdmissible_swapPadicModule_det (p : ℕ) [Fact p.Prime] :
    (swapPadicModule p).det.IsWeaklyAdmissible (Padic.addValuation (p := p)) :=
  (swapPadicModule p).isWeaklyAdmissible_det (fun _ ↦ rfl) (isWeaklyAdmissible_swapPadicModule p)

/-- Concrete $\mathbb{Q}_p$ witness: `(scalarPPadicModule p).det` is not weakly admissible. -/
theorem not_isWeaklyAdmissible_scalarPPadicModule_det (p : ℕ) [Fact p.Prime] :
    ¬ (scalarPPadicModule p).det.IsWeaklyAdmissible (Padic.addValuation (p := p)) := fun h ↦ by
  have hEq := h.1
  rw [(scalarPPadicModule p).newtonEndpoint_det (fun _ ↦ rfl),
    (scalarPPadicModule p).hodgeEndpoint_det, newtonEndpoint_scalarPPadicModule p,
    hodgeEndpoint_scalarPPadicModule p] at hEq; omega

/-- Concrete $\mathbb{Q}_p$ negative witness for `FilteredPhiNModule.IsIso`:
`swapPadicModule p` and `scalarPPadicModule p` are not isomorphic as filtered
$(\varphi, N)$-modules, since one is weakly admissible and the other is not. -/
theorem not_isIso_swapPadicModule_scalarPPadicModule (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ℚ_[p]) ≃ₗ[ℚ_[p]] (Fin 2 → ℚ_[p])) :
    ¬ (swapPadicModule p).IsIso (scalarPPadicModule p) e := fun h ↦
  not_isWeaklyAdmissible_scalarPPadicModule p
    ((h.isWeaklyAdmissible_iff (fun _ ↦ rfl)).mp (isWeaklyAdmissible_swapPadicModule p))

end FilteredPhiNModule
