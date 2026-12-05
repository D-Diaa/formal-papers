module

public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Multi-Index Parameter Derivatives and Leibniz Formula

Develops coordinate multi-index differential operators `multiIdxDeriv` within open
subsets `O ⊆ (Fin p → ℝ)` taking values in real normed vector spaces, multi-index
sets `multiIdxSet`, binomial coefficients `multiIdxChoose`, composition with
continuous linear maps, and the general bilinear multi-index Leibniz formula.

## Main declarations

* `UnitAddTorus.multiIdxOrder`, `UnitAddTorus.multiIdxBasis`,
  `UnitAddTorus.multiIdxDeriv`, `UnitAddTorus.multiIdxLe`, `UnitAddTorus.multiIdxChoose`,
  `UnitAddTorus.multiIdxSet`.
* `ContinuousLinearMap.multiIdxDeriv_comp_left`, `LinearIsometry.norm_multiIdxDeriv_comp_left`,
  `ContinuousLinearMap.multiIdxDeriv_bilinear`.
-/

public section

noncomputable section

open Topology
open scoped ContDiff

namespace UnitAddTorus

/-! ### 1. Multi-Index Combinatorics and Differential Operators -/

section MultiIndexDeriv

variable {p : ℕ}

/-- Multi-index total order `|α| = ∑ i : Fin p, α i`. -/
def multiIdxOrder (α : Fin p → ℕ) : ℕ := ∑ i : Fin p, α i

theorem multiIdxOrder_def : (multiIdxOrder : (Fin p → ℕ) → ℕ) = fun α ↦ ∑ i : Fin p, α i := by rfl

@[simp, grind =] theorem multiIdxOrder_apply (α : Fin p → ℕ) :
    multiIdxOrder α = ∑ i : Fin p, α i := by rfl

theorem multiIdxOrder_zero (p : ℕ) : multiIdxOrder (0 : Fin p → ℕ) = 0 := by simp

theorem multiIdxOrder_add (α β : Fin p → ℕ) :
    multiIdxOrder (α + β) = multiIdxOrder α + multiIdxOrder β := by simp [Finset.sum_add_distrib]

theorem multiIdxOrder_single (i : Fin p) (n : ℕ) : multiIdxOrder (Pi.single i n) = n := by simp

private def multiIdxList (α : Fin p → ℕ) : List (Fin p → ℝ) :=
  (List.finRange p).flatMap fun i ↦ List.replicate (α i) (Pi.single i (1 : ℝ))

private theorem multiIdxList_length (α : Fin p → ℕ) :
    (multiIdxList α).length = multiIdxOrder α := by
  rw [multiIdxList, List.length_flatMap, multiIdxOrder_apply]; simp [Fin.sum_univ_def]

/-- Deterministic tuple of coordinate basis vectors matching multi-index `α`. -/
def multiIdxBasis (α : Fin p → ℕ) (m : Fin (multiIdxOrder α)) : Fin p → ℝ :=
  ((List.finRange p).flatMap fun i ↦ List.replicate (α i) (Pi.single i (1 : ℝ))).getD m.1 0

theorem multiIdxBasis_def (α : Fin p → ℕ) : multiIdxBasis α = fun m : Fin (multiIdxOrder α) ↦
    ((List.finRange p).flatMap fun i ↦ List.replicate (α i) (Pi.single i (1 : ℝ))).getD m.1 0 :=
  by rfl

@[simp, grind =] theorem multiIdxBasis_apply (α : Fin p → ℕ) (m : Fin (multiIdxOrder α)) :
    multiIdxBasis α m = ((List.finRange p).flatMap fun i ↦
      List.replicate (α i) (Pi.single i (1 : ℝ))).getD m.1 0 := by rfl

private theorem multiIdxBasis_eq_getElem (α : Fin p → ℕ) (m : Fin (multiIdxOrder α)) :
    multiIdxBasis α m = (multiIdxList α)[m.1]'(by rw [multiIdxList_length]; exact m.2) := by
  have hm : m.1 < (multiIdxList α).length := by rw [multiIdxList_length]; exact m.2
  dsimp only [multiIdxList] at hm
  rw [multiIdxBasis_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]; rfl

theorem norm_multiIdxBasis (α : Fin p → ℕ) (m : Fin (multiIdxOrder α)) :
    ‖multiIdxBasis α m‖ = 1 := by
  have hm : m.1 < (multiIdxList α).length := by rw [multiIdxList_length]; exact m.2
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.1 (List.getElem_mem hm)
  rw [multiIdxBasis_eq_getElem, List.eq_of_mem_replicate hi, Pi.norm_single, norm_one]

section DerivOps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Parameter multi-index derivative `∂_μ^α f(μ)` within `O`. -/
def multiIdxDeriv (O : Set (Fin p → ℝ)) (α : Fin p → ℕ) (f : (Fin p → ℝ) → E)
    (μ : Fin p → ℝ) : E := iteratedFDerivWithin ℝ (multiIdxOrder α) f O μ (multiIdxBasis α)

theorem multiIdxDeriv_def (O : Set (Fin p → ℝ)) (α : Fin p → ℕ) (f : (Fin p → ℝ) → E) :
    multiIdxDeriv O α f = fun μ ↦
      iteratedFDerivWithin ℝ (multiIdxOrder α) f O μ (multiIdxBasis α) := by rfl

@[simp, grind =] theorem multiIdxDeriv_apply (O : Set (Fin p → ℝ)) (α : Fin p → ℕ)
    (f : (Fin p → ℝ) → E) (μ : Fin p → ℝ) : multiIdxDeriv O α f μ =
      iteratedFDerivWithin ℝ (multiIdxOrder α) f O μ (multiIdxBasis α) := by rfl

theorem multiIdxDeriv_zero (O : Set (Fin p → ℝ)) (f : (Fin p → ℝ) → E) (μ : Fin p → ℝ) :
    multiIdxDeriv O 0 f μ = f μ := by
  have hz : ∀ {n : ℕ} (hn : n = 0) (v : Fin n → Fin p → ℝ),
      iteratedFDerivWithin ℝ n f O μ v = f μ := by
    rintro n rfl v; exact iteratedFDerivWithin_zero_apply v
  rw [multiIdxDeriv_apply]; exact hz (multiIdxOrder_zero p) _

theorem multiIdxDeriv_add {O : Set (Fin p → ℝ)} (hO : IsOpen O) {α : Fin p → ℕ}
    {f g : (Fin p → ℝ) → E} (hf : ContDiffOn ℝ (multiIdxOrder α) f O)
    (hg : ContDiffOn ℝ (multiIdxOrder α) g O) {μ : Fin p → ℝ} (hμ : μ ∈ O) :
    multiIdxDeriv O α (f + g) μ = multiIdxDeriv O α f μ + multiIdxDeriv O α g μ := by
  simp only [multiIdxDeriv_apply]
  rw [iteratedFDerivWithin_add_apply (hf.contDiffWithinAt hμ) (hg.contDiffWithinAt hμ)
    hO.uniqueDiffOn hμ, add_apply]

theorem multiIdxDeriv_smul {O : Set (Fin p → ℝ)} (hO : IsOpen O) {α : Fin p → ℕ} (c : ℝ)
    {f : (Fin p → ℝ) → E} (hf : ContDiffOn ℝ (multiIdxOrder α) f O) {μ : Fin p → ℝ} (hμ : μ ∈ O) :
    multiIdxDeriv O α (fun ν ↦ c • f ν) μ = c • multiIdxDeriv O α f μ := by
  simp only [multiIdxDeriv_apply]
  rw [show (fun ν ↦ c • f ν) = c • f from rfl,
    iteratedFDerivWithin_const_smul_apply (hf.contDiffWithinAt hμ) hO.uniqueDiffOn hμ, smul_apply]

end DerivOps

/-- Finset of multi-indices `β ≤ α`. -/
def multiIdxLe (α : Fin p → ℕ) : Finset (Fin p → ℕ) :=
  Fintype.piFinset fun j ↦ Finset.Iic (α j)

theorem multiIdxLe_def (α : Fin p → ℕ) :
    multiIdxLe α = Fintype.piFinset fun j ↦ Finset.Iic (α j) := by rfl

@[simp, grind =] theorem mem_multiIdxLe {α β : Fin p → ℕ} : β ∈ multiIdxLe α ↔ β ≤ α := by
  simp [multiIdxLe, Pi.le_def]

/-- Multi-index binomial coefficient `∏ j, (α j).choose (β j)`. -/
def multiIdxChoose (α β : Fin p → ℕ) : ℕ := ∏ j : Fin p, Nat.choose (α j) (β j)

theorem multiIdxChoose_def (α β : Fin p → ℕ) :
    multiIdxChoose α β = ∏ j : Fin p, Nat.choose (α j) (β j) := by rfl

@[simp, grind =] theorem multiIdxChoose_apply (α β : Fin p → ℕ) :
    multiIdxChoose α β = ∏ j : Fin p, Nat.choose (α j) (β j) := by rfl

/-- Finset of multi-indices `α : Fin p → ℕ` with `multiIdxOrder α ≤ q`. -/
def multiIdxSet (q : ℕ) : Finset (Fin p → ℕ) :=
  (Fintype.piFinset fun _ : Fin p ↦ Finset.range (q + 1)).filter fun α ↦ multiIdxOrder α ≤ q

theorem multiIdxSet_def (q : ℕ) : multiIdxSet (p := p) q =
    (Fintype.piFinset fun _ : Fin p ↦ Finset.range (q + 1)).filter
      fun α ↦ multiIdxOrder α ≤ q := by rfl

@[simp, grind =] theorem mem_multiIdxSet {q : ℕ} {α : Fin p → ℕ} :
    α ∈ multiIdxSet q ↔ multiIdxOrder α ≤ q := by
  simp only [multiIdxSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  exact fun h i ↦ Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h)

end MultiIndexDeriv

end UnitAddTorus

/-! ### 2. Linear Composition, Symmetry of Higher Derivatives & Leibniz Formula -/

section MathlibExt

open UnitAddTorus

theorem ContinuousLinearMap.multiIdxDeriv_comp_left {p : ℕ} {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set (Fin p → ℝ)}
    (hO : IsOpen O) {α : Fin p → ℕ} (L : E →L[ℝ] F) {f : (Fin p → ℝ) → E}
    (hf : ContDiffOn ℝ (multiIdxOrder α) f O) {μ : Fin p → ℝ} (hμ : μ ∈ O) :
    multiIdxDeriv O α (L ∘ f) μ = L (multiIdxDeriv O α f μ) := by
  simp only [multiIdxDeriv_apply]
  rw [L.iteratedFDerivWithin_comp_left (hf.contDiffWithinAt hμ) hO.uniqueDiffOn hμ le_rfl]; rfl

theorem LinearIsometry.norm_multiIdxDeriv_comp_left {p : ℕ} {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set (Fin p → ℝ)}
    (hO : IsOpen O) {α : Fin p → ℕ} (L : E →ₗᵢ[ℝ] F) {f : (Fin p → ℝ) → E}
    (hf : ContDiffOn ℝ (multiIdxOrder α) f O) {μ : Fin p → ℝ} (hμ : μ ∈ O) :
    ‖multiIdxDeriv O α (L ∘ f) μ‖ = ‖multiIdxDeriv O α f μ‖ := by
  have h : (⇑L ∘ f) = ⇑L.toContinuousLinearMap ∘ f := rfl
  rw [h, L.toContinuousLinearMap.multiIdxDeriv_comp_left hO hf hμ]; exact L.norm_map _

end MathlibExt

namespace UnitAddTorus

private theorem iteratedFDeriv_comp_perm {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {O : Set D} (hO : IsOpen O) {f : D → E}
    (hf : ContDiffOn ℝ n f O) {x : D} (hx : x ∈ O) (σ : Equiv.Perm (Fin n)) (u : Fin n → D) :
    iteratedFDeriv ℝ n f x (u ∘ σ) = iteratedFDeriv ℝ n f x u := by
  induction n generalizing f x with
  | zero => exact congrArg _ (Subsingleton.elim _ _)
  | succ n ih =>
    have hfix (τ : Equiv.Perm (Fin (n + 1))) (h0 : τ 0 = 0) (v : Fin (n + 1) → D) :
        iteratedFDeriv ℝ (n + 1) f x (v ∘ τ) = iteratedFDeriv ℝ (n + 1) f x v := by
      let τ' : Equiv.Perm (Fin n) :=
        { toFun := fun j ↦ (τ j.succ).pred
            (fun h ↦ Fin.succ_ne_zero j (τ.injective (h.trans h0.symm)))
          invFun := fun j ↦ (τ.symm j.succ).pred
            (fun h ↦ Fin.succ_ne_zero j
              (τ.symm.injective (h.trans (τ.symm_apply_eq.2 h0.symm).symm)))
          left_inv := fun j ↦ Fin.ext (by simp)
          right_inv := fun j ↦ Fin.ext (by simp) }
      have htail : Fin.tail (v ∘ τ) = Fin.tail v ∘ τ' := funext fun j ↦ by simp [Fin.tail, τ']
      rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left, Function.comp_apply,
        h0, htail]
      have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
        ((hf.contDiffAt (hO.mem_nhds hx)).iteratedFDeriv_right (m := (1 : ℕ)) (i := n)
          (by exact_mod_cast (by omega : 1 + n ≤ n + 1))).differentiableAt one_ne_zero
      rw [← fderiv_continuousMultilinear_apply_const_apply hdiff,
        ← fderiv_continuousMultilinear_apply_const_apply hdiff]
      have hfeq : fderiv ℝ (fun y ↦ iteratedFDeriv ℝ n f y (Fin.tail v ∘ τ')) x =
          fderiv ℝ (fun y ↦ iteratedFDeriv ℝ n f y (Fin.tail v)) x :=
        Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy ↦
          ih (hf.of_le (Nat.cast_le.2 (Nat.le_succ n))) hy τ' (Fin.tail v))
      exact congrArg (fun L ↦ L (v 0)) hfeq
    have hswap (m : ℕ) (v : Fin (m + 2) → D) (hf' : ContDiffOn ℝ (m + 2 : ℕ) f O) :
        iteratedFDeriv ℝ (m + 2) f x (v ∘ Equiv.swap 0 1) = iteratedFDeriv ℝ (m + 2) f x v := by
      let w := Fin.tail (Fin.tail v)
      have hw : Fin.tail (Fin.tail (v ∘ Equiv.swap 0 1)) = w := funext fun j ↦ by
        simp only [Fin.tail, Function.comp_apply, w]
        have hj0 : j.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
        have hj1 : j.succ.succ ≠ (1 : Fin (m + 2)) := Fin.ne_of_val_ne (by simp)
        rw [Equiv.swap_apply_of_ne_of_ne hj0 hj1]
      have hG : ContDiffAt ℝ 2 (fun z ↦ iteratedFDeriv ℝ m f z w) x := by
        simpa [Function.comp_def] using (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ D) E
          w).contDiff.contDiffAt.comp x ((hf'.contDiffAt (hO.mem_nhds hx)).iteratedFDeriv_right
            (m := (2 : ℕ)) (i := m) (by exact_mod_cast (by omega : 2 + m ≤ m + 2)))
      have hexp (u' : Fin (m + 2) → D) (hu' : Fin.tail (Fin.tail u') = w) :
          iteratedFDeriv ℝ (m + 2) f x u' =
            fderiv ℝ (fderiv ℝ (fun z ↦ iteratedFDeriv ℝ m f z w)) x (u' 0) (u' 1) := by
        have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (m + 1) f) x :=
          ((hf'.contDiffAt (hO.mem_nhds hx)).iteratedFDeriv_right (m := (1 : ℕ)) (i := m + 1)
            (by exact_mod_cast (by omega : 1 + (m + 1) ≤ m + 2))).differentiableAt one_ne_zero
        rw [iteratedFDeriv_succ_apply_left, ← fderiv_continuousMultilinear_apply_const_apply h1]
        have heq : (fun y ↦ iteratedFDeriv ℝ (m + 1) f y (Fin.tail u')) =ᶠ[𝓝 x]
            fun y ↦ fderiv ℝ (fun z ↦ iteratedFDeriv ℝ m f z w) y (u' 1) := by
          filter_upwards [hO.mem_nhds hx] with y hy
          have h0 : DifferentiableAt ℝ (iteratedFDeriv ℝ m f) y :=
            ((hf'.contDiffAt (hO.mem_nhds hy)).iteratedFDeriv_right (m := (2 : ℕ)) (i := m)
              (by exact_mod_cast (by omega : 2 + m ≤ m + 2))).differentiableAt (by norm_num)
          rw [iteratedFDeriv_succ_apply_left, ← fderiv_continuousMultilinear_apply_const_apply h0,
            hu']; rfl
        rw [heq.fderiv_eq, fderiv_clm_apply
          ((hG.fderiv_right (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).differentiableAt one_ne_zero)
          (differentiableAt_const _)]
        simp [ContinuousLinearMap.flip_apply]
      rw [hexp (v ∘ Equiv.swap 0 1) hw, hexp v rfl]
      simpa using (hG.isSymmSndFDerivAt (by simp)).eq (v 1) (v 0)
    by_cases h0 : σ 0 = 0
    · exact hfix σ h0 u
    · cases n with
      | zero => exact absurd (Fin.eq_zero (σ 0)) h0
      | succ m =>
        let τ₁ := Equiv.swap (1 : Fin (m + 2)) (σ 0)
        let τ₂ := Equiv.swap (0 : Fin (m + 2)) 1 * (τ₁ * σ)
        have hτ₁0 : τ₁ 0 = 0 := Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one (Ne.symm h0)
        have hτ₂0 : τ₂ 0 = 0 := by simp [τ₂, τ₁]
        rw [show u ∘ σ = ((u ∘ τ₁) ∘ Equiv.swap 0 1) ∘ τ₂ from funext fun a ↦ by simp [τ₂, τ₁],
          hfix τ₂ hτ₂0, hswap m _ hf, hfix τ₁ hτ₁0 u]

private theorem exists_equiv_of_perm {V : Type*} {l₁ l₂ : List V} (h : List.Perm l₁ l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i, l₂[e i] = l₁[i] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ Fin.elim0 i⟩
  | cons _ _ ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨{ toFun := Fin.cases 0 (fun j ↦ (e j).succ)
             invFun := Fin.cases 0 (fun j ↦ (e.symm j).succ)
             left_inv := Fin.cases rfl (fun j ↦ by simp)
             right_inv := Fin.cases rfl (fun j ↦ by simp) },
      Fin.cases rfl (fun j ↦ he j)⟩
  | swap _ _ l =>
    refine ⟨Equiv.swap 0 1, fun i ↦ ?_⟩
    rcases i with ⟨_ | _ | k, hk⟩
    · simp
    · simp
    · have hne0 : (⟨k + 1 + 1, hk⟩ : Fin (l.length + 2)) ≠ 0 := Fin.ne_of_val_ne (by simp)
      have hne1 : (⟨k + 1 + 1, hk⟩ : Fin (l.length + 2)) ≠ 1 := Fin.ne_of_val_ne (by simp)
      have hsw : (Equiv.swap (0 : Fin (l.length + 2)) 1) ⟨k + 1 + 1, hk⟩ = ⟨k + 1 + 1, hk⟩ :=
        Equiv.swap_apply_of_ne_of_ne hne0 hne1
      simp [hsw]
  | trans _ _ ih1 ih2 =>
    obtain ⟨e1, h1⟩ := ih1; obtain ⟨e2, h2⟩ := ih2
    exact ⟨e1.trans e2, fun i ↦ (h2 (e1 i)).trans (h1 i)⟩

private theorem iteratedFDeriv_cast_eq {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : D → E} {x : D} {n₁ n₂ : ℕ} (h : n₁ = n₂)
    {v₁ : Fin n₁ → D} {v₂ : Fin n₂ → D} (hv : ∀ m : Fin n₁, v₂ (Fin.cast h m) = v₁ m) :
    iteratedFDeriv ℝ n₁ f x v₁ = iteratedFDeriv ℝ n₂ f x v₂ := by
  cases h; exact congrArg _ (funext fun m ↦ (hv m).symm)

private theorem count_multiIdxList {p : ℕ} (α : Fin p → ℕ) (v : Fin p → ℝ) :
    (multiIdxList α).count v = ∑ j : Fin p, if Pi.single j (1 : ℝ) == v then α j else 0 := by
  classical
  rw [multiIdxList, List.count_flatMap, ← Fin.sum_univ_def]
  simp only [Function.comp_def, List.count_replicate]

private theorem multiIdxList_add_single_perm {p : ℕ} (α : Fin p → ℕ) (i : Fin p) :
    List.Perm (multiIdxList (α + (Pi.single i (1 : ℕ) : Fin p → ℕ)))
      ((Pi.single i (1 : ℝ)) :: multiIdxList α) := by
  classical
  rw [List.perm_iff_count]; intro v; rw [List.count_cons, count_multiIdxList, count_multiIdxList]
  have h1 : (if Pi.single i (1 : ℝ) == v then 1 else 0) =
      ∑ j : Fin p, if j = i then (if Pi.single j (1 : ℝ) == v then 1 else 0) else 0 := by simp
  rw [h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj; simp only [Pi.add_apply, Pi.single_eq_same, ↓reduceIte]; split_ifs <;> rfl
  · simp [hj]

private theorem differentiableAt_multiIdxDeriv {p : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {O : Set (Fin p → ℝ)} (hO : IsOpen O) {α : Fin p → ℕ}
    {f : (Fin p → ℝ) → E} (hf : ContDiffOn ℝ (multiIdxOrder α + 1 : ℕ) f O)
    {μ : Fin p → ℝ} (hμ : μ ∈ O) : DifferentiableAt ℝ (multiIdxDeriv O α f) μ := by
  have heq : multiIdxDeriv O α f =ᶠ[𝓝 μ]
      fun ν ↦ iteratedFDeriv ℝ (multiIdxOrder α) f ν (multiIdxBasis α) :=
    Filter.eventually_of_mem (hO.mem_nhds hμ) fun ν hν ↦ by
      rw [multiIdxDeriv_apply, iteratedFDerivWithin_of_isOpen _ hO hν]
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ (multiIdxOrder α) f) μ :=
    ((hf.contDiffAt (hO.mem_nhds hμ)).iteratedFDeriv_right (m := (1 : ℕ)) (i := multiIdxOrder α)
      (by exact_mod_cast (by omega : 1 + multiIdxOrder α ≤ multiIdxOrder α + 1))
      ).differentiableAt one_ne_zero
  exact (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (multiIdxOrder α) ↦ Fin p → ℝ) E
    (multiIdxBasis α)).differentiableAt.comp μ hdiff)).congr_of_eventuallyEq heq

private theorem iteratedFDeriv_of_perm_multiIdxList {p k : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {O : Set (Fin p → ℝ)} (hO : IsOpen O)
    {α : Fin p → ℕ} (hord : multiIdxOrder α = k) {f : (Fin p → ℝ) → E}
    (hf : ContDiffOn ℝ k f O) {μ : Fin p → ℝ} (hμ : μ ∈ O) (v : Fin k → Fin p → ℝ)
    (hp : List.Perm (List.ofFn v) (multiIdxList α)) :
    iteratedFDeriv ℝ k f μ v = multiIdxDeriv O α f μ := by
  obtain ⟨e, he⟩ := exists_equiv_of_perm hp
  have hlen1 : (List.ofFn v).length = k := List.length_ofFn
  have hlen2 : (multiIdxList α).length = k := (multiIdxList_length α).trans hord
  let σ : Equiv.Perm (Fin k) :=
    (Equiv.cast (congrArg Fin hlen1)).symm.trans (e.trans (Equiv.cast (congrArg Fin hlen2)))
  let u : Fin k → Fin p → ℝ := fun j ↦ multiIdxBasis α (Fin.cast hord.symm j)
  have hu : u ∘ σ = v := funext fun m ↦ by
    change multiIdxBasis α (Fin.cast hord.symm (σ m)) = v m
    rw [multiIdxBasis_eq_getElem]
    have hcast : ∀ {n m' : ℕ} (h : n = m') (x : Fin n),
        ((Equiv.cast (congrArg Fin h) x : Fin m') : ℕ) = x.1 := by rintro n m' rfl x; rfl
    have hcastSymm : ∀ {n m' : ℕ} (h : n = m') (x : Fin m'),
        (((Equiv.cast (congrArg Fin h)).symm x : Fin n) : ℕ) = x.1 := by rintro n m' rfl x; rfl
    have hidx : ((Fin.cast hord.symm (σ m) : Fin (multiIdxOrder α)) : ℕ) =
        (e (Fin.cast hlen1.symm m) : ℕ) := by
      simp only [Fin.val_cast, σ, Equiv.trans_apply]
      exact (hcast hlen2 _).trans (congrArg Fin.val (congrArg e
        (Fin.ext ((hcastSymm hlen1 m).trans (Fin.val_cast hlen1.symm m).symm))))
    simp only [hidx]
    exact (he (Fin.cast hlen1.symm m)).trans (by simp [List.getElem_ofFn])
  rw [← hu, iteratedFDeriv_comp_perm hO hf hμ σ u,
    iteratedFDeriv_cast_eq hord.symm (fun _ ↦ rfl), multiIdxDeriv_apply,
    iteratedFDerivWithin_of_isOpen _ hO hμ]

/-- Evaluating `iteratedFDeriv` at a coordinate tuple `fun m ↦ Pi.single (φ m) 1` gives
`multiIdxDeriv` for the fiberwise-count multi-index `α i = #{m | φ m = i}`. -/
theorem iteratedFDeriv_comp_single {p k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set (Fin p → ℝ)} (hO : IsOpen O) {f : (Fin p → ℝ) → E} (hf : ContDiffOn ℝ k f O)
    {μ : Fin p → ℝ} (hμ : μ ∈ O) (φ : Fin k → Fin p) :
    let α : Fin p → ℕ := fun i ↦ (Finset.univ.filter fun m : Fin k ↦ φ m = i).card
    multiIdxOrder α = k ∧
      iteratedFDeriv ℝ k f μ (fun m ↦ Pi.single (φ m) (1 : ℝ)) = multiIdxDeriv O α f μ := by
  classical
  intro α
  have hord : multiIdxOrder α = k := (Finset.card_eq_sum_card_fiberwise (f := φ)
    (s := Finset.univ) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _).symm.trans
    (Finset.card_fin k)
  have hperm :
      List.Perm (List.ofFn fun m : Fin k ↦ Pi.single (φ m) (1 : ℝ)) (multiIdxList α) := by
    rw [List.perm_iff_count]; intro u; rw [List.count_ofFn, count_multiIdxList]
    by_cases hu : ∃ j : Fin p, Pi.single j (1 : ℝ) = u
    · obtain ⟨j, rfl⟩ := hu
      have hinj : ∀ i : Fin p, (Pi.single i (1 : ℝ) : Fin p → ℝ) = Pi.single j (1 : ℝ) ↔ i = j :=
        fun i ↦ ⟨fun h ↦ by by_contra hne; simpa [Ne.symm hne] using congr_fun h j,
          fun h ↦ by rw [h]⟩
      simp [hinj, α]
    · push Not at hu
      rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun m _ ↦ hu (φ m)),
        Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.2 fun h ↦ absurd (beq_iff_eq.1 h) (hu i)]
  exact ⟨hord, iteratedFDeriv_of_perm_multiIdxList hO hord hf hμ _ hperm⟩

/-- Incrementing multi-index `α` at coordinate `i` differentiates `multiIdxDeriv O α f`. -/
theorem multiIdxDeriv_add_single {p : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {O : Set (Fin p → ℝ)} (hO : IsOpen O) (α : Fin p → ℕ) (i : Fin p)
    {f : (Fin p → ℝ) → E} (hf : ContDiffOn ℝ (multiIdxOrder α + 1 : ℕ) f O)
    {μ : Fin p → ℝ} (hμ : μ ∈ O) :
    multiIdxDeriv O (α + Pi.single i 1) f μ =
      fderiv ℝ (multiIdxDeriv O α f) μ (Pi.single i 1) := by
  have hord : multiIdxOrder (α + Pi.single i 1) = multiIdxOrder α + 1 := by
    rw [multiIdxOrder_add, multiIdxOrder_single]
  have hlist : List.ofFn (Fin.cons (α := fun _ ↦ Fin p → ℝ) (Pi.single i (1 : ℝ))
      (multiIdxBasis α)) = Pi.single i (1 : ℝ) :: multiIdxList α := by
    rw [List.ofFn_succ, Fin.cons_zero]; congr 1
    exact List.ext_getElem (by rw [List.length_ofFn, multiIdxList_length]) fun j _ _ ↦ by
      rw [List.getElem_ofFn, Fin.cons_succ, multiIdxBasis_eq_getElem]
  rw [← iteratedFDeriv_of_perm_multiIdxList hO hord hf hμ _
    (hlist ▸ (multiIdxList_add_single_perm α i).symm)]
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ (multiIdxOrder α) f) μ :=
    ((hf.contDiffAt (hO.mem_nhds hμ)).iteratedFDeriv_right (m := (1 : ℕ)) (i := multiIdxOrder α)
      (by exact_mod_cast (by omega : 1 + multiIdxOrder α ≤ multiIdxOrder α + 1))
      ).differentiableAt one_ne_zero
  have hev : (fun ν ↦ iteratedFDeriv ℝ (multiIdxOrder α) f ν (multiIdxBasis α)) =ᶠ[𝓝 μ]
      multiIdxDeriv O α f :=
    Filter.eventually_of_mem (hO.mem_nhds hμ) fun ν hν ↦ by
      rw [multiIdxDeriv_apply, iteratedFDerivWithin_of_isOpen _ hO hν]
  rw [iteratedFDeriv_succ_apply_left, Fin.tail_cons, Fin.cons_zero,
    ← fderiv_continuousMultilinear_apply_const_apply hdiff, hev.fderiv_eq]

end UnitAddTorus

section LeibnizExt

open UnitAddTorus

private theorem multiIdxChoose_add_single {p : ℕ} (α' γ : Fin p → ℕ) (i : Fin p)
    (hγ : γ ∈ multiIdxLe (α' + (Pi.single i (1 : ℕ) : Fin p → ℕ))) :
    (if 1 ≤ γ i then multiIdxChoose α' (γ - (Pi.single i (1 : ℕ) : Fin p → ℕ)) else 0) +
      (if γ i ≤ α' i then multiIdxChoose α' γ else 0) =
      multiIdxChoose (α' + (Pi.single i (1 : ℕ) : Fin p → ℕ)) γ := by
  let s : Fin p → ℕ := Pi.single i 1
  have hs_same : s i = 1 := Pi.single_eq_same i 1
  have hs_ne : ∀ j ≠ i, s j = 0 := fun j hj ↦ Pi.single_eq_of_ne hj 1
  have hrest : (∏ j ∈ Finset.univ.erase i, Nat.choose (α' j) (γ j)) =
      ∏ j ∈ Finset.univ.erase i, Nat.choose ((α' + s) j) (γ j) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [Pi.add_apply, hs_ne j (Finset.mem_erase.1 hj).1, add_zero]
  have hrest' : (∏ j ∈ Finset.univ.erase i, Nat.choose (α' j) ((γ - s) j)) =
      ∏ j ∈ Finset.univ.erase i, Nat.choose ((α' + s) j) (γ j) :=
    Finset.prod_congr rfl fun j hj ↦ by
      rw [Pi.add_apply, Pi.sub_apply, hs_ne j (Finset.mem_erase.1 hj).1, add_zero, Nat.sub_zero]
  have hsc : (if 1 ≤ γ i then Nat.choose (α' i) (γ i - 1) else 0) +
      (if γ i ≤ α' i then Nat.choose (α' i) (γ i) else 0) = Nat.choose (α' i + 1) (γ i) := by
    have hle := mem_multiIdxLe.1 hγ i
    rw [Pi.add_apply, Pi.single_eq_same] at hle
    rcases eq_or_lt_of_le (Nat.zero_le (γ i)) with h0 | hp
    · rw [← h0]; simp
    · rcases eq_or_lt_of_le hle with htop | hlt
      · rw [htop]; simp
      · have hk : γ i = (γ i - 1) + 1 := (Nat.sub_add_cancel hp).symm
        have hc1 : 1 ≤ γ i := Nat.succ_le_of_lt hp
        have hc2 : γ i ≤ α' i := Nat.lt_succ_iff.1 hlt
        rw [ite_eq_left_iff.2 (fun h ↦ absurd hc1 h), ite_eq_left_iff.2 (fun h ↦ absurd hc2 h)]
        conv_rhs => rw [hk, Nat.choose_succ_succ, Nat.succ_eq_add_one, ← hk]
  change (if 1 ≤ γ i then multiIdxChoose α' (γ - s) else 0) +
      (if γ i ≤ α' i then multiIdxChoose α' γ else 0) = multiIdxChoose (α' + s) γ
  rw [multiIdxChoose_apply, multiIdxChoose_apply, multiIdxChoose_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hrest', hrest]
  simp only [Pi.sub_apply, Pi.add_apply, hs_same]
  have hmul := congrArg (· * ∏ j ∈ Finset.univ.erase i, Nat.choose ((α' + s) j) (γ j)) hsc
  by_cases h1 : 1 ≤ γ i <;> by_cases h2 : γ i ≤ α' i <;>
    simp only [h1, h2, ↓reduceIte, zero_add, add_zero, zero_mul] at hmul ⊢
  · exact (add_mul _ _ _).symm.trans hmul
  · exact hmul
  · exact hmul
  · exact hmul

/-- **Multi-index Leibniz rule** for continuous `ℝ`-bilinear maps `B : E₁ →L[ℝ] E₂ →L[ℝ] F`. -/
theorem ContinuousLinearMap.multiIdxDeriv_bilinear {p : ℕ} {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {O : Set (Fin p → ℝ)}
    (hO : IsOpen O) {α : Fin p → ℕ} {f : (Fin p → ℝ) → E₁} {g : (Fin p → ℝ) → E₂}
    (hf : ContDiffOn ℝ (multiIdxOrder α) f O) (hg : ContDiffOn ℝ (multiIdxOrder α) g O)
    {μ : Fin p → ℝ} (hμ : μ ∈ O) :
    multiIdxDeriv O α (fun ν ↦ B (f ν) (g ν)) μ = ∑ β ∈ multiIdxLe α,
      (multiIdxChoose α β : ℝ) • B (multiIdxDeriv O β f μ) (multiIdxDeriv O (α - β) g μ) := by
  classical
  suffices h : ∀ n : ℕ, ∀ α : Fin p → ℕ, multiIdxOrder α = n →
      ContDiffOn ℝ n f O → ContDiffOn ℝ n g O → ∀ μ ∈ O,
        multiIdxDeriv O α (fun ν ↦ B (f ν) (g ν)) μ = ∑ β ∈ multiIdxLe α,
          (multiIdxChoose α β : ℝ) • B (multiIdxDeriv O β f μ) (multiIdxDeriv O (α - β) g μ) from
    h (multiIdxOrder α) α rfl hf hg μ hμ
  intro n; induction n with
  | zero =>
    intro α hα _ _ μ _
    have h0 : α = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans hα.le)
    subst h0; rw [multiIdxDeriv_zero, show multiIdxLe (0 : Fin p → ℕ) = {0} from by ext; simp]
    rw [Finset.sum_singleton, show (0 : Fin p → ℕ) - 0 = 0 from funext fun _ ↦ Nat.sub_zero 0,
      multiIdxDeriv_zero, multiIdxDeriv_zero]
    simp [multiIdxChoose_apply]
  | succ n ih =>
    intro α hα hf' hg' μ hμ'
    have hpos : ∃ i : Fin p, 0 < α i := by
      by_contra hne; push Not at hne
      have : multiIdxOrder α = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hne i)
      omega
    obtain ⟨i, hi⟩ := hpos
    let s : Fin p → ℕ := Pi.single i 1
    let α' : Fin p → ℕ := α - s
    have hα_eq : α = α' + s := funext fun j ↦ by
      by_cases hj : j = i
      · subst hj; simp [α', s, Nat.sub_add_cancel hi]
      · simp [α', s, hj]
    have hα'_ord : multiIdxOrder α' = n := by
      have := congrArg multiIdxOrder hα_eq
      rw [multiIdxOrder_add, show multiIdxOrder s = 1 from multiIdxOrder_single i 1] at this
      omega
    have hB_cd : ContDiffOn ℝ (multiIdxOrder α' + 1 : ℕ) (fun ν ↦ B (f ν) (g ν)) O := by
      rw [show ((multiIdxOrder α' + 1 : ℕ) : ℕ∞ω) = (n + 1 : ℕ) by
        exact_mod_cast congrArg (· + 1) hα'_ord]
      exact B.isBoundedBilinearMap.contDiff.comp₂_contDiffOn hf' hg'
    have hev : multiIdxDeriv O α' (fun ν ↦ B (f ν) (g ν)) =ᶠ[𝓝 μ]
        fun ν ↦ ∑ β ∈ multiIdxLe α', (multiIdxChoose α' β : ℝ) •
          B (multiIdxDeriv O β f ν) (multiIdxDeriv O (α' - β) g ν) :=
      Filter.eventually_of_mem (hO.mem_nhds hμ') fun ν hν ↦
        ih α' hα'_ord (hf'.of_le (by exact_mod_cast Nat.le_succ n))
          (hg'.of_le (by exact_mod_cast Nat.le_succ n)) ν hν
    have hdiff_f (β : Fin p → ℕ) (hβ : β ∈ multiIdxLe α') :
        DifferentiableAt ℝ (multiIdxDeriv O β f) μ := by
      have hord : multiIdxOrder β + 1 ≤ n + 1 := by
        have := (Finset.sum_le_sum fun j _ ↦ (mem_multiIdxLe.1 hβ) j).trans_eq hα'_ord
        rw [← multiIdxOrder_apply] at this; omega
      exact differentiableAt_multiIdxDeriv hO (hf'.of_le (by exact_mod_cast hord)) hμ'
    have hdiff_g (β : Fin p → ℕ) (hβ : β ∈ multiIdxLe α') :
        DifferentiableAt ℝ (multiIdxDeriv O (α' - β) g) μ := by
      have hord : multiIdxOrder (α' - β) + 1 ≤ n + 1 := by
        have := (Finset.sum_le_sum fun j _ ↦ show (α' - β) j ≤ α' j from Nat.sub_le _ _).trans_eq
          hα'_ord
        rw [← multiIdxOrder_apply] at this; omega
      exact differentiableAt_multiIdxDeriv hO (hg'.of_le (by exact_mod_cast hord)) hμ'
    rw [hα_eq, show α' + s = α' + Pi.single i 1 from rfl,
      multiIdxDeriv_add_single hO α' i hB_cd hμ', hev.fderiv_eq, fderiv_fun_sum
      (A := fun β ν ↦ (multiIdxChoose α' β : ℝ) •
        B (multiIdxDeriv O β f ν) (multiIdxDeriv O (α' - β) g ν))
      fun β hβ ↦ (((B.differentiableAt.comp μ (hdiff_f β hβ)).clm_apply
        (hdiff_g β hβ)).const_smul _)]
    simp only [sum_apply]
    have hterm (β : Fin p → ℕ) (hβ : β ∈ multiIdxLe α') :
        fderiv ℝ (fun ν ↦ (multiIdxChoose α' β : ℝ) •
          B (multiIdxDeriv O β f ν) (multiIdxDeriv O (α' - β) g ν)) μ (Pi.single i 1) =
        (multiIdxChoose α' β : ℝ) •
          B (multiIdxDeriv O (β + s) f μ) (multiIdxDeriv O (α' - β) g μ) +
        (multiIdxChoose α' β : ℝ) •
          B (multiIdxDeriv O β f μ) (multiIdxDeriv O ((α' - β) + s) g μ) := by
      have hBd : DifferentiableAt ℝ
          (fun ν ↦ B (multiIdxDeriv O β f ν) (multiIdxDeriv O (α' - β) g ν)) μ :=
        (B.differentiableAt.comp μ (hdiff_f β hβ)).clm_apply (hdiff_g β hβ)
      change fderiv ℝ ((multiIdxChoose α' β : ℝ) •
        fun ν ↦ B (multiIdxDeriv O β f ν) (multiIdxDeriv O (α' - β) g ν)) μ (Pi.single i 1) = _
      rw [fderiv_const_smul hBd, smul_apply, B.fderiv_of_bilinear (hdiff_f β hβ) (hdiff_g β hβ)]
      have hβ_ord : multiIdxOrder β + 1 ≤ n + 1 := by
        have := (Finset.sum_le_sum fun j _ ↦ (mem_multiIdxLe.1 hβ) j).trans_eq hα'_ord
        rw [← multiIdxOrder_apply] at this; omega
      have hγ_ord : multiIdxOrder (α' - β) + 1 ≤ n + 1 := by
        have := (Finset.sum_le_sum fun j _ ↦ show (α' - β) j ≤ α' j from Nat.sub_le _ _).trans_eq
          hα'_ord
        rw [← multiIdxOrder_apply] at this; omega
      simp only [add_apply, precompR_apply, precompL_apply, compL_apply, comp_apply, smul_add]
      rw [show β + s = β + Pi.single i 1 from rfl, show (α' - β) + s = (α' - β) + Pi.single i 1
          from rfl, ← multiIdxDeriv_add_single hO β i (hf'.of_le (by exact_mod_cast hβ_ord)) hμ',
        ← multiIdxDeriv_add_single hO (α' - β) i (hg'.of_le (by exact_mod_cast hγ_ord)) hμ',
        add_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have himg1 : ∑ β ∈ multiIdxLe α', (multiIdxChoose α' β : ℝ) •
        B (multiIdxDeriv O (β + s) f μ) (multiIdxDeriv O (α' - β) g μ) =
        ∑ γ ∈ Finset.image (· + s) (multiIdxLe α'),
          (if 1 ≤ γ i then (multiIdxChoose α' (γ - s) : ℝ) else 0) •
            B (multiIdxDeriv O γ f μ) (multiIdxDeriv O (α' + s - γ) g μ) := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ add_right_cancel h]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      have hge : 1 ≤ (β + s) i := by simp [s]
      rw [ite_eq_left_iff.2 (fun h ↦ absurd hge h),
        show β + s - s = β from funext fun j ↦ Nat.add_sub_cancel _ _,
        show α' + s - (β + s) = α' - β from funext fun j ↦ Nat.add_sub_add_right _ _ _]
    have h1 : ∑ β ∈ multiIdxLe α', (multiIdxChoose α' β : ℝ) •
        B (multiIdxDeriv O (β + s) f μ) (multiIdxDeriv O (α' - β) g μ) =
        ∑ γ ∈ multiIdxLe (α' + s),
          (if 1 ≤ γ i then (multiIdxChoose α' (γ - s) : ℝ) else 0) •
            B (multiIdxDeriv O γ f μ) (multiIdxDeriv O (α' + s - γ) g μ) := by
      rw [himg1]
      refine Finset.sum_subset (fun γ hγ ↦ ?_) fun γ hγ hnot ↦ ?_
      · obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 hγ
        exact mem_multiIdxLe.2 (add_le_add (mem_multiIdxLe.1 hβ) le_rfl)
      · have hzi : ¬ 1 ≤ γ i := fun hge ↦ hnot (Finset.mem_image.2 ⟨γ - s,
          mem_multiIdxLe.2 fun j ↦ by
            by_cases hj : j = i
            · subst hj; have := mem_multiIdxLe.1 hγ j; simp [s] at this ⊢; omega
            · simpa [s, hj] using mem_multiIdxLe.1 hγ j,
          funext fun j ↦ by
            by_cases hj : j = i
            · subst hj; simp [s, Nat.sub_add_cancel hge]
            · simp [s, hj]⟩)
        simp [hzi]
    have hrew2 : ∑ β ∈ multiIdxLe α', (multiIdxChoose α' β : ℝ) •
        B (multiIdxDeriv O β f μ) (multiIdxDeriv O ((α' - β) + s) g μ) =
        ∑ β ∈ multiIdxLe α',
          (if β i ≤ α' i then (multiIdxChoose α' β : ℝ) else 0) •
            B (multiIdxDeriv O β f μ) (multiIdxDeriv O (α' + s - β) g μ) := by
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      have hle : β i ≤ α' i := mem_multiIdxLe.1 hβ i
      have hsub : (α' - β) + s = α' + s - β := funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp only [Pi.add_apply, Pi.sub_apply, s, Pi.single_eq_same]
          exact (Nat.sub_add_comm hle).symm
        · simp [s, hj]
      rw [ite_eq_left_iff.2 (fun h ↦ absurd hle h), hsub]
    have h2 : ∑ β ∈ multiIdxLe α', (multiIdxChoose α' β : ℝ) •
        B (multiIdxDeriv O β f μ) (multiIdxDeriv O ((α' - β) + s) g μ) =
        ∑ γ ∈ multiIdxLe (α' + s),
          (if γ i ≤ α' i then (multiIdxChoose α' γ : ℝ) else 0) •
            B (multiIdxDeriv O γ f μ) (multiIdxDeriv O (α' + s - γ) g μ) := by
      rw [hrew2]
      refine Finset.sum_subset (fun β hβ ↦ mem_multiIdxLe.2 ((mem_multiIdxLe.1 hβ).trans
        le_self_add)) fun γ hγ hnot ↦ ?_
      have hni : ¬ γ i ≤ α' i := fun hle ↦ hnot (mem_multiIdxLe.2 fun j ↦ by
        by_cases hj : j = i
        · subst hj; exact hle
        · simpa [s, hj] using mem_multiIdxLe.1 hγ j)
      simp [hni]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun γ hγ ↦ ?_
    rw [← add_smul]; congr 1
    exact_mod_cast multiIdxChoose_add_single α' γ i hγ

end LeibnizExt
