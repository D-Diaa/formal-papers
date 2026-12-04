module

public import PaperLib.LinearAlgebra.Endomorphism.Subquotient
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Pi

/-!
# Dettweiler--Reiter Algebraic Middle Convolution

This module develops the linear-algebraic foundations of Dettweiler--Reiter middle convolution for
finite tuples `B : Fin r → Module.End R V` of module endomorphisms over an arbitrary commutative
ring `R` (and arbitrary modules `V` without finite-dimensionality assumptions):

1. **Tuple equivalence, irreducibility, and convolution conditions `(∗)` and `(∗∗)`**:
   `Module.End.TupleEquiv`, `Module.End.IsIrreducibleTuple`, `Module.End.HasStarCond`, and
   `Module.End.HasDoubleStarCond`, together with equivalence-transfer lemmas.
2. **Convolution operators and middle convolution space**:
   `Module.End.convEnd` acting on `Fin r → V` by `u ↦ Pi.single j (μ • u j + ∑ i, B i (u i))`,
   the invariant submodules `Module.End.convKernel`, `Module.End.convSumKer`, and
   `Module.End.convSubmodule`, the quotient `Module.End.MiddleConvSpace`, and the induced tuple
   `Module.End.mcEnd`.
3. **Vanishing parameter, preservation of `(∗)`, `(∗∗)`, and irreducibility**:
   `Module.End.mcZeroEquiv` (`mcEnd B 0` is equivalent to `B` under `[NeZero r]` and `(∗∗)`),
   `Module.End.HasDoubleStarCond.mcEnd` (over `[CommRing R]`), `Module.End.HasStarCond.mcEnd` and
   `Module.End.IsIrreducibleTuple.mcEnd` (over `[Field K]`).
4. **Non-vacuity and sharpness witnesses on `Fin 2 → ℂ`**:
   `Module.End.nilpotentShiftTuple`, `Module.End.exists_irred_star_doubleStar_nontrivial_mc`,
   and `Module.End.exists_not_hasDoubleStarCond_and_isEmpty_tupleEquiv_mcZero`.

## Main declarations

- `Module.End.TupleEquiv`, `Module.End.TupleEquiv.refl`, `Module.End.TupleEquiv.symm`,
  `Module.End.TupleEquiv.trans`: intertwining equivalence of endomorphism tuples.
- `Module.End.IsIrreducibleTuple`, `Module.End.HasStarCond`, `Module.End.HasDoubleStarCond`:
  irreducibility and Dettweiler--Reiter conditions `(∗)` and `(∗∗)`.
- `Module.End.convEnd`, `Module.End.convKernel`, `Module.End.convSumKer`,
  `Module.End.convSubmodule`, `Module.End.MiddleConvSpace`, `Module.End.mcEnd`:
  middle convolution endomorphisms and quotient space.
- `Module.End.mcZeroEquiv`, `Module.End.HasDoubleStarCond.mcEnd`, `Module.End.HasStarCond.mcEnd`,
  `Module.End.IsIrreducibleTuple.mcEnd`: algebraic properties of middle convolution.
- `Module.End.nilpotentShiftTuple`, `Module.End.exists_irred_star_doubleStar_nontrivial_mc`,
  `Module.End.exists_not_hasDoubleStarCond_and_isEmpty_tupleEquiv_mcZero`: concrete witnesses.
-/

@[expose] public section

namespace Module.End

/-! ### 1. Tuple equivalence, irreducibility, and conditions (∗) and (∗∗) -/

section TupleDefs

variable {R V W Z : Type*} [CommRing R]
  [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]
  [AddCommGroup Z] [Module R Z]

/-- An equivalence between two `r`-tuples of `R`-linear endomorphisms `B : Fin r → Module.End R V`
and `C : Fin r → Module.End R W` consists of an `R`-linear equivalence `V ≃ₗ[R] W` intertwining
each `B j` with `C j`. -/
@[ext]
structure TupleEquiv {r : ℕ} (B : Fin r → Module.End R V) (C : Fin r → Module.End R W) where
  /-- The underlying `R`-linear equivalence `V ≃ₗ[R] W`. -/
  toLinearEquiv : V ≃ₗ[R] W
  /-- Intertwining relation `toLinearEquiv ∘ B j = C j ∘ toLinearEquiv` for all `j : Fin r`. -/
  map_endo : ∀ j : Fin r,
    toLinearEquiv.toLinearMap ∘ₗ B j = C j ∘ₗ toLinearEquiv.toLinearMap

namespace TupleEquiv

/-- Reflexivity of `TupleEquiv`. -/
def refl {r : ℕ} (B : Fin r → Module.End R V) : TupleEquiv B B where
  toLinearEquiv := LinearEquiv.refl R V
  map_endo _ := by ext; rfl

/-- Underlying linear equivalence of `TupleEquiv.refl`. -/
@[simp, grind =]
theorem refl_toLinearEquiv {r : ℕ} (B : Fin r → Module.End R V) :
    (refl B).toLinearEquiv = LinearEquiv.refl R V := rfl

/-- Symmetry of `TupleEquiv`. -/
def symm {r : ℕ} {B : Fin r → Module.End R V} {C : Fin r → Module.End R W}
    (e : TupleEquiv B C) : TupleEquiv C B where
  toLinearEquiv := e.toLinearEquiv.symm
  map_endo j := by
    ext y
    apply e.toLinearEquiv.injective
    simpa using (LinearMap.congr_fun (e.map_endo j) (e.toLinearEquiv.symm y)).symm

/-- Underlying linear equivalence of `TupleEquiv.symm`. -/
@[simp, grind =]
theorem symm_toLinearEquiv {r : ℕ} {B : Fin r → Module.End R V} {C : Fin r → Module.End R W}
    (e : TupleEquiv B C) : e.symm.toLinearEquiv = e.toLinearEquiv.symm := rfl

/-- Transitivity of `TupleEquiv`. -/
def trans {r : ℕ} {B : Fin r → Module.End R V} {C : Fin r → Module.End R W}
    {D : Fin r → Module.End R Z} (e₁ : TupleEquiv B C) (e₂ : TupleEquiv C D) :
    TupleEquiv B D where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_endo j := by
    ext x
    have h1 := LinearMap.congr_fun (e₁.map_endo j) x
    have h2 := LinearMap.congr_fun (e₂.map_endo j) (e₁.toLinearEquiv x)
    simpa [LinearEquiv.trans_apply] using (congr_arg e₂.toLinearEquiv h1).trans h2

/-- Underlying linear equivalence of `TupleEquiv.trans`. -/
@[simp, grind =]
theorem trans_toLinearEquiv {r : ℕ} {B : Fin r → Module.End R V} {C : Fin r → Module.End R W}
    {D : Fin r → Module.End R Z} (e₁ : TupleEquiv B C) (e₂ : TupleEquiv C D) :
    (e₁.trans e₂).toLinearEquiv = e₁.toLinearEquiv.trans e₂.toLinearEquiv := rfl

/-- Pointwise intertwining formula for `TupleEquiv`. -/
@[simp]
theorem map_endo_apply {r : ℕ} {B : Fin r → Module.End R V} {C : Fin r → Module.End R W}
    (e : TupleEquiv B C) (j : Fin r) (x : V) :
    e.toLinearEquiv (B j x) = C j (e.toLinearEquiv x) :=
  LinearMap.congr_fun (e.map_endo j) x

/-- Pointwise intertwining formula for the inverse linear equivalence of `TupleEquiv`. -/
@[simp]
theorem symm_map_endo_apply {r : ℕ} {B : Fin r → Module.End R V} {C : Fin r → Module.End R W}
    (e : TupleEquiv B C) (j : Fin r) (y : W) :
    e.toLinearEquiv.symm (C j y) = B j (e.toLinearEquiv.symm y) :=
  e.symm.map_endo_apply j y

end TupleEquiv

/-- An `r`-tuple `B : Fin r → Module.End R V` is *irreducible* when the only `R`-submodules of `V`
preserved by every `B j` are `⊥` and `⊤`. -/
def IsIrreducibleTuple {r : ℕ} (B : Fin r → Module.End R V) : Prop :=
  ∀ U : Submodule R V, (∀ j, ∀ x ∈ U, B j x ∈ U) → U = ⊥ ∨ U = ⊤

/-- Definitional characterization of `IsIrreducibleTuple`. -/
theorem isIrreducibleTuple_def {r : ℕ} (B : Fin r → Module.End R V) :
    IsIrreducibleTuple B ↔ ∀ U : Submodule R V, (∀ j, ∀ x ∈ U, B j x ∈ U) → U = ⊥ ∨ U = ⊤ :=
  Iff.rfl

/-- Property `(∗)` for `B : Fin r → Module.End R V`: for all `i : Fin r` and `τ : R`, the joint
kernel of `B j` (`j ≠ i`) and `B i + τ • 1` is trivial. -/
def HasStarCond {r : ℕ} (B : Fin r → Module.End R V) : Prop :=
  ∀ (i : Fin r) (τ : R),
    (⨅ (j : Fin r) (_ : j ≠ i), LinearMap.ker (B j)) ⊓ LinearMap.ker (B i + τ • 1) = ⊥

/-- Definitional characterization of `HasStarCond`. -/
theorem hasStarCond_def {r : ℕ} (B : Fin r → Module.End R V) :
    HasStarCond B ↔ ∀ (i : Fin r) (τ : R),
      (⨅ (j : Fin r) (_ : j ≠ i), LinearMap.ker (B j)) ⊓ LinearMap.ker (B i + τ • 1) = ⊥ :=
  Iff.rfl

/-- Elementwise characterization of `HasStarCond`. -/
theorem hasStarCond_iff {r : ℕ} {B : Fin r → Module.End R V} :
    HasStarCond B ↔
      ∀ (i : Fin r) (τ : R) (x : V),
        (∀ j, j ≠ i → B j x = 0) → B i x + τ • x = 0 → x = 0 := by
  simp only [HasStarCond, Submodule.eq_bot_iff, Submodule.mem_inf, Submodule.mem_iInf,
    LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
  exact ⟨fun h i τ x hj hi ↦ h i τ x ⟨hj, hi⟩, fun h i τ x ⟨hj, hi⟩ ↦ h i τ x hj hi⟩

/-- Under `[NeZero r]`, `HasStarCond B` implies that the joint kernel of all `B j` is trivial. -/
theorem HasStarCond.iInf_ker_eq_bot {r : ℕ} [NeZero r] {B : Fin r → Module.End R V}
    (hB : HasStarCond B) : (⨅ j : Fin r, LinearMap.ker (B j)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [Submodule.mem_iInf] at hx
  refine hasStarCond_iff.mp hB 0 0 x (fun j _ ↦ LinearMap.mem_ker.mp (hx j)) ?_
  simpa using LinearMap.mem_ker.mp (hx 0)

/-- Property `(∗∗)` for `B : Fin r → Module.End R V`: for all `i : Fin r` and `τ : R`, the join
of `range (B j)` (`j ≠ i`) and `range (B i + τ • 1)` is `⊤`. -/
def HasDoubleStarCond {r : ℕ} (B : Fin r → Module.End R V) : Prop :=
  ∀ (i : Fin r) (τ : R),
    (⨆ (j : Fin r) (_ : j ≠ i), LinearMap.range (B j)) ⊔ LinearMap.range (B i + τ • 1) = ⊤

/-- Definitional characterization of `HasDoubleStarCond`. -/
theorem hasDoubleStarCond_def {r : ℕ} (B : Fin r → Module.End R V) :
    HasDoubleStarCond B ↔ ∀ (i : Fin r) (τ : R),
      (⨆ (j : Fin r) (_ : j ≠ i), LinearMap.range (B j)) ⊔ LinearMap.range (B i + τ • 1) = ⊤ :=
  Iff.rfl

/-- Under `[NeZero r]`, `HasDoubleStarCond B` implies that the ranges of all `B j` span `V`. -/
theorem HasDoubleStarCond.iSup_range_eq_top {r : ℕ} [NeZero r] {B : Fin r → Module.End R V}
    (hB : HasDoubleStarCond B) : (⨆ j : Fin r, LinearMap.range (B j)) = ⊤ := by
  have h0 := hB 0 0
  simp only [zero_smul, add_zero] at h0
  rw [eq_top_iff, ← h0]
  exact sup_le (iSup₂_le fun j _ ↦ le_iSup (fun k ↦ LinearMap.range (B k)) j)
    (le_iSup (fun j ↦ LinearMap.range (B j)) 0)

private theorem isIrreducibleTuple_of_tupleEquiv {r : ℕ} {B : Fin r → Module.End R V}
    {C : Fin r → Module.End R W} (e : TupleEquiv B C) (hB : IsIrreducibleTuple B) :
    IsIrreducibleTuple C := by
  intro U hU
  have hinv : ∀ j, ∀ x ∈ U.comap e.toLinearEquiv.toLinearMap,
      B j x ∈ U.comap e.toLinearEquiv.toLinearMap := by
    intro j x hx
    change e.toLinearEquiv (B j x) ∈ U
    rw [e.map_endo_apply]
    exact hU j (e.toLinearEquiv x) hx
  rcases hB (U.comap e.toLinearEquiv.toLinearMap) hinv with hbot | htop
  · left
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hmem : e.toLinearEquiv.symm y ∈ U.comap e.toLinearEquiv.toLinearMap := by simpa using hy
    rw [hbot, Submodule.mem_bot] at hmem
    simpa using congr_arg e.toLinearEquiv hmem
  · right
    rw [eq_top_iff]
    intro y _
    have hmem : e.toLinearEquiv.symm y ∈ U.comap e.toLinearEquiv.toLinearMap := by
      rw [htop]; exact Submodule.mem_top
    simpa using hmem

/-- `IsIrreducibleTuple` is invariant under `TupleEquiv`. -/
theorem TupleEquiv.isIrreducibleTuple_iff {r : ℕ} {B : Fin r → Module.End R V}
    {C : Fin r → Module.End R W} (e : TupleEquiv B C) :
    IsIrreducibleTuple B ↔ IsIrreducibleTuple C :=
  ⟨isIrreducibleTuple_of_tupleEquiv e, isIrreducibleTuple_of_tupleEquiv e.symm⟩

private theorem hasStarCond_of_tupleEquiv {r : ℕ} {B : Fin r → Module.End R V}
    {C : Fin r → Module.End R W} (e : TupleEquiv B C) (hB : HasStarCond B) : HasStarCond C := by
  rw [Module.End.hasStarCond_iff] at hB ⊢
  intro i τ y hj hi
  have hxj : ∀ j, j ≠ i → B j (e.toLinearEquiv.symm y) = 0 := fun j hji ↦ by
    rw [← e.symm_map_endo_apply, hj j hji, map_zero]
  have hxi : B i (e.toLinearEquiv.symm y) + τ • e.toLinearEquiv.symm y = 0 := by
    rw [← e.symm_map_endo_apply, ← map_smul, ← map_add, hi, map_zero]
  simpa using congr_arg e.toLinearEquiv (hB i τ (e.toLinearEquiv.symm y) hxj hxi)

/-- `HasStarCond` is invariant under `TupleEquiv`. -/
theorem TupleEquiv.hasStarCond_iff {r : ℕ} {B : Fin r → Module.End R V}
    {C : Fin r → Module.End R W} (e : TupleEquiv B C) :
    HasStarCond B ↔ HasStarCond C :=
  ⟨hasStarCond_of_tupleEquiv e, hasStarCond_of_tupleEquiv e.symm⟩

private theorem hasDoubleStarCond_of_tupleEquiv {r : ℕ} {B : Fin r → Module.End R V}
    {C : Fin r → Module.End R W} (f : TupleEquiv B C) (hB : HasDoubleStarCond B) :
    HasDoubleStarCond C := by
  intro i τ
  rw [eq_top_iff]
  intro y _
  let S : Submodule R W :=
    (⨆ (j : Fin r) (_ : j ≠ i), LinearMap.range (C j)) ⊔ LinearMap.range (C i + τ • 1)
  have hle : ((⨆ (j : Fin r) (_ : j ≠ i), LinearMap.range (B j)) ⊔
      LinearMap.range (B i + τ • 1)) ≤ S.comap f.toLinearEquiv.toLinearMap := by
    refine sup_le (iSup₂_le fun j hji ↦ ?_) ?_
    · rintro _ ⟨x, rfl⟩
      change f.toLinearEquiv (B j x) ∈ S
      rw [f.map_endo_apply]
      exact Submodule.mem_sup_left
        (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hji ⟨f.toLinearEquiv x, rfl⟩))
    · rintro _ ⟨x, rfl⟩
      change f.toLinearEquiv ((B i + τ • 1) x) ∈ S
      have heq : f.toLinearEquiv ((B i + τ • 1) x) = (C i + τ • 1) (f.toLinearEquiv x) := by
        simp [f.map_endo_apply]
      rw [heq]
      exact Submodule.mem_sup_right ⟨f.toLinearEquiv x, rfl⟩
  have hx : f.toLinearEquiv.symm y ∈
      (⨆ (j : Fin r) (_ : j ≠ i), LinearMap.range (B j)) ⊔ LinearMap.range (B i + τ • 1) := by
    rw [hB i τ]; exact Submodule.mem_top
  simpa using hle hx

/-- `HasDoubleStarCond` is invariant under `TupleEquiv`. -/
theorem TupleEquiv.hasDoubleStarCond_iff {r : ℕ} {B : Fin r → Module.End R V}
    {C : Fin r → Module.End R W} (e : TupleEquiv B C) :
    HasDoubleStarCond B ↔ HasDoubleStarCond C :=
  ⟨hasDoubleStarCond_of_tupleEquiv e, hasDoubleStarCond_of_tupleEquiv e.symm⟩

end TupleDefs

/-! ### 2. Convolution operators and middle convolution space -/

section Convolution

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The `j`-th convolution endomorphism on `Fin r → V` with parameter `μ : R`, sending `u` to
`Pi.single j (μ • u j + ∑ i, B i (u i))`. -/
def convEnd {r : ℕ} (B : Fin r → Module.End R V) (μ : R) (j : Fin r) :
    Module.End R (Fin r → V) where
  toFun u := Pi.single j (μ • u j + ∑ i : Fin r, B i (u i))
  map_add' u v := by
    classical
    rw [← Pi.single_add]
    congr 1
    simp only [Pi.add_apply, smul_add, map_add, Finset.sum_add_distrib]
    abel
  map_smul' c u := by
    classical
    simp only [RingHom.id_apply, ← Pi.single_smul, Pi.smul_apply, map_smul, Finset.smul_sum,
      smul_add, smul_comm c μ (u j)]

/-- Definitional unfolding of `convEnd` applied to a vector `u`. -/
theorem convEnd_def {r : ℕ} (B : Fin r → Module.End R V) (μ : R) (j : Fin r) (u : Fin r → V) :
    convEnd B μ j u = Pi.single j (μ • u j + ∑ i : Fin r, B i (u i)) := rfl

/-- Evaluation of `convEnd B μ j` on `u : Fin r → V`. -/
@[simp, grind =]
theorem convEnd_apply {r : ℕ} (B : Fin r → Module.End R V) (μ : R) (j : Fin r) (u : Fin r → V) :
    convEnd B μ j u = Pi.single j (μ • u j + ∑ i : Fin r, B i (u i)) := rfl

/-- Evaluating the coordinate sum `∑ i, B i (Pi.single k v i)` yields `B k v`. -/
theorem sum_apply_single {r : ℕ} (B : Fin r → Module.End R V) (k : Fin r) (v : V) :
    ∑ i : Fin r, B i ((Pi.single k v : Fin r → V) i) = B k v := by
  classical
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    rw [Pi.single_eq_of_ne hik, map_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Evaluating `convEnd B μ j` on a single-coordinate vector `Pi.single k v`. -/
theorem convEnd_single {r : ℕ} (B : Fin r → Module.End R V) (μ : R) (j k : Fin r) (v : V) :
    convEnd B μ j (Pi.single k v) =
      Pi.single j ((if j = k then μ • v else 0) + B k v) := by
  classical
  rw [convEnd_apply, sum_apply_single]
  congr 1
  by_cases h : j = k
  · subst h; simp
  · simp [h]

/-- Evaluating `convEnd B μ j` on `Pi.single k v` when `j ≠ k`. -/
theorem convEnd_single_of_ne {r : ℕ} (B : Fin r → Module.End R V) (μ : R) {j k : Fin r}
    (hjk : j ≠ k) (v : V) :
    convEnd B μ j (Pi.single k v) = Pi.single j (B k v) := by
  rw [convEnd_single]
  simp [hjk]

/-- Evaluating `convEnd B μ j` on `Pi.single j v`. -/
theorem convEnd_single_self {r : ℕ} (B : Fin r → Module.End R V) (μ : R) (j : Fin r) (v : V) :
    convEnd B μ j (Pi.single j v) = Pi.single j (B j v + μ • v) := by
  rw [convEnd_single]
  simp [add_comm]

/-- Coordinate evaluation of the sum `∑ j, convEnd B μ j`. -/
theorem sum_convEnd_apply {r : ℕ} (B : Fin r → Module.End R V) (μ : R) (u : Fin r → V)
    (k : Fin r) :
    (∑ j : Fin r, convEnd B μ j) u k = μ • u k + ∑ i : Fin r, B i (u i) := by
  classical
  rw [LinearMap.sum_apply, Finset.sum_apply]
  simp only [convEnd_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    exact Pi.single_eq_of_ne' hjk _
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private theorem pi_eq_sum_single {r : ℕ} (w : Fin r → V) :
    w = ∑ k : Fin r, (Pi.single k (w k) : Fin r → V) := by
  classical
  ext l
  rw [Finset.sum_apply, Finset.sum_eq_single l]
  · simp
  · exact fun k _ hkl ↦ Pi.single_eq_of_ne (M := fun _ ↦ V) (Ne.symm hkl) (w k)
  · exact fun hl ↦ absurd (Finset.mem_univ l) hl

/-- The coordinatewise kernel submodule `𝒦 = ∏ i, ker (B i) ≤ (Fin r → V)`. -/
def convKernel {r : ℕ} (B : Fin r → Module.End R V) : Submodule R (Fin r → V) :=
  Submodule.pi Set.univ fun i ↦ LinearMap.ker (B i)

/-- Definitional unfolding of `convKernel`. -/
theorem convKernel_def {r : ℕ} (B : Fin r → Module.End R V) :
    convKernel B = Submodule.pi Set.univ fun i ↦ LinearMap.ker (B i) := rfl

/-- Membership characterization for `convKernel`. -/
@[simp, grind =]
theorem mem_convKernel_iff {r : ℕ} {B : Fin r → Module.End R V} {u : Fin r → V} :
    u ∈ convKernel B ↔ ∀ i : Fin r, B i (u i) = 0 := by
  simp [convKernel, Submodule.mem_pi]

/-- Every `convEnd B μ j` preserves `convKernel B`. -/
theorem convEnd_mem_convKernel {r : ℕ} (B : Fin r → Module.End R V) (μ : R) (j : Fin r)
    {u : Fin r → V} (hu : u ∈ convKernel B) : convEnd B μ j u ∈ convKernel B := by
  classical
  rw [mem_convKernel_iff] at hu ⊢
  intro i
  rw [convEnd_apply]
  by_cases hij : i = j
  · subst hij
    simp only [Pi.single_eq_same, hu, Finset.sum_const_zero, add_zero, map_smul, smul_zero]
  · rw [Pi.single_eq_of_ne hij, map_zero]

/-- The sum-operator kernel submodule `ℒ_μ = ker (∑ j, convEnd B μ j) ≤ (Fin r → V)`. -/
def convSumKer {r : ℕ} (B : Fin r → Module.End R V) (μ : R) : Submodule R (Fin r → V) :=
  LinearMap.ker (∑ j : Fin r, convEnd B μ j)

/-- Definitional unfolding of `convSumKer`. -/
theorem convSumKer_def {r : ℕ} (B : Fin r → Module.End R V) (μ : R) :
    convSumKer B μ = LinearMap.ker (∑ j : Fin r, convEnd B μ j) := rfl

/-- Membership characterization for `convSumKer`. -/
@[simp, grind =]
theorem mem_convSumKer_iff {r : ℕ} {B : Fin r → Module.End R V} {μ : R} {u : Fin r → V} :
    u ∈ convSumKer B μ ↔ ∀ k : Fin r, μ • u k + ∑ i : Fin r, B i (u i) = 0 := by
  rw [convSumKer_def, LinearMap.mem_ker, funext_iff]
  simp_rw [sum_convEnd_apply, Pi.zero_apply]

/-- Every `convEnd B μ j` annihilates `convSumKer B μ`. -/
theorem convEnd_eq_zero_of_mem_convSumKer {r : ℕ} (B : Fin r → Module.End R V) (μ : R) (j : Fin r)
    {u : Fin r → V} (hu : u ∈ convSumKer B μ) : convEnd B μ j u = 0 := by
  rw [mem_convSumKer_iff] at hu
  rw [convEnd_apply, hu j, Pi.single_zero]

/-- Every `convEnd B μ j` preserves `convSumKer B μ`. -/
theorem convEnd_mem_convSumKer {r : ℕ} (B : Fin r → Module.End R V) (μ : R) (j : Fin r)
    {u : Fin r → V} (hu : u ∈ convSumKer B μ) : convEnd B μ j u ∈ convSumKer B μ := by
  rw [convEnd_eq_zero_of_mem_convSumKer B μ j hu]
  exact Submodule.zero_mem _

/-- The middle convolution quotient kernel `convKernel B ⊔ convSumKer B μ ≤ (Fin r → V)`. -/
def convSubmodule {r : ℕ} (B : Fin r → Module.End R V) (μ : R) : Submodule R (Fin r → V) :=
  convKernel B ⊔ convSumKer B μ

/-- Definitional unfolding of `convSubmodule`. -/
theorem convSubmodule_def {r : ℕ} (B : Fin r → Module.End R V) (μ : R) :
    convSubmodule B μ = convKernel B ⊔ convSumKer B μ := rfl

/-- `convKernel B` is contained in `convSubmodule B μ`. -/
theorem convKernel_le_convSubmodule {r : ℕ} (B : Fin r → Module.End R V) (μ : R) :
    convKernel B ≤ convSubmodule B μ := le_sup_left

/-- `convSumKer B μ` is contained in `convSubmodule B μ`. -/
theorem convSumKer_le_convSubmodule {r : ℕ} (B : Fin r → Module.End R V) (μ : R) :
    convSumKer B μ ≤ convSubmodule B μ := le_sup_right

/-- Every `convEnd B μ j` preserves `convSubmodule B μ` (and maps it into `convKernel B`). -/
theorem convEnd_mem_convSubmodule {r : ℕ} (B : Fin r → Module.End R V) (μ : R) (j : Fin r)
    {u : Fin r → V} (hu : u ∈ convSubmodule B μ) : convEnd B μ j u ∈ convSubmodule B μ := by
  rw [convSubmodule_def, Submodule.mem_sup] at hu
  rcases hu with ⟨a, ha, b, hb, rfl⟩
  rw [map_add, convEnd_eq_zero_of_mem_convSumKer B μ j hb, add_zero]
  exact convKernel_le_convSubmodule B μ (convEnd_mem_convKernel B μ j ha)

/-- The middle convolution quotient module `(Fin r → V) ⧸ convSubmodule B μ`. -/
abbrev MiddleConvSpace {r : ℕ} (B : Fin r → Module.End R V) (μ : R) : Type _ :=
  (Fin r → V) ⧸ convSubmodule B μ

/-- The `j`-th middle convolution endomorphism `mcEnd B μ j` on `MiddleConvSpace B μ`, induced by
`convEnd B μ j` on the quotient `(Fin r → V) ⧸ convSubmodule B μ`. -/
def mcEnd {r : ℕ} (B : Fin r → Module.End R V) (μ : R) (j : Fin r) :
    Module.End R (MiddleConvSpace B μ) :=
  (convEnd B μ j).quotientEnd (convSubmodule B μ) (fun _ ↦ convEnd_mem_convSubmodule B μ j)

/-- Definitional unfolding of `mcEnd`. -/
theorem mcEnd_def {r : ℕ} (B : Fin r → Module.End R V) (μ : R) (j : Fin r) :
    mcEnd B μ j =
      (convEnd B μ j).quotientEnd (convSubmodule B μ)
        (fun _ ↦ convEnd_mem_convSubmodule B μ j) :=
  rfl

/-- Evaluating `mcEnd B μ j` on a quotient coset `⟦u⟧`. -/
@[simp, grind =]
theorem mcEnd_mk {r : ℕ} (B : Fin r → Module.End R V) (μ : R) (j : Fin r) (u : Fin r → V) :
    mcEnd B μ j (Submodule.Quotient.mk u) = Submodule.Quotient.mk (convEnd B μ j u) := rfl

/-- `mcEnd B μ j` intertwines the quotient projection `(convSubmodule B μ).mkQ` with
`convEnd B μ j`. -/
theorem mcEnd_comp_mkQ {r : ℕ} (B : Fin r → Module.End R V) (μ : R) (j : Fin r) :
    (mcEnd B μ j).comp (convSubmodule B μ).mkQ =
      (convSubmodule B μ).mkQ.comp (convEnd B μ j) :=
  quotientEnd_comp_mkQ _ _ _

/-- Any `u ∈ convSubmodule B μ` satisfies `B k (μ • u k + ∑ i, B i (u i)) = 0` for all `k`. -/
theorem forall_apply_smul_add_sum_eq_zero_of_mem_convSubmodule {r : ℕ}
    {B : Fin r → Module.End R V} {μ : R} {u : Fin r → V} (hu : u ∈ convSubmodule B μ) :
    ∀ k : Fin r, B k (μ • u k + ∑ i : Fin r, B i (u i)) = 0 := by
  rw [convSubmodule_def, Submodule.mem_sup] at hu
  rcases hu with ⟨a, ha, b, hb, rfl⟩
  rw [mem_convKernel_iff] at ha
  rw [mem_convSumKer_iff] at hb
  intro k
  have hsum : ∑ i : Fin r, B i ((a + b) i) = ∑ i : Fin r, B i (b i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Pi.add_apply, map_add, ha i, zero_add]
  rw [Pi.add_apply, smul_add, hsum, add_assoc, add_comm (μ • b k), ← add_assoc,
    add_assoc (μ • a k), add_comm (∑ i, B i (b i)), hb k, add_zero, map_smul, ha k, smul_zero]

/-- When `μ` is a unit in `R`, `u ∈ convSubmodule B μ` if and only if
`B k (μ • u k + ∑ i, B i (u i)) = 0` for all `k : Fin r`. -/
theorem mem_convSubmodule_iff_of_isUnit {r : ℕ} {B : Fin r → Module.End R V} {μ : R}
    (hμ : IsUnit μ) {u : Fin r → V} :
    u ∈ convSubmodule B μ ↔ ∀ k : Fin r, B k (μ • u k + ∑ i : Fin r, B i (u i)) = 0 := by
  refine ⟨forall_apply_smul_add_sum_eq_zero_of_mem_convSubmodule, fun h ↦ ?_⟩
  rcases hμ with ⟨μu, rfl⟩
  let s : V := ∑ i : Fin r, B i (u i)
  let a : Fin r → V := fun k ↦ ((μu⁻¹ : Rˣ) : R) • ((μu : R) • u k + s)
  let b : Fin r → V := u - a
  have ha : a ∈ convKernel B := by
    rw [mem_convKernel_iff]
    intro k; simp only [a, map_smul, s, h k, smul_zero]
  have hb_coord : ∀ k : Fin r, b k = -(((μu⁻¹ : Rˣ) : R) • s) := fun k ↦ by
    simp only [b, Pi.sub_apply, a, smul_add, smul_smul, Units.inv_mul, one_smul]; abel
  have hs_eq : (μu : R) • s + ∑ m : Fin r, B m s = 0 := by
    have hsum : ∑ m : Fin r, B m ((μu : R) • u m + s) = 0 := Finset.sum_eq_zero fun m _ ↦ h m
    simpa only [map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum, s] using hsum
  have hb : b ∈ convSumKer B (μu : R) := by
    rw [mem_convSumKer_iff]
    intro k
    have hsum_b : ∑ i : Fin r, B i (b i) = -(((μu⁻¹ : Rˣ) : R) • ∑ m : Fin r, B m s) := by
      simp only [hb_coord, map_neg, map_smul, Finset.sum_neg_distrib, ← Finset.smul_sum]
    have hsmul_b : (μu : R) • b k = -s := by
      rw [hb_coord k, smul_neg, smul_smul, Units.mul_inv, one_smul]
    rw [hsmul_b, hsum_b, ← neg_add, neg_eq_zero]
    have hs' := congr_arg (((μu⁻¹ : Rˣ) : R) • ·) hs_eq
    simpa only [smul_add, smul_smul, Units.inv_mul, one_smul, smul_zero] using hs'
  have hu_eq : u = a + b := by ext k; simp [b]
  rw [hu_eq, convSubmodule_def]
  exact Submodule.add_mem_sup ha hb

/-- Under `HasDoubleStarCond B`, every single-coordinate vector `Pi.single j v` is hit by
`convEnd B μ j`. -/
theorem exists_convEnd_eq_single {r : ℕ} {B : Fin r → Module.End R V}
    (hB : HasDoubleStarCond B) (μ : R) (j : Fin r) (v : V) :
    ∃ u : Fin r → V, convEnd B μ j u = Pi.single j v := by
  let f : (Fin r → V) →ₗ[R] V :=
    { toFun u := μ • u j + ∑ m : Fin r, B m (u m)
      map_add' u₁ u₂ := by
        simp only [Pi.add_apply, smul_add, map_add, Finset.sum_add_distrib]; abel
      map_smul' c u := by
        simp only [RingHom.id_apply, Pi.smul_apply, map_smul, Finset.smul_sum, smul_add,
          smul_comm c μ (u j)] }
  have hrange : LinearMap.range f = ⊤ := by
    rw [eq_top_iff, ← hB j μ]
    refine sup_le (iSup₂_le fun m hm ↦ ?_) ?_
    · rintro _ ⟨x, rfl⟩
      refine ⟨Pi.single m x, ?_⟩
      classical
      change μ • (Pi.single m x : Fin r → V) j +
        ∑ l : Fin r, B l ((Pi.single m x : Fin r → V) l) = B m x
      rw [Pi.single_eq_of_ne hm.symm, smul_zero, zero_add, sum_apply_single]
    · rintro _ ⟨x, rfl⟩
      refine ⟨Pi.single j x, ?_⟩
      classical
      change μ • (Pi.single j x : Fin r → V) j +
        ∑ l : Fin r, B l ((Pi.single j x : Fin r → V) l) = (B j + μ • 1) x
      rw [Pi.single_eq_same, sum_apply_single, LinearMap.add_apply, LinearMap.smul_apply,
        one_apply_eq_self, add_comm]
  have hv : v ∈ LinearMap.range f := hrange.symm ▸ Submodule.mem_top
  rcases hv with ⟨u, hu⟩
  exact ⟨u, by simpa only [convEnd_apply] using congr_arg (Pi.single j) hu⟩

/-- Under `HasStarCond B`, if `Pi.single j v ∈ convSubmodule B μ`, then `B j v = 0`. -/
theorem apply_eq_zero_of_single_mem_convSubmodule {r : ℕ} {B : Fin r → Module.End R V}
    (hB : HasStarCond B) (μ : R) {j : Fin r} {v : V}
    (hv : Pi.single j v ∈ convSubmodule B μ) : B j v = 0 := by
  classical
  have hfor := forall_apply_smul_add_sum_eq_zero_of_mem_convSubmodule hv
  have hsum : ∑ i : Fin r, B i ((Pi.single j v : Fin r → V) i) = B j v := sum_apply_single B j v
  refine hasStarCond_iff.mp hB j μ (B j v) (fun k hkj ↦ ?_) ?_
  · have hk := hfor k
    rwa [hsum, Pi.single_eq_of_ne hkj, smul_zero, zero_add] at hk
  · have hj := hfor j
    rwa [hsum, Pi.single_eq_same, add_comm (μ • v), map_add, map_smul] at hj

end Convolution

/-! ### 3. Zero-parameter equivalence, preservation of `(∗)`, `(∗∗)`, and irreducibility -/

section Properties

section CommRingProps

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Vanishing-parameter equivalence of algebraic middle convolution: for `[NeZero r]` over
`[CommRing R]`, under `HasDoubleStarCond B`, the middle convolution tuple `mcEnd B 0` at `μ = 0`
is equivalent to `B` via the map induced by `u ↦ ∑ i, B i (u i)`. -/
noncomputable def mcZeroEquiv {r : ℕ} [NeZero r] (B : Fin r → Module.End R V)
    (hB : HasDoubleStarCond B) : TupleEquiv (Module.End.mcEnd B 0) B := by
  let ψ : (Fin r → V) →ₗ[R] V :=
    { toFun u := ∑ i : Fin r, B i (u i)
      map_add' u v := by simp [map_add, Finset.sum_add_distrib]
      map_smul' c u := by simp [map_smul, Finset.smul_sum] }
  have hker : convSubmodule B 0 = LinearMap.ker ψ := by
    apply le_antisymm
    · rw [convSubmodule_def]
      refine sup_le (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · rw [mem_convKernel_iff] at hu; rw [LinearMap.mem_ker]
        exact show ∑ i : Fin r, B i (u i) = 0 from Finset.sum_eq_zero fun i _ ↦ hu i
      · rw [mem_convSumKer_iff] at hu; simpa [ψ] using hu 0
    · intro u hu; rw [LinearMap.mem_ker] at hu
      exact convSumKer_le_convSubmodule B 0 (mem_convSumKer_iff.mpr fun _ ↦ by simpa [ψ] using hu)
  have hrange : LinearMap.range ψ = ⊤ := by
    rw [eq_top_iff, ← HasDoubleStarCond.iSup_range_eq_top hB]
    exact iSup_le fun j _ ⟨x, hx⟩ ↦ hx ▸ ⟨Pi.single j x, sum_apply_single B j x⟩
  let e : MiddleConvSpace B 0 ≃ₗ[R] V :=
    (Submodule.quotEquivOfEq (convSubmodule B 0) (LinearMap.ker ψ) hker).trans <|
      ψ.quotKerEquivRange.trans (LinearEquiv.ofTop (LinearMap.range ψ) hrange)
  refine ⟨e, fun j ↦ Submodule.quot_hom_ext (convSubmodule B 0) _ _ fun u ↦ ?_⟩
  change e (Module.End.mcEnd B 0 j (Submodule.Quotient.mk u)) =
    B j (e (Submodule.Quotient.mk u))
  have he : ∀ w : Fin r → V, e (Submodule.Quotient.mk w) = ∑ i : Fin r, B i (w i) := fun _ ↦ rfl
  rw [mcEnd_mk, he, he, convEnd_apply, zero_smul, zero_add, sum_apply_single]

/-- Evaluation of `mcZeroEquiv` on a quotient coset `⟦u⟧`. -/
@[simp, grind =]
theorem mcZeroEquiv_apply {r : ℕ} [NeZero r] (B : Fin r → Module.End R V)
    (hB : HasDoubleStarCond B) (u : Fin r → V) :
    (mcZeroEquiv B hB).toLinearEquiv (Submodule.Quotient.mk u) = ∑ i : Fin r, B i (u i) := rfl

/-- Preservation of condition `(∗∗)` under algebraic middle convolution: over `[CommRing R]`,
`HasDoubleStarCond B` implies `HasDoubleStarCond (mcEnd B μ)` for every `μ : R`. -/
theorem HasDoubleStarCond.mcEnd {r : ℕ} {B : Fin r → Module.End R V}
    (hB : HasDoubleStarCond B) (μ : R) : HasDoubleStarCond (Module.End.mcEnd B μ) := by
  intro i τ
  rw [eq_top_iff]
  intro q _
  rcases Submodule.Quotient.mk_surjective _ q with ⟨w, rfl⟩
  let S : Submodule R (MiddleConvSpace B μ) :=
    (⨆ (j : Fin r) (_ : j ≠ i), LinearMap.range (Module.End.mcEnd B μ j)) ⊔
      LinearMap.range (Module.End.mcEnd B μ i + τ • 1)
  have hsingle_ne : ∀ (k : Fin r), k ≠ i → ∀ v : V,
      (Submodule.Quotient.mk (Pi.single k v) : MiddleConvSpace B μ) ∈ S := by
    intro k hki v
    rcases exists_convEnd_eq_single hB μ k v with ⟨u, hu⟩
    exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hki
      ⟨Submodule.Quotient.mk u, by rw [mcEnd_mk, hu]⟩))
  let T : Submodule R V :=
    S.comap ((convSubmodule B μ).mkQ.comp (LinearMap.single R (fun _ ↦ V) i))
  have hT_eq : T = ⊤ := by
    rw [eq_top_iff, ← hB i (μ + τ)]
    refine sup_le (iSup₂_le fun m hm _ ⟨y, hy⟩ ↦ ?_) (fun _ ⟨y, hy⟩ ↦ ?_)
    · rw [← hy]
      change (Submodule.Quotient.mk (Pi.single i (B m y)) : MiddleConvSpace B μ) ∈ S
      have heq : (Submodule.Quotient.mk (Pi.single i (B m y)) : MiddleConvSpace B μ) =
          (Module.End.mcEnd B μ i + τ • 1) (Submodule.Quotient.mk (Pi.single m y)) -
            τ • (Submodule.Quotient.mk (Pi.single m y) : MiddleConvSpace B μ) := by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, mcEnd_mk,
          convEnd_single_of_ne B μ hm.symm y, ← Submodule.Quotient.mk_smul,
          ← Submodule.Quotient.mk_add, ← Submodule.Quotient.mk_sub, add_sub_cancel_right]
      exact heq ▸ S.sub_mem (Submodule.mem_sup_right ⟨_, rfl⟩) (S.smul_mem τ (hsingle_ne m hm y))
    · rw [← hy]
      change (Submodule.Quotient.mk (Pi.single i ((B i + (μ + τ) • 1) y)) :
          MiddleConvSpace B μ) ∈ S
      have heq : (Submodule.Quotient.mk (Pi.single i ((B i + (μ + τ) • 1) y)) :
          MiddleConvSpace B μ) =
          (Module.End.mcEnd B μ i + τ • 1) (Submodule.Quotient.mk (Pi.single i y)) := by
        simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, mcEnd_mk,
          convEnd_single_self, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
          ← Pi.single_smul, ← Pi.single_add]
        congr 2; rw [add_smul, add_assoc]
      exact heq ▸ Submodule.mem_sup_right ⟨_, rfl⟩
  have hsingle_all : ∀ (k : Fin r) (v : V),
      (Submodule.Quotient.mk (Pi.single k v) : MiddleConvSpace B μ) ∈ S := fun k v ↦ by
    by_cases hki : k = i
    · subst hki; exact show v ∈ T from hT_eq ▸ Submodule.mem_top
    · exact hsingle_ne k hki v
  rw [pi_eq_sum_single w, ← Submodule.mkQ_apply, map_sum]
  exact S.sum_mem fun k _ ↦ by simpa using hsingle_all k (w k)

end CommRingProps

section FieldProps

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over `[Field K]`, for nonzero `μ`, `u ∈ convSubmodule B μ` if and only if
`B k (μ • u k + ∑ i, B i (u i)) = 0` for all `k : Fin r`. -/
theorem mem_convSubmodule_iff_of_ne_zero {r : ℕ} {B : Fin r → Module.End K V} {μ : K}
    (hμ : μ ≠ 0) {u : Fin r → V} :
    u ∈ convSubmodule B μ ↔ ∀ k : Fin r, B k (μ • u k + ∑ i : Fin r, B i (u i)) = 0 :=
  mem_convSubmodule_iff_of_isUnit (isUnit_iff_ne_zero.mpr hμ)

/-- Preservation of condition `(∗)` under algebraic middle convolution: over `[Field K]`,
`HasStarCond B` implies `HasStarCond (mcEnd B μ)` for every `μ : K`. -/
theorem HasStarCond.mcEnd {r : ℕ} {B : Fin r → Module.End K V} (hB : HasStarCond B) (μ : K) :
    HasStarCond (Module.End.mcEnd B μ) := by
  rw [hasStarCond_iff]
  intro i τ q hq1 hq2
  rcases Submodule.Quotient.mk_surjective _ q with ⟨u, rfl⟩
  rw [Submodule.Quotient.mk_eq_zero]
  by_cases hμ : μ = 0
  · subst hμ
    let s : V := ∑ m : Fin r, B m (u m)
    have hsum_zero_of_mem : ∀ z : Fin r → V, z ∈ convSubmodule B 0 →
        ∑ m : Fin r, B m (z m) = 0 := fun z hz ↦ by
      rw [convSubmodule_def, Submodule.mem_sup] at hz
      rcases hz with ⟨a, ha, b, hb, hab⟩
      rw [mem_convKernel_iff] at ha; rw [mem_convSumKer_iff] at hb
      have hbi := hb i; rw [zero_smul, zero_add] at hbi
      calc ∑ m : Fin r, B m (z m) = ∑ m : Fin r, B m (a m + b m) :=
            Finset.sum_congr rfl fun m _ ↦ by rw [← Pi.add_apply, hab]
        _ = ∑ m : Fin r, B m (a m) + ∑ m : Fin r, B m (b m) := by
            simp_rw [map_add, Finset.sum_add_distrib]
        _ = 0 := by rw [Finset.sum_eq_zero (fun m _ ↦ ha m), zero_add, hbi]
    have hsi : ∀ j : Fin r, j ≠ i → B j s = 0 := fun j hji ↦ by
      have hs0 := hsum_zero_of_mem (Pi.single j s)
        (by simpa [mcEnd_mk, convEnd_apply] using hq1 j hji)
      rwa [sum_apply_single] at hs0
    have hsi_i : B i s + τ • s = 0 := by
      have hi : (Pi.single i s : Fin r → V) + τ • u ∈ convSubmodule B 0 := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_add,
          Submodule.Quotient.mk_smul]
        simpa only [mcEnd_mk, convEnd_apply, zero_smul, zero_add] using hq2
      simpa only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, Finset.sum_add_distrib,
        ← Finset.smul_sum, sum_apply_single, s] using
        hsum_zero_of_mem ((Pi.single i s : Fin r → V) + τ • u) hi
    exact convSumKer_le_convSubmodule B 0
      (mem_convSumKer_iff.mpr fun k ↦ by simp [s, hasStarCond_iff.mp hB i τ s hsi hsi_i])
  · let s : V := ∑ m : Fin r, B m (u m)
    let w : Fin r → V := fun k ↦ μ • u k + s
    have hwk : ∀ k : Fin r, k ≠ i → B k (w k) = 0 := fun k hki ↦
      apply_eq_zero_of_single_mem_convSubmodule hB μ
        (by simpa [mcEnd_mk, convEnd_apply, w, s] using hq1 k hki)
    have hi_mem : (Pi.single i (w i) : Fin r → V) + τ • u ∈ convSubmodule B μ := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]
      simpa only [mcEnd_mk, convEnd_apply, w, s] using hq2
    have hfor := forall_apply_smul_add_sum_eq_zero_of_mem_convSubmodule hi_mem
    have hsum_z : ∑ m : Fin r, B m (((Pi.single i (w i) : Fin r → V) + τ • u) m) =
        B i (w i) + τ • s := by
      simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, Finset.sum_add_distrib,
        ← Finset.smul_sum, sum_apply_single, s]
    have hBi_ne : ∀ k : Fin r, k ≠ i → B k (B i (w i)) = 0 := fun k hki ↦ by
      have hk := hfor k
      rw [hsum_z, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hki, zero_add] at hk
      have hrewrite : μ • (τ • u k) + (B i (w i) + τ • s) = τ • w k + B i (w i) := by
        simp only [w, smul_add, smul_comm μ τ (u k)]; abel
      rwa [hrewrite, map_add, map_smul, hwk k hki, smul_zero, zero_add] at hk
    have hBi_self : B i (B i (w i)) + (μ + τ) • (B i (w i)) = 0 := by
      have hi := hfor i
      rw [hsum_z, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same] at hi
      have hrewrite : μ • (w i + τ • u i) + (B i (w i) + τ • s) = (μ + τ) • w i + B i (w i) := by
        simp only [w, smul_add, add_smul, smul_comm μ τ (u i)]; abel
      rwa [hrewrite, map_add, map_smul, add_comm] at hi
    have hBi_eq : B i (w i) = 0 := hasStarCond_iff.mp hB i (μ + τ) (B i (w i)) hBi_ne hBi_self
    rw [mem_convSubmodule_iff_of_ne_zero hμ]
    intro k
    by_cases hki : k = i
    · subst hki; exact hBi_eq
    · exact hwk k hki

/-- Preservation of tuple irreducibility under algebraic middle convolution: over `[Field K]`,
`IsIrreducibleTuple B` implies `IsIrreducibleTuple (mcEnd B μ)` for every `μ : K`. -/
theorem IsIrreducibleTuple.mcEnd {r : ℕ} {B : Fin r → Module.End K V}
    (hB : IsIrreducibleTuple B) (μ : K) : IsIrreducibleTuple (Module.End.mcEnd B μ) := by
  intro U hU
  by_cases hall : ∀ j : Fin r, B j = 0
  · left
    rw [Submodule.eq_bot_iff]
    intro q _
    rcases Submodule.Quotient.mk_surjective _ q with ⟨u, rfl⟩
    rw [Submodule.Quotient.mk_eq_zero]
    exact convKernel_le_convSubmodule B μ
      (mem_convKernel_iff.mpr fun i ↦ by rw [hall i, LinearMap.zero_apply])
  · push Not at hall
    rcases hall with ⟨j₀, hj₀⟩
    have hker : (⨅ j : Fin r, LinearMap.ker (B j)) = ⊥ := by
      have hinv : ∀ k : Fin r, ∀ x ∈ ⨅ j : Fin r, LinearMap.ker (B j),
          B k x ∈ ⨅ j : Fin r, LinearMap.ker (B j) := by
        intro k x hx
        simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
        exact fun j ↦ by rw [hx k, map_zero]
      rcases hB _ hinv with hbot | htop
      · exact hbot
      · exfalso
        apply hj₀
        ext x
        have hx : x ∈ ⨅ j : Fin r, LinearMap.ker (B j) := htop.symm ▸ Submodule.mem_top
        simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx
        exact hx j₀
    let π := (convSubmodule B μ).mkQ
    let U' : Submodule K (Fin r → V) := U.comap π
    have hU'_inv : ∀ j : Fin r, ∀ u ∈ U', convEnd B μ j u ∈ U' := fun j u hu ↦ by
      change π (convEnd B μ j u) ∈ U
      rw [show π (convEnd B μ j u) = Module.End.mcEnd B μ j (π u) by simp [π]]
      exact hU j (π u) hu
    let Wj : Fin r → Submodule K V := fun j ↦ U'.comap (LinearMap.single K (fun _ ↦ V) j)
    let W : Submodule K V := ⨅ j : Fin r, Wj j
    have hWj_step : ∀ (k : Fin r) {v : V}, v ∈ Wj k → B k v ∈ W := by
      intro k v hv
      rw [Submodule.mem_iInf]
      intro j
      change (Pi.single j (B k v) : Fin r → V) ∈ U'
      have hsingle : (Pi.single k v : Fin r → V) ∈ U' := hv
      by_cases hjk : j = k
      · subst hjk
        have h1 : (Pi.single j (B j v + μ • v) : Fin r → V) ∈ U' := by
          simpa only [convEnd_single_self] using hU'_inv j (Pi.single j v) hsingle
        have h2 : (Pi.single j (μ • v) : Fin r → V) ∈ U' := by
          rw [← LinearMap.single_apply (R := K) (φ := fun _ ↦ V), map_smul]
          exact U'.smul_mem μ hsingle
        simpa only [← Pi.single_sub, add_sub_cancel_right] using U'.sub_mem h1 h2
      · simpa only [convEnd_single_of_ne B μ hjk v] using hU'_inv j (Pi.single k v) hsingle
    have hW_inv : ∀ k : Fin r, ∀ v ∈ W, B k v ∈ W := fun k v hv ↦ by
      rw [Submodule.mem_iInf] at hv
      exact hWj_step k (hv k)
    rcases hB W hW_inv with hW_bot | hW_top
    · left
      rw [Submodule.eq_bot_iff]
      intro q hq
      rcases Submodule.Quotient.mk_surjective _ q with ⟨u, rfl⟩
      rw [Submodule.Quotient.mk_eq_zero]
      have hB_zero : ∀ j : Fin r, B j (μ • u j + ∑ m : Fin r, B m (u m)) = 0 := fun j ↦ by
        have hW_mem := hWj_step j (hU'_inv j u hq)
        rwa [hW_bot, Submodule.mem_bot] at hW_mem
      by_cases hμ : μ = 0
      · subst hμ
        have hs0_mem : ∑ m : Fin r, B m (u m) ∈ (⊥ : Submodule K V) := by
          rw [← hker, Submodule.mem_iInf]
          exact fun j ↦ LinearMap.mem_ker.mpr (by simpa using hB_zero j)
        rw [Submodule.mem_bot] at hs0_mem
        exact convSumKer_le_convSubmodule B 0
          (mem_convSumKer_iff.mpr fun _ ↦ by simpa using hs0_mem)
      · exact (mem_convSubmodule_iff_of_ne_zero hμ).mpr hB_zero
    · right
      rw [eq_top_iff]
      intro q _
      rcases Submodule.Quotient.mk_surjective _ q with ⟨u, rfl⟩
      change u ∈ U'
      rw [pi_eq_sum_single u]
      refine U'.sum_mem fun j _ ↦ ?_
      have hv : u j ∈ W := hW_top.symm ▸ Submodule.mem_top
      rw [Submodule.mem_iInf] at hv
      exact hv j

end FieldProps

end Properties

/-! ### 4. Concrete non-vacuity and sharpness witnesses on `Fin 2 → ℂ` -/

section Witnesses

/-- Concrete `Fin 2` tuple of nilpotent shift operators `(x₀, x₁) ↦ (x₁, 0)` and
`(x₀, x₁) ↦ (0, x₀)` over any commutative ring `R`. -/
def nilpotentShiftTuple (R : Type*) [CommRing R] : Fin 2 → Module.End R (Fin 2 → R)
  | ⟨0, _⟩ =>
    { toFun v := fun i ↦ if i = 0 then v 1 else 0
      map_add' _ _ := by ext i; fin_cases i <;> simp
      map_smul' _ _ := by ext i; fin_cases i <;> simp }
  | ⟨1, _⟩ =>
    { toFun v := fun i ↦ if i = 1 then v 0 else 0
      map_add' _ _ := by ext i; fin_cases i <;> simp
      map_smul' _ _ := by ext i; fin_cases i <;> simp }

/-- Coordinate evaluation of `nilpotentShiftTuple R 0`. -/
@[simp]
theorem nilpotentShiftTuple_zero_apply (R : Type*) [CommRing R] (v : Fin 2 → R) :
    nilpotentShiftTuple R 0 v = fun i ↦ if i = 0 then v 1 else 0 := rfl

/-- Coordinate evaluation of `nilpotentShiftTuple R 1`. -/
@[simp]
theorem nilpotentShiftTuple_one_apply (R : Type*) [CommRing R] (v : Fin 2 → R) :
    nilpotentShiftTuple R 1 v = fun i ↦ if i = 1 then v 0 else 0 := rfl

/-- `nilpotentShiftTuple K` is irreducible over any field `K`. -/
theorem isIrreducibleTuple_nilpotentShiftTuple (K : Type*) [Field K] :
    IsIrreducibleTuple (nilpotentShiftTuple K) := by
  intro U hU
  by_cases hbot : U = ⊥
  · exact Or.inl hbot
  · right
    rw [Submodule.eq_bot_iff] at hbot
    push Not at hbot
    rcases hbot with ⟨v, hv, hv0⟩
    have he10 : (fun i : Fin 2 ↦ if i = 0 then (1 : K) else 0) ∈ U := by
      by_cases hv1 : v 1 = 0
      · have hv0' : v 0 ≠ 0 := fun h0 ↦ hv0 (by ext i; fin_cases i <;> simp [h0, hv1])
        have hsmul := U.smul_mem (v 0)⁻¹ (hU 0 _ (hU 1 v hv))
        convert hsmul using 1; ext i; fin_cases i <;> simp [inv_mul_cancel₀ hv0']
      · have hsmul := U.smul_mem (v 1)⁻¹ (hU 0 v hv)
        convert hsmul using 1; ext i; fin_cases i <;> simp [inv_mul_cancel₀ hv1]
    have he01 : (fun i : Fin 2 ↦ if i = 1 then (1 : K) else 0) ∈ U := by
      convert hU 1 _ he10 using 1; ext i; fin_cases i <;> simp
    rw [eq_top_iff]
    intro w _
    have hw : w = w 0 • (fun i : Fin 2 ↦ if i = 0 then (1 : K) else 0) +
        w 1 • (fun i : Fin 2 ↦ if i = 1 then (1 : K) else 0) := by
      ext i; fin_cases i <;> simp
    exact hw ▸ U.add_mem (U.smul_mem (w 0) he10) (U.smul_mem (w 1) he01)

/-- `nilpotentShiftTuple R` satisfies condition `(∗)` over any commutative ring `R`. -/
theorem hasStarCond_nilpotentShiftTuple (R : Type*) [CommRing R] :
    HasStarCond (nilpotentShiftTuple R) := by
  rw [hasStarCond_iff]
  intro i τ v hj hi
  fin_cases i
  · have h1 : v 0 = 0 := by simpa using congr_fun (hj 1 (by decide)) 1
    have h0 := congr_fun hi 0
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at h0
    change (nilpotentShiftTuple R 0 v) 0 + τ • v 0 = 0 at h0
    rw [nilpotentShiftTuple_zero_apply] at h0
    simp only [↓reduceIte, h1, smul_zero, add_zero] at h0
    ext k; fin_cases k <;> simp [h1, h0]
  · have h0 : v 1 = 0 := by simpa using congr_fun (hj 0 (by decide)) 0
    have h1 := congr_fun hi 1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply] at h1
    change (nilpotentShiftTuple R 1 v) 1 + τ • v 1 = 0 at h1
    rw [nilpotentShiftTuple_one_apply] at h1
    simp only [↓reduceIte, h0, smul_zero, add_zero] at h1
    ext k; fin_cases k <;> simp [h0, h1]

/-- `nilpotentShiftTuple R` satisfies condition `(∗∗)` over any commutative ring `R`. -/
theorem hasDoubleStarCond_nilpotentShiftTuple (R : Type*) [CommRing R] :
    HasDoubleStarCond (nilpotentShiftTuple R) := by
  intro i τ
  rw [eq_top_iff]
  intro w _
  fin_cases i
  · let a : Fin 2 → R := fun k ↦ if k = 1 then w 0 else 0
    let b : Fin 2 → R := fun k ↦ if k = 0 then w 1 - τ * w 0 else 0
    rw [show w = nilpotentShiftTuple R 1 b + (nilpotentShiftTuple R 0 + τ • 1) a by
      ext k; fin_cases k <;> simp [a, b, smul_eq_mul]]
    exact Submodule.add_mem_sup
      (Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (by decide) ⟨b, rfl⟩)) ⟨a, rfl⟩
  · let a : Fin 2 → R := fun k ↦ if k = 0 then w 1 else 0
    let b : Fin 2 → R := fun k ↦ if k = 1 then w 0 - τ * w 1 else 0
    rw [show w = nilpotentShiftTuple R 0 b + (nilpotentShiftTuple R 1 + τ • 1) a by
      ext k; fin_cases k <;> simp [a, b, smul_eq_mul]]
    exact Submodule.add_mem_sup
      (Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (by decide) ⟨b, rfl⟩)) ⟨a, rfl⟩

/-- For any nonzero `μ : ℂ`, the middle convolution space `MiddleConvSpace (nilpotentShiftTuple ℂ)
μ` is nontrivial. -/
theorem nontrivial_middleConvSpace_nilpotentShiftTuple {μ : ℂ} (hμ0 : μ ≠ 0) :
    Nontrivial (MiddleConvSpace (nilpotentShiftTuple ℂ) μ) := by
  let u : Fin 2 → (Fin 2 → ℂ) := fun j k ↦ if j = 0 ∧ k = 1 then 1 else 0
  have hnot : u ∉ convSubmodule (nilpotentShiftTuple ℂ) μ := by
    rw [mem_convSubmodule_iff_of_ne_zero hμ0]
    intro h
    have h0 := congr_fun (h 0) 0
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv, Finset.sum_pair (by decide)] at h0
    simp only [Fin.isValue, nilpotentShiftTuple_zero_apply, ↓reduceIte,
      nilpotentShiftTuple_one_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      u] at h0
    norm_num at h0
    exact hμ0 h0
  exact ⟨⟨Submodule.Quotient.mk u, 0,
    fun hq ↦ hnot (by rwa [← Submodule.Quotient.mk_eq_zero])⟩⟩

/-- Concrete non-vacuity witness on `Fin 2 → ℂ`: there exists an irreducible `Fin 2` tuple
satisfying both `(∗)` and `(∗∗)` whose middle convolution space at `μ = 1` is nontrivial. -/
theorem exists_irred_star_doubleStar_nontrivial_mc :
    ∃ B : Fin 2 → Module.End ℂ (Fin 2 → ℂ),
      IsIrreducibleTuple B ∧ HasStarCond B ∧ HasDoubleStarCond B ∧
        Nontrivial (MiddleConvSpace B 1) :=
  ⟨nilpotentShiftTuple ℂ, isIrreducibleTuple_nilpotentShiftTuple ℂ,
    hasStarCond_nilpotentShiftTuple ℂ, hasDoubleStarCond_nilpotentShiftTuple ℂ,
    nontrivial_middleConvSpace_nilpotentShiftTuple one_ne_zero⟩

/-- Sharpness witness for `mcZeroEquiv` on `Fin 2 → ℂ`: when condition `(∗∗)` fails (for `B = 0`),
`mcEnd B 0` need not be equivalent to `B`. -/
theorem exists_not_hasDoubleStarCond_and_isEmpty_tupleEquiv_mcZero :
    ∃ B : Fin 2 → Module.End ℂ (Fin 2 → ℂ),
      ¬ HasDoubleStarCond B ∧ IsEmpty (TupleEquiv (mcEnd B 0) B) := by
  refine ⟨0, fun hd ↦ ?_, ⟨fun e ↦ ?_⟩⟩
  · have htop := hd 0 0
    simp only [Pi.zero_apply, zero_smul, add_zero, LinearMap.range_zero, iSup_bot,
      sup_idem] at htop
    have hmem : (fun _ : Fin 2 ↦ (1 : ℂ)) ∈ (⊤ : Submodule ℂ (Fin 2 → ℂ)) := Submodule.mem_top
    rw [← htop, Submodule.mem_bot] at hmem
    have h0 := congr_fun hmem 0; simp at h0
  · have hsub : Subsingleton (MiddleConvSpace (0 : Fin 2 → Module.End ℂ (Fin 2 → ℂ)) 0) := by
      refine ⟨fun x y ↦ ?_⟩
      rcases Submodule.Quotient.mk_surjective _ x with ⟨ux, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ y with ⟨uy, rfl⟩
      rw [Submodule.Quotient.eq]
      exact convKernel_le_convSubmodule _ 0 (mem_convKernel_iff.mpr fun i ↦ by simp)
    have hv : (e.toLinearEquiv.symm (fun _ ↦ 1) : _) = e.toLinearEquiv.symm 0 :=
      Subsingleton.elim _ _
    have h0 := congr_fun (e.toLinearEquiv.symm.injective hv) 0; simp at h0

end Witnesses

end Module.End
