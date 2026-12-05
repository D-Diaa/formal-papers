module

public import PaperLib.Algebra.NonAssociative.MalcevPoissonJordan.Basic
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Field.ZMod

/-!
# Split Malcev–Poisson–Jordan Algebras, Root Decompositions, and Jordan Collapse

Root-space theory, Sagle-driven root multiplication laws, Jordan product collapse, sharpness
counterexamples, and weight-space decomposition of ideals for split Malcev–Poisson–Jordan (MPJ)
algebras over fields:

1. **Root spaces, MASA, and split MPJ**: `rootSpace`, `rootSystem`, `IsAbelianSubmodule`, `IsMASA`,
   `splitPiece`, `IsSplitMalcev`, and `IsSplitMPJ`.
2. **Zero-root space and automatic MASA**: `iSupIndep_rootSpace`, `iSupIndep_splitPiece`,
   `rootSpace_zero_eq`, `IsSplitMalcev.rootSpace_zero_eq`, `isMASA_of_sup_iSup_eq_top`, and
   `IsSplitMPJ.of_sup_iSup_eq_top`.
3. **Root multiplication laws**: `bracket_mem_rootSpace_of_ne`,
   `IsSplitMalcev.bracket_mem_rootSpace_self`, `IsSplitMPJ.bracket_mem_rootSpace_of_ne`,
   `IsSplitMPJ.bracket_mem_rootSpace_self`,
   `PaperLib.LinearMap.IsLeibnizBracket.mul_mem_rootSpace`, and
   `IsSplitMPJ.mul_mem_rootSpace_of_mem_H`.
4. **Jordan product collapse and sharpness**: `IsSplitMPJ.mul_eq_zero`, `IsSplitMPJ.not_isSimple`,
   `charTwoSplitMulNeZero` (`ZMod 2`), and `nonAbelianMulSplitWitness` (`ℚ`).
5. **Ideal weight decomposition**: `adInvariant_eq_sup_iSup_inter_rootSpace`,
   `IsSplitMPJ.ideal_eq_sup_iSup_inter_rootSpace`, `IsSplitMPJ.center_le_H`,
   `IsSplitMPJ.ideal_le_H_iff_le_center`, `IsSplitMPJ.ideal_eq_bot_of_le_H`, and
   `IsSplitMPJ.exists_inter_rootSpace_ne_bot`.

## Main declarations
- `PaperLib.MalcevPoissonJordan.rootSpace`, `PaperLib.MalcevPoissonJordan.rootSystem`,
  `PaperLib.MalcevPoissonJordan.IsAbelianSubmodule`, `PaperLib.MalcevPoissonJordan.IsMASA`,
  `PaperLib.MalcevPoissonJordan.splitPiece`, `PaperLib.MalcevPoissonJordan.IsSplitMalcev`,
  `PaperLib.MalcevPoissonJordan.IsSplitMPJ`
- `PaperLib.MalcevPoissonJordan.iSupIndep_rootSpace`,
  `PaperLib.MalcevPoissonJordan.iSupIndep_splitPiece`,
  `PaperLib.MalcevPoissonJordan.rootSpace_zero_eq`,
  `PaperLib.MalcevPoissonJordan.IsSplitMalcev.rootSpace_zero_eq`,
  `PaperLib.MalcevPoissonJordan.isMASA_of_sup_iSup_eq_top`,
  `PaperLib.MalcevPoissonJordan.IsSplitMPJ.of_sup_iSup_eq_top`
- `PaperLib.MalcevPoissonJordan.bracket_mem_rootSpace_of_ne`,
  `PaperLib.MalcevPoissonJordan.IsSplitMalcev.bracket_mem_rootSpace_self`,
  `PaperLib.MalcevPoissonJordan.IsSplitMPJ.bracket_mem_rootSpace_of_ne`,
  `PaperLib.MalcevPoissonJordan.IsSplitMPJ.bracket_mem_rootSpace_self`,
  `PaperLib.LinearMap.IsLeibnizBracket.mul_mem_rootSpace`,
  `PaperLib.MalcevPoissonJordan.IsSplitMPJ.mul_mem_rootSpace_of_mem_H`
- `PaperLib.MalcevPoissonJordan.IsSplitMPJ.mul_eq_zero_of_mem_H_of_mem_rootSpace`,
  `PaperLib.MalcevPoissonJordan.IsSplitMPJ.mul_eq_zero_of_mem_H`,
  `PaperLib.MalcevPoissonJordan.IsSplitMPJ.mul_eq_zero`,
  `PaperLib.MalcevPoissonJordan.IsSplitMPJ.not_isSimple`,
  `PaperLib.MalcevPoissonJordan.CharTwoSplitWitness`,
  `PaperLib.MalcevPoissonJordan.charTwoSplitMulNeZero`,
  `PaperLib.MalcevPoissonJordan.NonAbelianHProd`,
  `PaperLib.MalcevPoissonJordan.nonAbelianMulSplitWitness`
- `PaperLib.MalcevPoissonJordan.adInvariant_eq_sup_iSup_inter_rootSpace`,
  `PaperLib.MalcevPoissonJordan.IsSplitMPJ.ideal_eq_sup_iSup_inter_rootSpace`,
  `PaperLib.MalcevPoissonJordan.IsSplitMPJ.center_le_H`,
  `PaperLib.MalcevPoissonJordan.IsSplitMPJ.ideal_le_H_iff_le_center`,
  `PaperLib.MalcevPoissonJordan.IsSplitMPJ.ideal_eq_bot_of_le_H`,
  `PaperLib.MalcevPoissonJordan.IsSplitMPJ.exists_inter_rootSpace_ne_bot`
-/

public section

namespace PaperLib

namespace MalcevPoissonJordan

/-! ### 1. Root spaces, root systems, MASA, and split MPJ algebras -/

section RootDefs
variable {K P : Type*} [CommRing K] [AddCommGroup P] [Module K P]
/-- The *root space* `P_α = {v : P | ∀ h : H, B h v = α h • v}` relative to `H` and `α ∈ H*`. -/
def rootSpace (B : P →ₗ[K] P →ₗ[K] P) (H : Submodule K P) (α : Module.Dual K H) :
    Submodule K P where
  carrier := {v : P | ∀ h : H, B h v = α h • v}
  add_mem' {u v} hu hv h := by rw [map_add, hu h, hv h, smul_add]
  zero_mem' h := by rw [map_zero, smul_zero]
  smul_mem' c {v} hv h := by rw [map_smul, hv h, smul_comm]

theorem rootSpace_def (B : P →ₗ[K] P →ₗ[K] P) (H : Submodule K P) (α : Module.Dual K H) :
    (rootSpace B H α : Set P) = {v : P | ∀ h : H, B h v = α h • v} := by rfl

theorem mem_rootSpace_iff {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P}
    {α : Module.Dual K H} {v : P} : v ∈ rootSpace B H α ↔ ∀ h : H, B h v = α h • v := by rfl

/-- Membership in `rootSpace B H 0` is centralizer membership for `H`. -/
theorem mem_rootSpace_zero_iff {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P} {v : P} :
    v ∈ rootSpace B H 0 ↔ ∀ x ∈ H, B x v = 0 :=
  ⟨fun hv x hx ↦ by simpa using hv ⟨x, hx⟩, fun hv ⟨x, hx⟩ ↦ by simpa using hv x hx⟩

/-- Every bracket-abelian submodule `H` lies inside `rootSpace B H 0`. -/
theorem le_rootSpace_zero_of_lie_eq_zero {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P}
    (hH : ∀ x ∈ H, ∀ y ∈ H, B x y = 0) : H ≤ rootSpace B H 0 :=
  fun _ hy ↦ mem_rootSpace_zero_iff.mpr fun x hx ↦ hH x hx _ hy

/-- The *root system* `Λ = {α ∈ H* | α ≠ 0 ∧ P_α ≠ ⊥}` of nonzero roots relative to `H`. -/
@[expose] def rootSystem (B : P →ₗ[K] P →ₗ[K] P) (H : Submodule K P) : Set (Module.Dual K H) :=
  {α : Module.Dual K H | α ≠ 0 ∧ rootSpace B H α ≠ ⊥}

theorem rootSystem_def (B : P →ₗ[K] P →ₗ[K] P) (H : Submodule K P) :
    rootSystem B H = {α : Module.Dual K H | α ≠ 0 ∧ rootSpace B H α ≠ ⊥} := rfl

@[simp, grind =] theorem mem_rootSystem_iff {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P}
    {α : Module.Dual K H} : α ∈ rootSystem B H ↔ α ≠ 0 ∧ rootSpace B H α ≠ ⊥ := Iff.rfl

theorem zero_notMem_rootSystem (B : P →ₗ[K] P →ₗ[K] P) (H : Submodule K P) :
    (0 : Module.Dual K H) ∉ rootSystem B H := fun h ↦ h.1 rfl

/-- Any nonzero functional outside `rootSystem B H` has trivial root space `rootSpace B H α = ⊥`. -/
theorem rootSpace_eq_bot_of_notMem_rootSystem {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P}
    {α : Module.Dual K H} (hα0 : α ≠ 0) (hα : α ∉ rootSystem B H) : rootSpace B H α = ⊥ := by
  by_contra hne; exact hα ⟨hα0, hne⟩

/-- `H` is a *maximal abelian subalgebra* (*MASA*) of `(P, B)` if `B` vanishes on `H × H` and every
`K`-submodule `S ≥ H` on which `B` vanishes equals `H`. -/
@[expose] def IsMASA (B : P →ₗ[K] P →ₗ[K] P) (H : Submodule K P) : Prop :=
  (∀ x ∈ H, ∀ y ∈ H, B x y = 0) ∧
    ∀ S : Submodule K P, (∀ x ∈ S, ∀ y ∈ S, B x y = 0) → H ≤ S → S = H

theorem isMASA_def (B : P →ₗ[K] P →ₗ[K] P) (H : Submodule K P) :
    IsMASA B H = ((∀ x ∈ H, ∀ y ∈ H, B x y = 0) ∧
      ∀ S : Submodule K P, (∀ x ∈ S, ∀ y ∈ S, B x y = 0) → H ≤ S → S = H) := rfl

theorem isMASA_iff {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P} :
    IsMASA B H ↔ (∀ x ∈ H, ∀ y ∈ H, B x y = 0) ∧
      ∀ S : Submodule K P, (∀ x ∈ S, ∀ y ∈ S, B x y = 0) → H ≤ S → S = H := Iff.rfl

theorem IsMASA.lie_eq_zero {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P} (h : IsMASA B H)
    {x y : P} (hx : x ∈ H) (hy : y ∈ H) : B x y = 0 := h.1 x hx y hy

theorem IsMASA.eq_of_lie_eq_zero {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P} (h : IsMASA B H)
    {S : Submodule K P} (hS : ∀ x ∈ S, ∀ y ∈ S, B x y = 0) (hHS : H ≤ S) : S = H := h.2 S hS hHS

/-- Submodule family on `Option (rootSystem B H)` sending `none ↦ H` and `some α ↦ P_α`. -/
@[expose] def splitPiece (B : P →ₗ[K] P →ₗ[K] P) (H : Submodule K P) :
    Option (rootSystem B H) → Submodule K P
  | none => H
  | some α => rootSpace B H α.1

theorem splitPiece_def (B : P →ₗ[K] P →ₗ[K] P) (H : Submodule K P)
    (i : Option (rootSystem B H)) :
    splitPiece B H i = Option.casesOn i H fun α ↦ rootSpace B H α.1 := by cases i <;> rfl

@[simp, grind =] theorem splitPiece_none (B : P →ₗ[K] P →ₗ[K] P) (H : Submodule K P) :
    splitPiece B H none = H := rfl

@[simp, grind =] theorem splitPiece_some (B : P →ₗ[K] P →ₗ[K] P) (H : Submodule K P)
    (α : rootSystem B H) : splitPiece B H (some α) = rootSpace B H α.1 := rfl

/-- The supremum of `splitPiece B H` equals `H ⊔ ⨆ α : rootSystem B H, rootSpace B H α.1`. -/
theorem iSup_splitPiece (B : P →ₗ[K] P →ₗ[K] P) (H : Submodule K P) :
    (⨆ i, splitPiece B H i) = H ⊔ ⨆ α : rootSystem B H, rootSpace B H α.1 := iSup_option _
end RootDefs

section AbelianSubmoduleDefs
variable {K P : Type*} [CommRing K] [NonUnitalNonAssocCommRing P] [Module K P]
/-- A `K`-submodule `H ≤ P` is *MPJ-abelian* if `B x y = 0` and `x * y = 0` for all `x, y ∈ H`. -/
@[expose] def IsAbelianSubmodule (B : P →ₗ[K] P →ₗ[K] P) (H : Submodule K P) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, B x y = 0 ∧ x * y = 0

theorem isAbelianSubmodule_def (B : P →ₗ[K] P →ₗ[K] P) (H : Submodule K P) :
    IsAbelianSubmodule B H = ∀ x ∈ H, ∀ y ∈ H, B x y = 0 ∧ x * y = 0 := rfl

@[grind =] theorem isAbelianSubmodule_iff {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P} :
    IsAbelianSubmodule B H ↔ ∀ x ∈ H, ∀ y ∈ H, B x y = 0 ∧ x * y = 0 := Iff.rfl

theorem IsAbelianSubmodule.lie_eq_zero {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P}
    (h : IsAbelianSubmodule B H) {x y : P} (hx : x ∈ H) (hy : y ∈ H) : B x y = 0 := (h x hx y hy).1

theorem IsAbelianSubmodule.mul_eq_zero {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P}
    (h : IsAbelianSubmodule B H) {x y : P} (hx : x ∈ H) (hy : y ∈ H) : x * y = 0 := (h x hx y hy).2

/-- Bundles an `IsAbelianSubmodule B H` as an `MPJSubalgebra K P B`. -/
def IsAbelianSubmodule.toMPJSubalgebra {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P}
    (h : IsAbelianSubmodule B H) : MPJSubalgebra K P B :=
  ⟨H, fun hx hy ↦ by rw [h.lie_eq_zero hx hy]; exact H.zero_mem,
    fun hx hy ↦ by rw [h.mul_eq_zero hx hy]; exact H.zero_mem⟩

@[simp] theorem IsAbelianSubmodule.toMPJSubalgebra_toSubmodule {B : P →ₗ[K] P →ₗ[K] P}
    {H : Submodule K P} (h : IsAbelianSubmodule B H) : h.toMPJSubalgebra.toSubmodule = H := by rfl

theorem IsAbelianSubmodule.isAbelian_toMPJSubalgebra {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P}
    (h : IsAbelianSubmodule B H) : h.toMPJSubalgebra.IsAbelian := h
end AbelianSubmoduleDefs
section SplitMalcevDefs
variable {K P : Type*} [Field K] [AddCommGroup P] [Module K P]
/-- `(P, B)` is a *split Malcev algebra* over `K` relative to `H` if `B` is Malcev, `H` is a MASA
of `(P, B)`, and `splitPiece B H` is an internal direct sum decomposition of `P`. -/
@[expose] def IsSplitMalcev (B : P →ₗ[K] P →ₗ[K] P) (H : Submodule K P) : Prop :=
  LinearMap.IsMalcevBracket B ∧ IsMASA B H ∧ iSupIndep (splitPiece B H) ∧
    ⨆ i, splitPiece B H i = ⊤

theorem isSplitMalcev_def (B : P →ₗ[K] P →ₗ[K] P) (H : Submodule K P) : IsSplitMalcev B H =
    (LinearMap.IsMalcevBracket B ∧ IsMASA B H ∧ iSupIndep (splitPiece B H) ∧
      ⨆ i, splitPiece B H i = ⊤) := rfl

@[grind =] theorem isSplitMalcev_iff {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P} :
    IsSplitMalcev B H ↔
      LinearMap.IsMalcevBracket B ∧ IsMASA B H ∧ iSupIndep (splitPiece B H) ∧
        ⨆ i, splitPiece B H i = ⊤ :=
  Iff.rfl
end SplitMalcevDefs
section SplitMPJDefs
variable {K P : Type*} [Field K] [NonUnitalNonAssocCommRing P] [Module K P]
/-- `(P, *, B)` is a *split Malcev–Poisson–Jordan (MPJ) algebra* over `K` relative to `H` if `B` is
an MPJ bracket, `H` is an abelian MPJ subalgebra, `H` is a MASA of `(P, B)`, and `P` decomposes as
the internal direct sum `H ⊕ ⨁_{α ∈ Λ} P_α`. -/
@[expose] def IsSplitMPJ (B : P →ₗ[K] P →ₗ[K] P) (H : Submodule K P) : Prop :=
  LinearMap.IsMalcevPoissonJordan B ∧ IsAbelianSubmodule B H ∧ IsMASA B H ∧
    iSupIndep (splitPiece B H) ∧ ⨆ i, splitPiece B H i = ⊤

theorem isSplitMPJ_def (B : P →ₗ[K] P →ₗ[K] P) (H : Submodule K P) :
    IsSplitMPJ B H = (LinearMap.IsMalcevPoissonJordan B ∧ IsAbelianSubmodule B H ∧ IsMASA B H ∧
      iSupIndep (splitPiece B H) ∧ ⨆ i, splitPiece B H i = ⊤) := rfl
variable {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P}
@[grind =] theorem isSplitMPJ_iff :
    IsSplitMPJ B H ↔ LinearMap.IsMalcevPoissonJordan B ∧ IsAbelianSubmodule B H ∧ IsMASA B H ∧
      iSupIndep (splitPiece B H) ∧ ⨆ i, splitPiece B H i = ⊤ := Iff.rfl

theorem IsSplitMPJ.isMalcevPoissonJordan (h : IsSplitMPJ B H) :
    LinearMap.IsMalcevPoissonJordan B := h.1

theorem IsSplitMPJ.isAbelianSubmodule (h : IsSplitMPJ B H) : IsAbelianSubmodule B H := h.2.1

theorem IsSplitMPJ.isMASA (h : IsSplitMPJ B H) : IsMASA B H := h.2.2.1

theorem IsSplitMPJ.iSupIndep_splitPiece (h : IsSplitMPJ B H) : iSupIndep (splitPiece B H) :=
  h.2.2.2.1

theorem IsSplitMPJ.iSup_splitPiece_eq_top (h : IsSplitMPJ B H) : ⨆ i, splitPiece B H i = ⊤ :=
  h.2.2.2.2

theorem IsSplitMPJ.sup_iSup_rootSpace_eq_top (h : IsSplitMPJ B H) :
    H ⊔ (⨆ α : rootSystem B H, rootSpace B H α.1) = ⊤ :=
  (iSup_splitPiece B H).symm.trans h.iSup_splitPiece_eq_top

/-- Every split MPJ algebra has an underlying split Malcev structure `(P, B)`. -/
theorem IsSplitMPJ.isSplitMalcev (h : IsSplitMPJ B H) : IsSplitMalcev B H :=
  ⟨h.isMalcevPoissonJordan.isMalcevBracket, h.isMASA, h.iSupIndep_splitPiece,
    h.iSup_splitPiece_eq_top⟩

/-- Bridge from `IsSplitMPJ` to `DirectSum.IsInternal (splitPiece B H)`. -/
theorem IsSplitMPJ.isInternal_splitPiece [DecidableEq (Option (rootSystem B H))]
    (h : IsSplitMPJ B H) : DirectSum.IsInternal (splitPiece B H) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top h.iSupIndep_splitPiece
    h.iSup_splitPiece_eq_top

/-- Constructs `IsSplitMPJ B H` from `DirectSum.IsInternal (splitPiece B H)`. -/
theorem IsSplitMPJ.of_isInternal [DecidableEq (Option (rootSystem B H))]
    (hB : LinearMap.IsMalcevPoissonJordan B) (hH : IsAbelianSubmodule B H) (hMASA : IsMASA B H)
    (hint : DirectSum.IsInternal (splitPiece B H)) : IsSplitMPJ B H :=
  ⟨hB, hH, hMASA, hint.submodule_iSupIndep, hint.submodule_iSup_eq_top⟩
end SplitMPJDefs

/-! ### 2. Zero-root space identity, weight-space independence, and automatic MASA -/

section ZeroRootAndIndependence
variable {K P : Type*} [Field K] [AddCommGroup P] [Module K P]

private theorem finset_sum_mem_of_mem_rootSpace {B : P →ₗ[K] P →ₗ[K] P} {H W : Submodule K P}
    (hW : ∀ x ∈ H, ∀ w ∈ W, B x w ∈ W) {ι : Type*} {μ : ι → Module.Dual K H}
    (hμ : Function.Injective μ) {s : Finset ι} {v : ι → P}
    (hv : ∀ i ∈ s, v i ∈ rootSpace B H (μ i)) (hsum : ∑ i ∈ s, v i ∈ W) : ∀ i ∈ s, v i ∈ W := by
  classical
  induction s using Finset.cons_induction generalizing v with
  | empty => intro _ hi; exact False.elim (Finset.notMem_empty _ hi)
  | cons a t hat ih =>
    rw [Finset.sum_cons] at hsum
    have ht_mem : ∀ j ∈ t, v j ∈ W := fun j hjt ↦ by
      obtain ⟨h, hh⟩ : ∃ h : H, μ j h ≠ μ a h := by
        by_contra! hEq; exact hat (hμ (_root_.LinearMap.ext hEq) ▸ hjt)
      have hdiff_mem : B h (v a + ∑ i ∈ t, v i) - μ a h • (v a + ∑ i ∈ t, v i) ∈ W :=
        W.sub_mem (hW h.1 h.2 _ hsum) (W.smul_mem (μ a h) hsum)
      have hdiff_eq : B h (v a + ∑ i ∈ t, v i) - μ a h • (v a + ∑ i ∈ t, v i) =
          ∑ i ∈ t, (μ i h - μ a h) • v i := by
        rw [map_add, map_sum, smul_add, Finset.smul_sum,
          mem_rootSpace_iff.mp (hv a (Finset.mem_cons_self a t)) h, add_sub_add_comm, sub_self,
          zero_add, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i hit ↦ by
          rw [mem_rootSpace_iff.mp (hv i (Finset.mem_cons_of_mem hit)) h, sub_smul]
      rw [hdiff_eq] at hdiff_mem
      have hj_smul := ih (fun i hit ↦
        (rootSpace B H (μ i)).smul_mem _ (hv i (Finset.mem_cons_of_mem hit))) hdiff_mem j hjt
      simpa [inv_smul_smul₀ (sub_ne_zero.mpr hh)] using W.smul_mem (μ j h - μ a h)⁻¹ hj_smul
    have hva : v a ∈ W := by simpa using W.sub_mem hsum (W.sum_mem ht_mem)
    intro i hi; exact (Finset.mem_cons.mp hi).elim (fun h ↦ h ▸ hva) (ht_mem i)

/-- Root spaces `rootSpace B H (μ i)` for injective `μ : ι → Module.Dual K H` are independent. -/
theorem iSupIndep_rootSpace (B : P →ₗ[K] P →ₗ[K] P) (H : Submodule K P) {ι : Type*}
    {μ : ι → Module.Dual K H} (hμ : Function.Injective μ) :
    iSupIndep fun i ↦ rootSpace B H (μ i) := by
  rw [_root_.iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]; intro s v hv hsum i hi
  exact (Submodule.mem_bot K).mp <| finset_sum_mem_of_mem_rootSpace (W := ⊥)
    (fun _ _ _ hw ↦ by rw [(Submodule.mem_bot K).mp hw, map_zero]; exact Submodule.zero_mem ⊥)
    hμ hv (by rw [hsum]; exact Submodule.zero_mem ⊥) i hi

private def rootMap (B : P →ₗ[K] P →ₗ[K] P) (H : Submodule K P) :
    Option (rootSystem B H) → Module.Dual K H := Option.rec 0 Subtype.val

private theorem rootMap_injective (B : P →ₗ[K] P →ₗ[K] P) (H : Submodule K P) :
    Function.Injective (rootMap B H) := by
  intro i j hij; cases i <;> cases j
  · rfl
  · rename_i β; exact False.elim (β.2.1 hij.symm)
  · rename_i α; exact False.elim (α.2.1 hij)
  · exact congrArg some (Subtype.ext hij)

private theorem iSupIndep_rootSpace_rootMap (B : P →ₗ[K] P →ₗ[K] P) (H : Submodule K P) :
    iSupIndep fun i : Option (rootSystem B H) ↦ rootSpace B H (rootMap B H i) :=
  iSupIndep_rootSpace B H (rootMap_injective B H)

/-- Whenever `B` vanishes on `H × H`, `splitPiece B H` is automatically independent. -/
theorem iSupIndep_splitPiece {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P}
    (hH : ∀ x ∈ H, ∀ y ∈ H, B x y = 0) : iSupIndep (splitPiece B H) :=
  (iSupIndep_rootSpace_rootMap B H).mono (Option.rec (le_rootSpace_zero_of_lie_eq_zero hH)
    fun _ ↦ le_rfl)

/-- **Zero-root space identity**: if `B` vanishes on `H × H` and `H ⊔ ⨆ α : rootSystem B H, P_α`
spans `P`, then `rootSpace B H 0 = H`. -/
theorem rootSpace_zero_eq {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P}
    (hH : ∀ x ∈ H, ∀ y ∈ H, B x y = 0)
    (htop : H ⊔ (⨆ α : rootSystem B H, rootSpace B H α.1) = ⊤) : rootSpace B H 0 = H := by
  refine le_antisymm (fun v hv ↦ ?_) (le_rootSpace_zero_of_lie_eq_zero hH)
  obtain ⟨h, hh, u, hu, rfl⟩ := Submodule.mem_sup.mp (htop.symm ▸ Submodule.mem_top : v ∈ _)
  have hu0 : u ∈ rootSpace B H (rootMap B H none) := by
    simpa [rootMap, add_sub_cancel_left] using
      (rootSpace B H 0).sub_mem hv (le_rootSpace_zero_of_lie_eq_zero hH hh)
  have hle : (⨆ α : rootSystem B H, rootSpace B H α.1) ≤
      ⨆ (i : Option (rootSystem B H)) (_ : i ≠ none), rootSpace B H (rootMap B H i) :=
    iSup_le fun α ↦ le_iSup₂ (f := fun (i : Option (rootSystem B H)) (_ : i ≠ none) ↦
      rootSpace B H (rootMap B H i)) (some α) (Option.some_ne_none α)
  have hu_eq := Submodule.disjoint_def.mp (iSupIndep_rootSpace_rootMap B H none) u hu0 (hle hu)
  simpa [hu_eq] using hh

/-- **Automatic MASA property**: if `B` vanishes on `H × H` and `H ⊔ ⨆ α : rootSystem B H, P_α`
spans `P`, then `H` is automatically a maximal abelian subalgebra of `(P, B)`. -/
theorem isMASA_of_sup_iSup_eq_top {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P}
    (hH : ∀ x ∈ H, ∀ y ∈ H, B x y = 0)
    (htop : H ⊔ (⨆ α : rootSystem B H, rootSpace B H α.1) = ⊤) : IsMASA B H := by
  refine ⟨hH, fun S hS hHS ↦ le_antisymm ?_ hHS⟩
  rw [← rootSpace_zero_eq hH htop]
  exact fun s hs ↦ mem_rootSpace_zero_iff.mpr fun x hx ↦ hS x (hHS hx) s hs
end ZeroRootAndIndependence

section ZeroRootMPJ
variable {K P : Type*} [Field K] [NonUnitalNonAssocCommRing P] [Module K P]
  {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P}
/-- When `H` is MPJ-abelian and `H ⊔ ⨆ α : rootSystem B H, P_α = ⊤`, every abelian `MPJSubalgebra`
containing `H` equals `H`. -/
theorem eq_H_of_isAbelian_mpjSubalgebra (hH : IsAbelianSubmodule B H)
    (htop : H ⊔ (⨆ α : rootSystem B H, rootSpace B H α.1) = ⊤) {S : MPJSubalgebra K P B}
    (hS : S.IsAbelian) (hHS : H ≤ S.toSubmodule) : S.toSubmodule = H :=
  (isMASA_of_sup_iSup_eq_top (fun _ hx _ hy ↦ hH.lie_eq_zero hx hy) htop).eq_of_lie_eq_zero
    (fun _ hx _ hy ↦ hS.lie_eq_zero hx hy) hHS

/-- Constructs `IsSplitMPJ B H` from `PaperLib.LinearMap.IsMalcevPoissonJordan B`,
`IsAbelianSubmodule B H`, and `H ⊔ ⨆ α : rootSystem B H, rootSpace B H α.1 = ⊤`. -/
theorem IsSplitMPJ.of_sup_iSup_eq_top (hB : LinearMap.IsMalcevPoissonJordan B)
    (hH : IsAbelianSubmodule B H)
    (htop : H ⊔ (⨆ α : rootSystem B H, rootSpace B H α.1) = ⊤) : IsSplitMPJ B H :=
  have hH_lie : ∀ x ∈ H, ∀ y ∈ H, B x y = 0 := fun _ hx _ hy ↦ hH.lie_eq_zero hx hy
  ⟨hB, hH, isMASA_of_sup_iSup_eq_top hH_lie htop, MalcevPoissonJordan.iSupIndep_splitPiece hH_lie,
    (iSup_splitPiece B H).trans htop⟩

/-- In any split MPJ algebra, `rootSpace B H 0 = H`. -/
theorem IsSplitMPJ.rootSpace_zero_eq (h : IsSplitMPJ B H) : rootSpace B H 0 = H :=
  MalcevPoissonJordan.rootSpace_zero_eq h.isMASA.1 h.sup_iSup_rootSpace_eq_top

/-- Every `α : Module.Dual K H` in a split MPJ algebra satisfies `α = 0` (`P_0 = H`),
`α ∈ rootSystem B H`, or `rootSpace B H α = ⊥`. -/
theorem IsSplitMPJ.rootSpace_trichotomy (h : IsSplitMPJ B H) (α : Module.Dual K H) :
    (α = 0 ∧ rootSpace B H α = H) ∨ α ∈ rootSystem B H ∨ rootSpace B H α = ⊥ := by
  by_cases hα0 : α = 0
  · exact Or.inl ⟨hα0, hα0 ▸ h.rootSpace_zero_eq⟩
  · exact Or.inr <| (em (α ∈ rootSystem B H)).imp_right (rootSpace_eq_bot_of_notMem_rootSystem hα0)
end ZeroRootMPJ

/-! ### 3. Root multiplication laws for brackets and Jordan products -/

end MalcevPoissonJordan

namespace LinearMap
open MalcevPoissonJordan
/-- Characteristic-free Leibniz grading: `u ∈ P_α` and `v ∈ P_β` imply `u * v ∈ P_{α + β}`. -/
theorem IsLeibnizBracket.mul_mem_rootSpace {K P : Type*} [CommRing K]
    [NonUnitalNonAssocCommRing P] [Module K P] [IsScalarTower K P P] {B : P →ₗ[K] P →ₗ[K] P}
    (hB : IsLeibnizBracket B) {H : Submodule K P} {α β : Module.Dual K H} {u v : P}
    (hu : u ∈ rootSpace B H α) (hv : v ∈ rootSpace B H β) : u * v ∈ rootSpace B H (α + β) := by
  intro h
  calc B h (u * v) = B h u * v + u * B h v := hB h u v
    _ = (α h • u) * v + u * (β h • v) := by
        rw [mem_rootSpace_iff.mp hu h, mem_rootSpace_iff.mp hv h]
    _ = α h • (u * v) + β h • (u * v) := by
        rw [smul_mul_assoc, mul_comm u (β h • v), smul_mul_assoc, mul_comm v u]
    _ = (α + β) h • (u * v) := by rw [_root_.LinearMap.add_apply, add_smul]
end LinearMap

namespace MalcevPoissonJordan
section RootProducts

section SplitLeibnizProducts
variable {K P : Type*} [Field K] [NonUnitalNonAssocCommRing P] [Module K P] [IsScalarTower K P P]
  {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P}
/-- In a split MPJ algebra, `h ∈ H` and `v ∈ P_α` imply `h * v ∈ P_α`. -/
theorem IsSplitMPJ.mul_mem_rootSpace_of_mem_H (hsplit : IsSplitMPJ B H)
    {α : Module.Dual K H} {x v : P} (hx : x ∈ H) (hv : v ∈ rootSpace B H α) :
    x * v ∈ rootSpace B H α := by
  simpa only [zero_add] using hsplit.isMalcevPoissonJordan.isLeibnizBracket.mul_mem_rootSpace
    (le_rootSpace_zero_of_lie_eq_zero hsplit.isMASA.1 hx) hv

/-- If `u ∈ P_α` and `v ∈ P_β` satisfy `u * v ≠ 0` under a Leibniz bracket, then
`α + β ∈ rootSystem B H` or `α + β = 0`. -/
theorem add_mem_rootSystem_or_eq_zero_of_mul_ne_zero (hB : LinearMap.IsLeibnizBracket B)
    {α β : Module.Dual K H} {u v : P} (hu : u ∈ rootSpace B H α) (hv : v ∈ rootSpace B H β)
    (huv : u * v ≠ 0) : α + β ∈ rootSystem B H ∨ α + β = 0 := by
  by_cases h0 : α + β = 0
  · exact Or.inr h0
  · exact Or.inl ⟨h0, fun hbot ↦ huv ((Submodule.mem_bot K).mp (hbot ▸ hB.mul_mem_rootSpace hu hv))⟩
end SplitLeibnizProducts

private theorem dual_eq_zero_or_eq_zero {K P : Type*} [Field K] [AddCommGroup P] [Module K P]
    {H : Submodule K P} {φ₁ φ₂ : Module.Dual K H} (hφ : ∀ h : H, φ₁ h * φ₂ h = 0) :
    φ₁ = 0 ∨ φ₂ = 0 := by
  by_contra! hne
  obtain ⟨h₁, hh₁⟩ : ∃ h₁ : H, φ₁ h₁ ≠ 0 := by by_contra! h0; exact hne.1 (_root_.LinearMap.ext h0)
  obtain ⟨h₂, hh₂⟩ : ∃ h₂ : H, φ₂ h₂ ≠ 0 := by by_contra! h0; exact hne.2 (_root_.LinearMap.ext h0)
  have h₂₁ := (mul_eq_zero.mp (hφ h₁)).resolve_left hh₁
  have h₁₂ := (mul_eq_zero.mp (hφ h₂)).resolve_right hh₂
  have hsum := hφ (h₁ + h₂)
  rw [map_add, map_add, h₁₂, add_zero, h₂₁, zero_add] at hsum; exact mul_ne_zero hh₁ hh₂ hsum

section SagleWeightLaws
variable {K P : Type*} [Field K] [Invertible (2 : K)]
private theorem sagle_weight_eq [AddCommGroup P] [Module K P] {B : P →ₗ[K] P →ₗ[K] P}
    (hB : LinearMap.IsMalcevBracket B) {H : Submodule K P} (hH : ∀ x ∈ H, ∀ y ∈ H, B x y = 0)
    {α β : Module.Dual K H} {u v : P} (hu : u ∈ rootSpace B H α) (hv : v ∈ rootSpace B H β)
    (h k : H) : B k (B h (B u v)) - α k • B h (B u v) = ((α h + β h) * β k) • B u v := by
  have hs := hB.sagle_eq_zero (h : P) (k : P) u v
  have hlhs : B (B (h : P) u) (B (k : P) v) = (α h * β k) • B u v := by
    rw [mem_rootSpace_iff.mp hu h, mem_rootSpace_iff.mp hv k, _root_.LinearMap.map_smul₂,
      map_smul, smul_smul]
  have ht1 : B (B (B (h : P) k) u) v = 0 := by
    rw [hH h.1 h.2 k.1 k.2, map_zero, _root_.LinearMap.zero_apply, map_zero,
      _root_.LinearMap.zero_apply]
  have ht2 : B (B (B (k : P) u) v) h = -(α k • B h (B u v)) := by
    rw [mem_rootSpace_iff.mp hu k, _root_.LinearMap.map_smul₂, _root_.LinearMap.map_smul₂,
      hB.skew (B u v) h, smul_neg]
  have ht3 : B (B (B u v) h) k = B k (B h (B u v)) := by
    rw [hB.skew (B u v) h, map_neg, _root_.LinearMap.neg_apply, hB.skew (B h (B u v)) k, neg_neg]
  have ht4 : B (B (B v h) k) u = -((β h * β k) • B u v) := by
    rw [hB.skew v h, mem_rootSpace_iff.mp hv h, map_neg, _root_.LinearMap.neg_apply,
      _root_.LinearMap.map_smul₂, hB.skew v k, mem_rootSpace_iff.mp hv k, smul_neg, neg_neg,
      smul_smul, _root_.LinearMap.map_smul₂, hB.skew v u, smul_neg]
  rw [hlhs, ht1, ht2, ht3, ht4, zero_add] at hs
  have hlin : B k (B h (B u v)) - α k • B h (B u v) = (α h * β k + β h * β k) • B u v := by
    rw [add_smul, hs]; abel
  rw [hlin, add_mul]

variable [NonUnitalNonAssocCommRing P] [Module K P] {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P}
/-- **Distinct-root bracket grading**: in a split MPJ algebra with `2` invertible, if `α ≠ β`,
`u ∈ P_α`, and `v ∈ P_β`, then `B u v ∈ P_{α + β}`. -/
theorem IsSplitMPJ.bracket_mem_rootSpace_of_ne (hsplit : IsSplitMPJ B H) {α β : Module.Dual K H}
    (hαβ : α ≠ β) {u v : P} (hu : u ∈ rootSpace B H α) (hv : v ∈ rootSpace B H β) :
    B u v ∈ rootSpace B H (α + β) := by
  have hB := hsplit.isMalcevPoissonJordan.isMalcevBracket
  have hH : ∀ x ∈ H, ∀ y ∈ H, B x y = 0 :=
    fun _ hx _ hy ↦ hsplit.isAbelianSubmodule.lie_eq_zero hx hy
  obtain ⟨k, hk⟩ : ∃ k : H, β k ≠ α k := by
    by_contra! hEq; exact hαβ (_root_.LinearMap.ext fun x ↦ (hEq x).symm)
  intro h; have eq1 := sagle_weight_eq hB hH hu hv h k; have eq2 := sagle_weight_eq hB hH hv hu h k
  rw [hB.skew v u, map_neg, map_neg, smul_neg, smul_neg] at eq2
  have hsub := congrArg₂ (· + ·) eq1 eq2
  have hfactor : (β k - α k) • B h (B u v) = (β k - α k) • ((α h + β h) • B u v) := by
    have lhs_eq :
        B k (B h (B u v)) - α k • B h (B u v) + (-B k (B h (B u v)) - -(β k • B h (B u v))) =
          (β k - α k) • B h (B u v) := by rw [sub_smul]; abel
    have rhs_eq : ((α h + β h) * β k) • B u v + -(((β h + α h) * α k) • B u v) =
        (β k - α k) • ((α h + β h) • B u v) := by
      rw [smul_smul, ← sub_eq_add_neg, ← sub_smul]; exact congrArg (· • B u v) (by ring)
    rw [← lhs_eq, hsub, rhs_eq]
  simpa [_root_.LinearMap.add_apply, inv_smul_smul₀ (sub_ne_zero.mpr hk)] using
    congrArg ((β k - α k)⁻¹ • ·) hfactor

/-- If `α ≠ β` and `B u v ≠ 0` for `u ∈ P_α`, `v ∈ P_β` in a split MPJ algebra with `2` invertible,
then `α + β ∈ rootSystem B H` or `α + β = 0`. -/
theorem IsSplitMPJ.add_mem_rootSystem_or_eq_zero_of_bracket_ne_zero (hsplit : IsSplitMPJ B H)
    {α β : Module.Dual K H} (hαβ : α ≠ β) {u v : P} (hu : u ∈ rootSpace B H α)
    (hv : v ∈ rootSpace B H β) (huv : B u v ≠ 0) : α + β ∈ rootSystem B H ∨ α + β = 0 := by
  by_cases h0 : α + β = 0
  · exact Or.inr h0
  · exact Or.inl ⟨h0, fun hbot ↦ huv
      ((Submodule.mem_bot K).mp (hbot ▸ hsplit.bracket_mem_rootSpace_of_ne hαβ hu hv))⟩

/-- **Self-root bracket grading**: in a split MPJ algebra with `2` invertible, for any `α ∈ H*` and
`u, v ∈ P_α`, `B u v ∈ P_{2α} ⊔ P_{-α}` (where `(2 : K) • α = α + α`). -/
theorem IsSplitMPJ.bracket_mem_rootSpace_self (hsplit : IsSplitMPJ B H) {α : Module.Dual K H}
    {u v : P} (hu : u ∈ rootSpace B H α) (hv : v ∈ rootSpace B H α) :
    B u v ∈ rootSpace B H ((2 : K) • α) ⊔ rootSpace B H (-α) := by
  classical
  have hB := hsplit.isMalcevPoissonJordan.isMalcevBracket; have hH := hsplit.isMASA.1
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp
    (hsplit.iSup_splitPiece_eq_top.symm ▸ Submodule.mem_top : B u v ∈ _)
  have hf_root : ∀ i, f i ∈ rootSpace B H (rootMap B H i) :=
    Option.rec (le_rootSpace_zero_of_lie_eq_zero hH (hf none)) fun γ ↦ hf (some γ)
  have hquad : ∀ i ∈ f.support, ∀ h : H,
      ((rootMap B H i h - (2 : K) * α h) * (rootMap B H i h + α h)) • f i = 0 := by
    intro i hi h
    have hzero : B h (B h (B u v)) - α h • B h (B u v) - ((α h + α h) * α h) • B u v = 0 :=
      sub_eq_zero.mpr (sagle_weight_eq hB hH hu hv h h)
    rw [← hsum, Finsupp.sum] at hzero
    have hsum_quad : ∑ j ∈ f.support,
        ((rootMap B H j h - (2 : K) * α h) * (rootMap B H j h + α h)) • f j = 0 := by
      rw [← hzero, map_sum, map_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mem_rootSpace_iff.mp (hf_root j) h, map_smul, mem_rootSpace_iff.mp (hf_root j) h,
        smul_smul, smul_smul, ← sub_smul, ← sub_smul]
      exact congrArg (· • f j) (by ring)
    exact (_root_.iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
      (iSupIndep_rootSpace_rootMap B H) f.support _
      (fun j _ ↦ (rootSpace B H (rootMap B H j)).smul_mem _ (hf_root j)) hsum_quad i hi
  rw [← hsum, Finsupp.sum]; refine Submodule.sum_mem _ fun i hi ↦ ?_
  by_cases hfi : f i = 0
  · rw [hfi]; exact Submodule.zero_mem _
  · have hprod : ∀ h : H, (rootMap B H i - (2 : K) • α) h * (rootMap B H i + α) h = 0 := fun h ↦ by
      simpa [_root_.LinearMap.sub_apply, _root_.LinearMap.smul_apply,
        _root_.LinearMap.add_apply, smul_eq_mul] using
        (smul_eq_zero.mp (hquad i hi h)).resolve_right hfi
    exact (dual_eq_zero_or_eq_zero (P := P) hprod).elim
      (fun h2α ↦ Submodule.mem_sup_left (sub_eq_zero.mp h2α ▸ hf_root i))
      (fun hnegα ↦ Submodule.mem_sup_right (eq_neg_of_add_eq_zero_left hnegα ▸ hf_root i))

/-- For `α ∈ rootSystem B H` with `2` invertible, `u, v ∈ P_α` and `B u v ≠ 0` imply
`(2 : K) • α ∈ rootSystem B H` or `-α ∈ rootSystem B H`. -/
theorem IsSplitMPJ.two_smul_mem_or_neg_mem_rootSystem_of_bracket_ne_zero
    (hsplit : IsSplitMPJ B H) {α : Module.Dual K H} (hα : α ∈ rootSystem B H) {u v : P}
    (hu : u ∈ rootSpace B H α) (hv : v ∈ rootSpace B H α) (huv : B u v ≠ 0) :
    (2 : K) • α ∈ rootSystem B H ∨ -α ∈ rootSystem B H := by
  by_contra! hnot
  have hb1 := rootSpace_eq_bot_of_notMem_rootSystem
    (smul_ne_zero (Invertible.ne_zero (2 : K)) hα.1) hnot.1
  have hb2 := rootSpace_eq_bot_of_notMem_rootSystem (neg_ne_zero.mpr hα.1) hnot.2
  have hmem := hsplit.bracket_mem_rootSpace_self hu hv
  rw [hb1, hb2, bot_sup_eq] at hmem; exact huv ((Submodule.mem_bot K).mp hmem)
end SagleWeightLaws
end RootProducts

/-! ### 4. Jordan product collapse in split MPJ algebras -/

section JordanCollapse
variable {K P : Type*} [Field K] [Invertible (2 : K)] [NonUnitalNonAssocCommRing P] [Module K P]
  [IsScalarTower K P P] {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P}

/-- **Toral-root product vanishing (`H * P_α = 0`)**: in a split MPJ algebra with `2` invertible,
`x * v = 0` for all `x ∈ H`, `α ∈ rootSystem B H`, and `v ∈ rootSpace B H α`. -/
theorem IsSplitMPJ.mul_eq_zero_of_mem_H_of_mem_rootSpace (hsplit : IsSplitMPJ B H)
    {α : Module.Dual K H} (hα : α ∈ rootSystem B H) {x v : P} (hx : x ∈ H)
    (hv : v ∈ rootSpace B H α) : x * v = 0 := by
  have hB := hsplit.isMalcevPoissonJordan
  have hrel : ∀ h k : H, α h • ((k : P) * v) + α k • ((h : P) * v) = 0 := fun h k ↦ by
    have hleib := hB.leibniz_right v h k
    rw [hsplit.isAbelianSubmodule.mul_eq_zero h.2 k.2, map_zero, hB.skew v h, hB.skew v k,
      mem_rootSpace_iff.mp hv h, mem_rootSpace_iff.mp hv k, neg_mul, smul_mul_assoc,
      mul_comm (v : P) k, mul_comm (h : P) (-(α k • v)), neg_mul, smul_mul_assoc,
      mul_comm (v : P) h, ← neg_add] at hleib
    exact neg_eq_zero.mp hleib.symm
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : H, α h₀ ≠ 0 := by
    by_contra! h0; exact hα.1 (_root_.LinearMap.ext h0)
  have hh₀v : (h₀ : P) * v = 0 := by
    have hdiag := hrel h₀ h₀; rw [← add_smul, ← two_mul] at hdiag
    exact (smul_eq_zero.mp hdiag).resolve_left (mul_ne_zero (Invertible.ne_zero (2 : K)) hh₀)
  have hx_rel := hrel h₀ ⟨x, hx⟩; rw [hh₀v, smul_zero, add_zero] at hx_rel
  exact (smul_eq_zero.mp hx_rel).resolve_left hh₀

/-- **Toral-ambient product vanishing (`H * P = 0`)**: in a split MPJ algebra with `2` invertible,
`x * y = 0` for all `x ∈ H` and `y : P`. -/
theorem IsSplitMPJ.mul_eq_zero_of_mem_H (hsplit : IsSplitMPJ B H) {x : P} (hx : x ∈ H) (y : P) :
    x * y = 0 :=
  Submodule.iSup_induction (splitPiece B H) (motive := fun z ↦ x * z = 0)
    (hsplit.iSup_splitPiece_eq_top.symm ▸ Submodule.mem_top)
    (Option.rec (fun _ ↦ hsplit.isAbelianSubmodule.mul_eq_zero hx)
      fun α _ ↦ hsplit.mul_eq_zero_of_mem_H_of_mem_rootSpace α.2 hx)
    (mul_zero x) fun _ _ hz₁ hz₂ ↦ by rw [mul_add, hz₁, hz₂, add_zero]

/-- **Root-ambient product vanishing (`P_α * P = 0`)**: in a split MPJ algebra with `2` invertible,
`u * y = 0` for all `α ∈ rootSystem B H`, `u ∈ rootSpace B H α`, and `y : P`. -/
theorem IsSplitMPJ.mul_eq_zero_of_mem_rootSpace (hsplit : IsSplitMPJ B H) {α : Module.Dual K H}
    (hα : α ∈ rootSystem B H) {u : P} (hu : u ∈ rootSpace B H α) (y : P) : u * y = 0 := by
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : H, α h₀ ≠ 0 := by
    by_contra! h0; exact hα.1 (_root_.LinearMap.ext h0)
  have hB := hsplit.isMalcevPoissonJordan
  have hleib := hB.leibniz_right u h₀ y
  rw [hsplit.mul_eq_zero_of_mem_H h₀.2 y, map_zero, hsplit.mul_eq_zero_of_mem_H h₀.2 (B u y),
    add_zero, hB.skew u h₀, mem_rootSpace_iff.mp hu h₀, neg_mul, smul_mul_assoc] at hleib
  exact (smul_eq_zero.mp (neg_eq_zero.mp hleib.symm)).resolve_left hh₀

/-- **Jordan Product Collapse Theorem**: over any field `K` with `2` invertible, the Jordan
multiplication of any split MPJ algebra vanishes identically (`x * y = 0` for all `x, y : P`). -/
theorem IsSplitMPJ.mul_eq_zero (hsplit : IsSplitMPJ B H) (x y : P) : x * y = 0 :=
  Submodule.iSup_induction (splitPiece B H) (motive := fun z ↦ z * y = 0)
    (hsplit.iSup_splitPiece_eq_top.symm ▸ Submodule.mem_top)
    (Option.rec (fun _ hz ↦ hsplit.mul_eq_zero_of_mem_H hz y)
      fun α _ hz ↦ hsplit.mul_eq_zero_of_mem_rootSpace α.2 hz y)
    (zero_mul y) fun _ _ hz₁ hz₂ ↦ by rw [add_mul, hz₁, hz₂, add_zero]

/-- Over any field `K` with `2` invertible, no split MPJ algebra is MPJ-simple (`¬ IsSimple B`). -/
theorem IsSplitMPJ.not_isSimple (hsplit : IsSplitMPJ B H) : ¬ IsSimple B := by
  rintro ⟨-, ⟨x, y, hxy⟩, -⟩; exact hxy (hsplit.mul_eq_zero x y)

/-- Because `x * y = 0` identically on a split MPJ algebra with `2` invertible, `IsMalcevSimple B`
coincides with Malcev simplicity of `(P, B)`. -/
theorem IsSplitMPJ.isMalcevSimple_iff_forall_submodule (hsplit : IsSplitMPJ B H) :
    IsMalcevSimple B ↔ (∃ x y : P, B x y ≠ 0) ∧
      ∀ I : Submodule K P, (∀ x ∈ I, ∀ y : P, B x y ∈ I) → I = ⊥ ∨ I = ⊤ := by
  refine and_congr_right fun _ ↦ ⟨fun hI I hlie ↦ ?_, fun hI I ↦ ?_⟩
  · let J : MPJIdeal K P B :=
      ⟨I, fun hx ↦ hlie _ hx _, fun _ ↦ by rw [hsplit.mul_eq_zero]; exact I.zero_mem⟩
    exact (hI J).imp (congrArg MPJIdeal.toSubmodule) (congrArg MPJIdeal.toSubmodule)
  · exact (hI I.toSubmodule fun _ hx _ ↦ I.lie_mem_left hx).imp
      (fun h ↦ MPJIdeal.toSubmodule_injective h) (fun h ↦ MPJIdeal.toSubmodule_injective h)
end JordanCollapse

/-! ### 5. Sharpness of `Invertible (2 : K)` and of `H * H = 0` -/

section SharpnessWitnesses
private theorem twoDim_splitMalcev {K P : Type*} [Field K] [AddCommGroup P] [Module K P]
    (e : P ≃ₗ[K] K × K) (B : P →ₗ[K] P →ₗ[K] P)
    (hB : ∀ x y, e (B x y) = (0, (e x).1 * (e y).2 - (e x).2 * (e y).1))
    (H : Submodule K P) (hH : ∀ x, x ∈ H ↔ (e x).2 = 0) :
    IsSplitMalcev B H ∧ ∃ α₀ ∈ rootSystem B H, H ⊔ rootSpace B H α₀ = ⊤ ∧
      e.symm (1, 0) ∈ H ∧ e.symm (0, 1) ∈ rootSpace B H α₀ := by
  have hmal : LinearMap.IsMalcevBracket B := by
    refine ⟨fun x ↦ e.injective (by rw [hB, map_zero]; exact Prod.ext rfl (by simp; ring)),
      fun x y z ↦ ?_⟩
    have hJ : ∀ a b c : P, LinearMap.malcevJacobian B a b c = 0 := fun a b c ↦ e.injective <| by
      rw [LinearMap.malcevJacobian_apply, map_add, map_add, map_zero, hB, hB, hB, hB, hB, hB]
      exact Prod.ext (by simp) (by simp; ring)
    rw [hJ, hJ, map_zero, _root_.LinearMap.zero_apply]
  have hH_lie : ∀ x ∈ H, ∀ y ∈ H, B x y = 0 := fun x hx y hy ↦ e.injective <| by
    rw [hB, map_zero, (hH x).mp hx, (hH y).mp hy]; simp
  let α₀ : Module.Dual K H := ((_root_.LinearMap.fst K K K).comp e.toLinearMap).comp H.subtype
  have heH : e.symm (1, 0) ∈ H := (hH _).mpr (by simp)
  have heV_ne : e.symm ((0 : K), (1 : K)) ≠ 0 := fun h0 ↦
    one_ne_zero (α := K) (by simpa using congrArg (fun p ↦ (e p).2) h0)
  have heV_root : e.symm (0, 1) ∈ rootSpace B H α₀ := by
    rintro ⟨h, hh⟩; refine e.injective ?_
    rw [hB, map_smul, e.apply_symm_apply, (hH h).mp hh]
    exact Prod.ext (by simp [α₀]) (by simp [α₀])
  have hα₀_mem : α₀ ∈ rootSystem B H :=
    ⟨fun h0 ↦ one_ne_zero (α := K)
        (by simpa [α₀] using _root_.LinearMap.congr_fun h0 ⟨e.symm (1, 0), heH⟩),
      fun hbot ↦ heV_ne ((Submodule.mem_bot K).mp (hbot ▸ heV_root))⟩
  have hsup_α₀ : H ⊔ rootSpace B H α₀ = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hx_eq : x = e.symm ((e x).1, 0) + (e x).2 • e.symm (0, 1) := e.injective (by simp)
    rw [hx_eq]; exact Submodule.add_mem_sup ((hH _).mpr (by simp))
      ((rootSpace B H α₀).smul_mem (e x).2 heV_root)
  have htop : H ⊔ (⨆ α : rootSystem B H, rootSpace B H α.1) = ⊤ := by
    rw [eq_top_iff, ← hsup_α₀]
    exact sup_le_sup_left (le_iSup (fun α : rootSystem B H ↦ rootSpace B H α.1) ⟨α₀, hα₀_mem⟩) _
  exact ⟨⟨hmal, isMASA_of_sup_iSup_eq_top hH_lie htop, iSupIndep_splitPiece hH_lie,
    (iSup_splitPiece B H).trans htop⟩, α₀, hα₀_mem, hsup_α₀, heH, heV_root⟩

/-- Two-dimensional algebra `𝔽₂ h ⊕ 𝔽₂ v` over `ZMod 2` witnessing sharpness of
`Invertible (2 : K)` in `IsSplitMPJ.mul_eq_zero`. -/
@[expose] def CharTwoSplitWitness : Type := ZMod 2 × ZMod 2
namespace CharTwoSplitWitness
/-- Wraps a coordinate pair into `CharTwoSplitWitness`. -/
@[expose] def of (x : ZMod 2 × ZMod 2) : CharTwoSplitWitness := x

/-- Unwraps `CharTwoSplitWitness` to its coordinate pair `(h, v)`. -/
@[expose] def val (x : CharTwoSplitWitness) : ZMod 2 × ZMod 2 := x

@[simp, grind =] theorem val_of (x : ZMod 2 × ZMod 2) : (of x).val = x := rfl

@[ext] theorem ext {x y : CharTwoSplitWitness} (h : x.val = y.val) : x = y := h

/-- Default `Inhabited` instance on `CharTwoSplitWitness`. -/
instance instInhabited : Inhabited CharTwoSplitWitness := ⟨of (0, 0)⟩

/-- Underlying `AddCommGroup` structure on `CharTwoSplitWitness`. -/
instance instAddCommGroup : AddCommGroup CharTwoSplitWitness :=
  inferInstanceAs (AddCommGroup (ZMod 2 × ZMod 2))

/-- Underlying `Module (ZMod 2)` structure on `CharTwoSplitWitness`. -/
instance instModule : Module (ZMod 2) CharTwoSplitWitness :=
  inferInstanceAs (Module (ZMod 2) (ZMod 2 × ZMod 2))

@[simp, grind =] theorem zero_val : (0 : CharTwoSplitWitness).val = 0 := rfl

@[simp, grind =] theorem add_val (x y : CharTwoSplitWitness) : (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem smul_val (r : ZMod 2) (x : CharTwoSplitWitness) :
    (r • x).val = r • x.val := rfl

/-- Multiplication `x * y = of (0, x.val.1 * y.val.2 + x.val.2 * y.val.1)`. -/
instance instMul : Mul CharTwoSplitWitness :=
  ⟨fun x y ↦ of (0, x.val.1 * y.val.2 + x.val.2 * y.val.1)⟩

@[simp, grind =] theorem mul_val (x y : CharTwoSplitWitness) :
    (x * y).val = (0, x.val.1 * y.val.2 + x.val.2 * y.val.1) := rfl

/-- Commutative non-unital non-associative ring structure on `CharTwoSplitWitness`. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing CharTwoSplitWitness where
  left_distrib _ _ _ := ext <| Prod.ext (by simp) (by simp; ring)
  right_distrib _ _ _ := ext <| Prod.ext (by simp) (by simp; ring)
  zero_mul _ := ext <| Prod.ext (by simp) (by simp)
  mul_zero _ := ext <| Prod.ext (by simp) (by simp)
  mul_comm _ _ := ext <| Prod.ext (by simp) (by simp; ring)

/-- `IsScalarTower` instance on `CharTwoSplitWitness` over `ZMod 2`. -/
instance instIsScalarTower : IsScalarTower (ZMod 2) CharTwoSplitWitness CharTwoSplitWitness :=
  ⟨fun _ _ _ ↦ ext <| Prod.ext (by simp) (by simp; ring)⟩

/-- `SMulCommClass` instance on `CharTwoSplitWitness` over `ZMod 2`. -/
instance instSMulCommClass : SMulCommClass (ZMod 2) CharTwoSplitWitness CharTwoSplitWitness :=
  ⟨fun _ _ _ ↦ ext <| Prod.ext (by simp) (by simp; ring)⟩

@[simp] theorem mul_self (x : CharTwoSplitWitness) : x * x = 0 :=
  have h2 : (2 : ZMod 2) = 0 := rfl
  ext <| Prod.ext rfl (by calc x.val.1 * x.val.2 + x.val.2 * x.val.1
      = (2 : ZMod 2) * (x.val.1 * x.val.2) := by ring
    _ = 0 := by rw [h2, zero_mul])

/-- Because `x * x = 0`, `CharTwoSplitWitness` is a commutative Jordan `ZMod 2`-algebra. -/
instance instIsCommJordan : IsCommJordan CharTwoSplitWitness := ⟨fun _ _ ↦ by simp⟩
end CharTwoSplitWitness

/-- `ZMod 2`-bilinear Lie bracket `of (0, x.val.1 * y.val.2 - x.val.2 * y.val.1)`. -/
def charTwoSplitBracket :
    CharTwoSplitWitness →ₗ[ZMod 2] CharTwoSplitWitness →ₗ[ZMod 2] CharTwoSplitWitness :=
  _root_.LinearMap.mk₂ (ZMod 2) (fun x y ↦ .of (0, x.val.1 * y.val.2 - x.val.2 * y.val.1))
    (fun _ _ _ ↦ CharTwoSplitWitness.ext <| Prod.ext (by simp) (by simp; ring))
    (fun _ _ _ ↦ CharTwoSplitWitness.ext <| Prod.ext (by simp) (by simp; ring))
    (fun _ _ _ ↦ CharTwoSplitWitness.ext <| Prod.ext (by simp) (by simp; ring))
    fun _ _ _ ↦ CharTwoSplitWitness.ext <| Prod.ext (by simp) (by simp; ring)

theorem charTwoSplitBracket_def (x y : CharTwoSplitWitness) :
    charTwoSplitBracket x y = .of (0, x.val.1 * y.val.2 - x.val.2 * y.val.1) := by rfl

@[simp, grind =] theorem val_charTwoSplitBracket (x y : CharTwoSplitWitness) :
    (charTwoSplitBracket x y).val = (0, x.val.1 * y.val.2 - x.val.2 * y.val.1) := by rfl

/-- One-dimensional toral submodule `H = 𝔽₂ h = {x | x.val.2 = 0}` of `CharTwoSplitWitness`. -/
def charTwoSplitH : Submodule (ZMod 2) CharTwoSplitWitness where
  carrier := {x | x.val.2 = 0}
  add_mem' {a b} (ha : a.val.2 = 0) (hb : b.val.2 = 0) := by change (a + b).val.2 = 0; simp [ha, hb]
  zero_mem' := rfl
  smul_mem' r {a} (ha : a.val.2 = 0) := by change (r • a).val.2 = 0; simp [ha]

theorem charTwoSplitH_def : (charTwoSplitH : Set CharTwoSplitWitness) = {x | x.val.2 = 0} := by rfl

@[simp, grind =] theorem mem_charTwoSplitH_iff {x : CharTwoSplitWitness} :
    x ∈ charTwoSplitH ↔ x.val.2 = 0 := by rfl

/-- **Sharpness of `Invertible (2 : K)`**: over `ZMod 2`, `(CharTwoSplitWitness,
charTwoSplitBracket, charTwoSplitH)` is a split MPJ algebra with non-associative commutative Jordan
multiplication satisfying `H * P_α ≠ 0` and `P * P ≠ 0`. -/
theorem charTwoSplitMulNeZero :
    IsSplitMPJ charTwoSplitBracket charTwoSplitH ∧
      (∃ h ∈ charTwoSplitH, ∃ α ∈ rootSystem charTwoSplitBracket charTwoSplitH,
        ∃ v ∈ rootSpace charTwoSplitBracket charTwoSplitH α, h * v ≠ 0) ∧
      (∃ x y : CharTwoSplitWitness, x * y ≠ 0) ∧
      (∃ x y z : CharTwoSplitWitness, (x * y) * z ≠ x * (y * z)) := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  let e : CharTwoSplitWitness ≃ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
    { toFun := CharTwoSplitWitness.val, invFun := CharTwoSplitWitness.of
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  obtain ⟨⟨hmal, hMASA, hindep, htop⟩, α₀, hα₀, -, heH, heV⟩ :=
    twoDim_splitMalcev e charTwoSplitBracket (fun _ _ ↦ rfl) charTwoSplitH fun _ ↦ Iff.rfl
  have hleib : LinearMap.IsLeibnizBracket charTwoSplitBracket := fun x y z ↦
    CharTwoSplitWitness.ext <| Prod.ext (by simp) (by
      simp only [val_charTwoSplitBracket, CharTwoSplitWitness.mul_val, mul_zero, sub_zero,
        CharTwoSplitWitness.add_val, zero_mul, zero_add, add_zero, Prod.mk_add_mk]
      calc x.val.1 * (y.val.1 * z.val.2 + y.val.2 * z.val.1)
          = (x.val.1 * y.val.2 - x.val.2 * y.val.1) * z.val.1 +
              y.val.1 * (x.val.1 * z.val.2 - x.val.2 * z.val.1) +
              (2 : ZMod 2) * (x.val.2 * y.val.1 * z.val.1) := by ring
        _ = (x.val.1 * y.val.2 - x.val.2 * y.val.1) * z.val.1 +
              y.val.1 * (x.val.1 * z.val.2 - x.val.2 * z.val.1) := by rw [h2, zero_mul, add_zero])
  have hab : IsAbelianSubmodule charTwoSplitBracket charTwoSplitH := fun x hx y hy ↦
    ⟨hMASA.1 x hx y hy, CharTwoSplitWitness.ext <| Prod.ext rfl
      (by rw [mem_charTwoSplitH_iff] at hx hy; simp [hx, hy])⟩
  have he_symm (p : ZMod 2 × ZMod 2) : (e.symm p).val = p := rfl
  have hprod_ne : e.symm (1, 0) * e.symm (0, 1) ≠ 0 := fun h0 ↦
    one_ne_zero (α := ZMod 2) (by simpa [he_symm] using congrArg (fun p ↦ p.val.2) h0)
  have hassoc_ne : (e.symm (1, 0) * e.symm (1, 0)) * e.symm (0, 1) ≠
      e.symm (1, 0) * (e.symm (1, 0) * e.symm (0, 1)) := fun h0 ↦ by
    have hv := congrArg (fun p ↦ p.val.2) h0; simp [he_symm] at hv
  exact ⟨⟨⟨hmal, hleib⟩, hab, hMASA, hindep, htop⟩,
    ⟨_, heH, α₀, hα₀, _, heV, hprod_ne⟩, ⟨_, _, hprod_ne⟩, ⟨_, _, _, hassoc_ne⟩⟩

/-- Two-dimensional Peirce-type algebra `K h ⊕ K v` (`h * h = h`, `h * v = 2⁻¹ • v`, `v * v = 0`,
`[h, v] = v`) witnessing sharpness of `H * H = 0` in `IsSplitMPJ.mul_eq_zero`. -/
@[expose] def NonAbelianHProd (K : Type*) : Type _ := K × K

namespace NonAbelianHProd
variable {K : Type*}
/-- Wraps a coordinate pair into `NonAbelianHProd K`. -/
@[expose] def of (x : K × K) : NonAbelianHProd K := x

/-- Unwraps `NonAbelianHProd K` to its coordinate pair `(h, v)`. -/
@[expose] def val (x : NonAbelianHProd K) : K × K := x

@[simp, grind =] theorem val_of (x : K × K) : (of x).val = x := rfl

@[ext] theorem ext {x y : NonAbelianHProd K} (h : x.val = y.val) : x = y := h

/-- Default `Inhabited` instance on `NonAbelianHProd K`. -/
instance instInhabited [Zero K] : Inhabited (NonAbelianHProd K) := ⟨of (0, 0)⟩

section Field
variable [Field K]
/-- Underlying `AddCommGroup` structure on `NonAbelianHProd K`. -/
instance instAddCommGroup : AddCommGroup (NonAbelianHProd K) :=
  inferInstanceAs (AddCommGroup (K × K))

/-- Underlying `Module K` structure on `NonAbelianHProd K`. -/
instance instModule : Module K (NonAbelianHProd K) := inferInstanceAs (Module K (K × K))

@[simp, grind =] theorem zero_val : (0 : NonAbelianHProd K).val = 0 := rfl

@[simp, grind =] theorem add_val (x y : NonAbelianHProd K) : (x + y).val = x.val + y.val := rfl

@[simp, grind =] theorem smul_val (r : K) (x : NonAbelianHProd K) : (r • x).val = r • x.val := rfl

/-- Peirce-type commutative product `of (x.val.1 * y.val.1, 2⁻¹ * (x.val.1 * y.val.2 + ...))`. -/
instance instMul : Mul (NonAbelianHProd K) :=
  ⟨fun x y ↦ of (x.val.1 * y.val.1, (2 : K)⁻¹ * (x.val.1 * y.val.2 + x.val.2 * y.val.1))⟩

@[simp, grind =] theorem mul_val (x y : NonAbelianHProd K) :
    (x * y).val = (x.val.1 * y.val.1, (2 : K)⁻¹ * (x.val.1 * y.val.2 + x.val.2 * y.val.1)) := rfl

/-- Commutative non-unital non-associative ring structure on `NonAbelianHProd K`. -/
instance instNonUnitalNonAssocCommRing : NonUnitalNonAssocCommRing (NonAbelianHProd K) where
  left_distrib _ _ _ := ext <| Prod.ext (by simp only [mul_val, add_val, Prod.fst_add]; ring)
    (by simp only [mul_val, add_val, Prod.fst_add, Prod.snd_add]; ring)
  right_distrib _ _ _ := ext <| Prod.ext (by simp only [mul_val, add_val, Prod.fst_add]; ring)
    (by simp only [mul_val, add_val, Prod.fst_add, Prod.snd_add]; ring)
  zero_mul _ := ext <| Prod.ext (by simp only [mul_val, zero_val, Prod.fst_zero]; ring)
    (by simp only [mul_val, zero_val, Prod.fst_zero, Prod.snd_zero]; ring)
  mul_zero _ := ext <| Prod.ext (by simp only [mul_val, zero_val, Prod.fst_zero]; ring)
    (by simp only [mul_val, zero_val, Prod.fst_zero, Prod.snd_zero]; ring)
  mul_comm _ _ := ext <| Prod.ext (by simp only [mul_val]; ring) (by simp only [mul_val]; ring)

/-- `IsScalarTower K (NonAbelianHProd K) (NonAbelianHProd K)` instance. -/
instance instIsScalarTower : IsScalarTower K (NonAbelianHProd K) (NonAbelianHProd K) := ⟨fun r x y ↦
  by change (r • x) * y = r • (x * y); exact ext <| Prod.ext
      (by simp only [mul_val, smul_val, Prod.smul_fst, smul_eq_mul]; ring)
      (by simp only [mul_val, smul_val, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)⟩

/-- `SMulCommClass K (NonAbelianHProd K) (NonAbelianHProd K)` instance. -/
instance instSMulCommClass : SMulCommClass K (NonAbelianHProd K) (NonAbelianHProd K) := ⟨fun r x y ↦
  by change r • (x * y) = x * (r • y); exact ext <| Prod.ext
      (by simp only [mul_val, smul_val, Prod.smul_fst, smul_eq_mul]; ring)
      (by simp only [mul_val, smul_val, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)⟩

/-- Whenever `2` is invertible in `K`, `NonAbelianHProd K` is a commutative Jordan `K`-algebra. -/
instance instIsCommJordan [Invertible (2 : K)] : IsCommJordan (NonAbelianHProd K) where
  lmul_comm_rmul_rmul x y := have h2 : (2 : K) ≠ 0 := Invertible.ne_zero (2 : K)
    ext <| Prod.ext (by simp only [mul_val]; ring) (by simp only [mul_val]; field_simp; ring)
end Field
end NonAbelianHProd

/-- `K`-bilinear Lie bracket `of (0, x.val.1 * y.val.2 - x.val.2 * y.val.1)`. -/
def nonAbelianHBracket (K : Type*) [Field K] :
    NonAbelianHProd K →ₗ[K] NonAbelianHProd K →ₗ[K] NonAbelianHProd K :=
  _root_.LinearMap.mk₂ K (fun x y ↦ .of (0, x.val.1 * y.val.2 - x.val.2 * y.val.1))
    (fun _ _ _ ↦ NonAbelianHProd.ext <| Prod.ext (by simp) (by simp; ring))
    (fun _ _ _ ↦ NonAbelianHProd.ext <| Prod.ext (by simp) (by simp; ring))
    (fun _ _ _ ↦ NonAbelianHProd.ext <| Prod.ext (by simp) (by simp; ring))
    fun _ _ _ ↦ NonAbelianHProd.ext <| Prod.ext (by simp) (by simp; ring)

theorem nonAbelianHBracket_def (K : Type*) [Field K] (x y : NonAbelianHProd K) :
    nonAbelianHBracket K x y = .of (0, x.val.1 * y.val.2 - x.val.2 * y.val.1) := by rfl

@[simp, grind =] theorem val_nonAbelianHBracket (K : Type*) [Field K] (x y : NonAbelianHProd K) :
    (nonAbelianHBracket K x y).val = (0, x.val.1 * y.val.2 - x.val.2 * y.val.1) := by rfl

/-- One-dimensional toral submodule `H = K h = {x | x.val.2 = 0}` of `NonAbelianHProd K`. -/
def nonAbelianHSubmodule (K : Type*) [Field K] : Submodule K (NonAbelianHProd K) where
  carrier := {x | x.val.2 = 0}
  add_mem' {a b} (ha : a.val.2 = 0) (hb : b.val.2 = 0) := by change (a + b).val.2 = 0; simp [ha, hb]
  zero_mem' := rfl
  smul_mem' r {a} (ha : a.val.2 = 0) := by change (r • a).val.2 = 0; simp [ha]

theorem nonAbelianHSubmodule_def (K : Type*) [Field K] :
    (nonAbelianHSubmodule K : Set (NonAbelianHProd K)) = {x | x.val.2 = 0} := by rfl

@[simp, grind =] theorem mem_nonAbelianHSubmodule_iff {K : Type*} [Field K]
    {x : NonAbelianHProd K} : x ∈ nonAbelianHSubmodule K ↔ x.val.2 = 0 := by rfl

/-- **Sharpness of `H * H = 0`**: over `ℚ` (characteristic `0`), `(NonAbelianHProd ℚ,
nonAbelianHBracket ℚ)` is a non-associative commutative Jordan MPJ algebra whose toral subalgebra
`H = nonAbelianHSubmodule ℚ` is a MASA giving a split Malcev decomposition `P = H ⊕ P_α`, yet
`∃ h ∈ H, h * h ≠ 0`, `∃ h ∈ H, ∃ v ∈ P_α, h * v ≠ 0`, and `∃ x y, x * y ≠ 0`. -/
theorem nonAbelianMulSplitWitness :
    let B := nonAbelianHBracket ℚ
    let H := nonAbelianHSubmodule ℚ
    LinearMap.IsMalcevPoissonJordan B ∧ IsSplitMalcev B H ∧
      (∃ α ∈ rootSystem B H, H ⊔ rootSpace B H α = ⊤ ∧
        ∃ h ∈ H, ∃ v ∈ rootSpace B H α, h * v ≠ 0) ∧
      (∃ h ∈ H, h * h ≠ 0) ∧ (∃ x y : NonAbelianHProd ℚ, x * y ≠ 0) ∧
      (∃ x y z : NonAbelianHProd ℚ, (x * y) * z ≠ x * (y * z)) := by
  let e : NonAbelianHProd ℚ ≃ₗ[ℚ] ℚ × ℚ :=
    { toFun := NonAbelianHProd.val, invFun := NonAbelianHProd.of
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  obtain ⟨hsplit, α₀, hα₀, hsup_α₀, heH, heV⟩ :=
    twoDim_splitMalcev e (nonAbelianHBracket ℚ) (fun _ _ ↦ rfl) (nonAbelianHSubmodule ℚ)
      fun _ ↦ Iff.rfl
  have hleib : LinearMap.IsLeibnizBracket (nonAbelianHBracket ℚ) := fun x y z ↦
    NonAbelianHProd.ext <| Prod.ext (by simp)
      (by simp only [val_nonAbelianHBracket, NonAbelianHProd.mul_val, NonAbelianHProd.add_val,
        Prod.snd_add]; ring)
  have he_symm (p : ℚ × ℚ) : (e.symm p).val = p := rfl
  have heHV_ne : e.symm (1, 0) * e.symm (0, 1) ≠ 0 := fun h0 ↦
    (by norm_num [he_symm] : ¬ ((e.symm (1, 0) * e.symm (0, 1)).val.2 = 0))
      (congrArg (fun p ↦ p.val.2) h0)
  have heHH_ne : e.symm (1, 0) * e.symm (1, 0) ≠ 0 := fun h0 ↦
    (by norm_num [he_symm] : ¬ ((e.symm (1, 0) * e.symm (1, 0)).val.1 = 0))
      (congrArg (fun p ↦ p.val.1) h0)
  have hassoc_ne : (e.symm (1, 0) * e.symm (1, 0)) * e.symm (0, 1) ≠
      e.symm (1, 0) * (e.symm (1, 0) * e.symm (0, 1)) := fun h0 ↦ by
    have hv := congrArg (fun p ↦ p.val.2) h0; norm_num [he_symm] at hv
  exact ⟨⟨hsplit.1, hleib⟩, hsplit, ⟨α₀, hα₀, hsup_α₀, _, heH, _, heV, heHV_ne⟩,
    ⟨_, heH, heHH_ne⟩, ⟨_, _, heHV_ne⟩, ⟨_, _, _, hassoc_ne⟩⟩
end SharpnessWitnesses

/-! ### 6. Weight-space decomposition of ideals and vanishing of toral ideals -/

section IdealWeightDecomp
section AdInvariant
variable {K P : Type*} [Field K] [AddCommGroup P] [Module K P] {B : P →ₗ[K] P →ₗ[K] P}
  {H : Submodule K P}
/-- Intersecting `W` with `splitPiece B H` preserves `iSupIndep` when `B` vanishes on `H × H`. -/
theorem iSupIndep_inf_splitPiece (hH : ∀ x ∈ H, ∀ y ∈ H, B x y = 0) (W : Submodule K P) :
    iSupIndep fun i ↦ W ⊓ splitPiece B H i :=
  (iSupIndep_splitPiece hH).mono fun _ ↦ inf_le_right

/-- **Weight-space decomposition of `ad_H`-invariant subspaces**: if `B` vanishes on `H × H`,
`H ⊔ ⨆ α : rootSystem B H, P_α = ⊤`, and `W ≤ P` satisfies `∀ x ∈ H, ∀ w ∈ W, B x w ∈ W`, then
`W = (W ⊓ H) ⊔ ⨆ α : rootSystem B H, (W ⊓ rootSpace B H α.1)`. -/
theorem adInvariant_eq_sup_iSup_inter_rootSpace (hH : ∀ x ∈ H, ∀ y ∈ H, B x y = 0)
    (htop : H ⊔ (⨆ α : rootSystem B H, rootSpace B H α.1) = ⊤) {W : Submodule K P}
    (hW : ∀ x ∈ H, ∀ w ∈ W, B x w ∈ W) :
    W = (W ⊓ H) ⊔ ⨆ α : rootSystem B H, W ⊓ rootSpace B H α.1 := by
  classical
  refine le_antisymm (fun w hw ↦ ?_) (sup_le inf_le_left (iSup_le fun _ ↦ inf_le_left))
  have hw_top : w ∈ ⨆ i : Option (rootSystem B H), splitPiece B H i := by
    rw [iSup_splitPiece, htop]; trivial
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hw_top
  have hf_root : ∀ i ∈ f.support, f i ∈ rootSpace B H (rootMap B H i) :=
    Option.rec (fun _ ↦ le_rootSpace_zero_of_lie_eq_zero hH (hf none)) fun α _ ↦ hf (some α)
  have hfW : ∀ i ∈ f.support, f i ∈ W :=
    finset_sum_mem_of_mem_rootSpace hW (rootMap_injective B H) hf_root
      (by simpa [Finsupp.sum] using hw)
  rw [Finsupp.sum]
  exact Submodule.sum_mem _ <| Option.rec (fun hi ↦ Submodule.mem_sup_left ⟨hfW none hi, hf none⟩)
    fun α hi ↦ Submodule.mem_sup_right
      (Submodule.mem_iSup_of_mem α ⟨hfW (some α) hi, hf (some α)⟩)
end AdInvariant
section SplitIdeals
variable {K P : Type*} [Field K] [NonUnitalNonAssocCommRing P] [Module K P]
  {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P}
/-- In a split MPJ algebra, `I.toSubmodule ⊓ splitPiece B H i` is independent (`iSupIndep`). -/
theorem IsSplitMPJ.iSupIndep_ideal_inf_splitPiece (hsplit : IsSplitMPJ B H) (I : MPJIdeal K P B) :
    iSupIndep fun i ↦ I.toSubmodule ⊓ splitPiece B H i :=
  iSupIndep_inf_splitPiece hsplit.isMASA.1 I.toSubmodule

/-- **Weight-space decomposition of MPJ ideals**: every MPJ ideal `I` of a split MPJ algebra
decomposes as `(I ⊓ H) ⊔ ⨆ α : rootSystem B H, (I ⊓ rootSpace B H α.1)`. -/
theorem IsSplitMPJ.ideal_eq_sup_iSup_inter_rootSpace (hsplit : IsSplitMPJ B H)
    (I : MPJIdeal K P B) : I.toSubmodule =
      (I.toSubmodule ⊓ H) ⊔ ⨆ α : rootSystem B H, I.toSubmodule ⊓ rootSpace B H α.1 :=
  adInvariant_eq_sup_iSup_inter_rootSpace hsplit.isMASA.1 hsplit.sup_iSup_rootSpace_eq_top
    fun _ _ _ hw ↦ I.lie_mem_right hsplit.isMalcevPoissonJordan.isMalcevBracket hw
end SplitIdeals

section CenterIdeals
variable {K P : Type*} [Field K] [NonUnitalNonAssocCommRing P] [Module K P] [IsScalarTower K P P]
  {B : P →ₗ[K] P →ₗ[K] P} {H : Submodule K P}
/-- In a split MPJ algebra, the center `center B` is contained in `H`. -/
theorem IsSplitMPJ.center_le_H (hsplit : IsSplitMPJ B H) : (center B).toSubmodule ≤ H := by
  rw [← hsplit.rootSpace_zero_eq]; intro z hz
  exact mem_rootSpace_zero_iff.mpr fun x _ ↦ by
    rw [hsplit.isMalcevPoissonJordan.skew x z, (mem_center_iff.mp hz x).1, neg_zero]

/-- An MPJ ideal `I` of a split MPJ algebra satisfies `I ≤ H` if and only if `I ≤ center B`. -/
theorem IsSplitMPJ.ideal_le_H_iff_le_center (hsplit : IsSplitMPJ B H) (I : MPJIdeal K P B) :
    I.toSubmodule ≤ H ↔ I ≤ center B := by
  refine ⟨fun hIH x hx ↦ mem_center_iff.mpr fun w ↦ ?_, fun hIC ↦ le_trans hIC hsplit.center_le_H⟩
  have hxH : x ∈ H := hIH hx
  refine Submodule.iSup_induction (splitPiece B H) (motive := fun z ↦ B x z = 0 ∧ x * z = 0)
    (hsplit.iSup_splitPiece_eq_top.symm ▸ Submodule.mem_top) (fun i z hz ↦ ?_)
    ⟨map_zero (B x), mul_zero x⟩
    (fun _ _ hz₁ hz₂ ↦ ⟨by rw [map_add, hz₁.1, hz₂.1, add_zero],
      by rw [mul_add, hz₁.2, hz₂.2, add_zero]⟩)
  cases i with
  | none => exact hsplit.isAbelianSubmodule x hxH z hz
  | some α =>
    have hdisj : Disjoint H (rootSpace B H α.1) :=
      hsplit.iSupIndep_splitPiece.pairwiseDisjoint (Option.some_ne_none α).symm
    have hB_mem : B x z ∈ rootSpace B H α.1 := by
      rw [mem_rootSpace_iff.mp hz ⟨x, hxH⟩]; exact (rootSpace B H α.1).smul_mem _ hz
    exact ⟨Submodule.disjoint_def.mp hdisj _ (hIH (I.lie_mem_left hx)) hB_mem,
      Submodule.disjoint_def.mp hdisj _ (hIH (I.mul_mem_left hx))
        (hsplit.mul_mem_rootSpace_of_mem_H hxH hz)⟩

/-- In a centerless split MPJ algebra (`center B = ⊥`), any MPJ ideal contained in `H` is `⊥`. -/
theorem IsSplitMPJ.ideal_eq_bot_of_le_H (hsplit : IsSplitMPJ B H) (hcenter : center B = ⊥)
    {I : MPJIdeal K P B} (hIH : I.toSubmodule ≤ H) : I = ⊥ :=
  le_bot_iff.mp (hcenter ▸ (hsplit.ideal_le_H_iff_le_center I).mp hIH)

/-- In a centerless split MPJ algebra (`center B = ⊥`), every nonzero MPJ ideal intersects at least
one nonzero root space `rootSpace B H α` (`α ∈ rootSystem B H`) nontrivially. -/
theorem IsSplitMPJ.exists_inter_rootSpace_ne_bot (hsplit : IsSplitMPJ B H) (hcenter : center B = ⊥)
    {I : MPJIdeal K P B} (hI : I ≠ ⊥) :
    ∃ α ∈ rootSystem B H, I.toSubmodule ⊓ rootSpace B H α ≠ ⊥ := by
  by_contra! hbot
  have hiSup_bot : (⨆ α : rootSystem B H, I.toSubmodule ⊓ rootSpace B H α.1) = ⊥ :=
    iSup_eq_bot.mpr fun α ↦ hbot α.1 α.2
  have hIH : I.toSubmodule ≤ H := by
    rw [hsplit.ideal_eq_sup_iSup_inter_rootSpace I, hiSup_bot, sup_bot_eq]; exact inf_le_right
  exact hI (hsplit.ideal_eq_bot_of_le_H hcenter hIH)
end CenterIdeals
end IdealWeightDecomp
end MalcevPoissonJordan
end PaperLib
end
