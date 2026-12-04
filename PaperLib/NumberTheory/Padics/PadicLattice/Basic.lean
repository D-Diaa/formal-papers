/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.Analysis.Normed.Module.Bases.TOrthogonal

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-!
# Ultrametric Orthogonal Families, Bases, and $p$-adic Lattices

Ultrametric orthogonal families, orthogonal bases, and orthogonal pairs of submodules in
nonarchimedean normed modules, together with Weil's orthogonal-basis and one-dimensional direct-sum
decomposition theorems for finite-dimensional ultrametric $\mathbb{Q}_p$-vector spaces, the
disjoint norm-range criterion, the $\mathbb{Z}_p$-coordinate orthogonality criterion, and
non-vacuity and sharpness witnesses.

## Main declarations

* `PaperLib.Ultrametric.IsOrthogonalFamily`: ultrametric orthogonality of a family `α : ι → V`
  (`TauCeti.IsTOrthogonalFamily K 1 α`), with `isOrthogonalFamily_def`,
  `isOrthogonalFamily_iff_isTOrthogonalFamily`, `isOrthogonalFamily_iff_norm_eq`,
  `isOrthogonalFamily_univ_iff`, `IsOrthogonalFamily.norm_sum_eq_sup'`,
  `IsOrthogonalFamily.norm_smul_le`, `IsOrthogonalFamily.linearIndependent`,
  `IsOrthogonalFamily.comp`, and `IsOrthogonalFamily.finCons`.
* `PaperLib.Ultrametric.IsOrthogonalBasis`: ultrametric orthogonal basis (`LinearIndependent K α ∧
  Submodule.span K (Set.range α) = ⊤ ∧ IsOrthogonalFamily K α`), with `isOrthogonalBasis_def`,
  `IsOrthogonalBasis.toBasis`, `IsOrthogonalBasis.coe_toBasis`,
  `IsOrthogonalBasis.norm_sum_eq_sup'`, `IsOrthogonalBasis.comp_equiv`, and
  `isOrthogonalBasis_iff_isTOrthogonalBasis`.
* `PaperLib.Ultrametric.AreOrthogonalSubspaces`: orthogonal pair of submodules
  (`U ⊓ W = ⊥ ∧ ∀ u ∈ U, ∀ w ∈ W, ‖u + w‖ = max ‖u‖ ‖w‖`), with `areOrthogonalSubspaces_def`,
  `areOrthogonalSubspaces_comm`, `AreOrthogonalSubspaces.isCompl`, and
  `AreOrthogonalSubspaces.isCompl_of_finrank_eq`.
* `PaperLib.Ultrametric.exists_isOrthogonalBasis`,
  `PaperLib.Ultrametric.exists_directSum_finrank_one_orthogonal`: Weil's proposition establishing
  the existence of an orthogonal basis and an internal direct-sum decomposition into pairwise
  orthogonal one-dimensional subspaces for every finite-dimensional ultrametric
  $\mathbb{Q}_p$-vector space.
* `PaperLib.Ultrametric.isOrthogonalBasis_of_pairwise_disjoint_norm_ranges`,
  `PaperLib.Ultrametric.isOrthogonalBasis_of_disjoint_span_norm_sets`: disjoint norm-range
  criteria for ultrametric orthogonal bases.
* `PaperLib.Ultrametric.isOrthogonalFamily_iff_padicInt_one`,
  `PaperLib.Ultrametric.isOrthogonalBasis_iff_padicInt_one`: characterization of
  $\mathbb{Q}_p$-orthogonal families and bases via $\mathbb{Z}_p$-linear combinations having at
  least one coordinate equal to $1$.
* `PaperLib.Ultrametric.exists_nontrivial_padic_orthogonalBasis`: positive existence result on
  $\mathbb{Q}_p^n$ ($n > 0$).

## References

* A. Weil, *Basic Number Theory*, Springer, 1967, Chapter I, §3.
* C. Perez-Garcia and W. H. Schikhof, *Locally Convex Spaces over Non-Archimedean Valued
  Fields*, Cambridge University Press, 2010, Chapter 2.
* P. Schneider, *Nonarchimedean Functional Analysis*, Springer, 2002, §§3–4.
-/

public section

open Filter Function Metric Module Set Submodule Topology
open scoped NNReal

namespace PaperLib.Ultrametric

/-! ### 1. Ultrametric orthogonal families -/

section OrthogonalFamily

variable {K V ι κ : Type*}

section Seminormed

variable [SeminormedRing K] [SeminormedAddCommGroup V] [Module K V]

variable (K) in
/-- A family `α : ι → V` in a seminormed `K`-module is **orthogonal** (in the ultrametric sense)
if it is `1`-orthogonal in the sense of `TauCeti.IsTOrthogonalFamily`, that is, every finite linear
combination satisfies `max_{i ∈ s} ‖a i • α i‖₊ ≤ ‖∑ i ∈ s, a i • α i‖₊`. -/
def IsOrthogonalFamily (α : ι → V) : Prop :=
  TauCeti.IsTOrthogonalFamily K 1 α

/-- Characterization of `IsOrthogonalFamily` by the finite-subset supremum inequality. -/
theorem isOrthogonalFamily_def {α : ι → V} :
    IsOrthogonalFamily K α ↔
      ∀ (s : Finset ι) (a : ι → K), (s.sup fun i ↦ ‖a i • α i‖₊) ≤ ‖∑ i ∈ s, a i • α i‖₊ := by
  simp only [IsOrthogonalFamily, TauCeti.isTOrthogonalFamily_def, one_mul]

/-- `IsOrthogonalFamily K α` is definitionally `TauCeti.IsTOrthogonalFamily K 1 α`. -/
@[simp]
theorem isOrthogonalFamily_iff_isTOrthogonalFamily {α : ι → V} :
    IsOrthogonalFamily K α ↔ TauCeti.IsTOrthogonalFamily K 1 α :=
  Iff.rfl

/-- In an orthogonal family, each term of a finite linear combination has norm at most the norm of
the sum. -/
theorem IsOrthogonalFamily.norm_smul_le {α : ι → V} (hα : IsOrthogonalFamily K α)
    {s : Finset ι} {i : ι} (hi : i ∈ s) (a : ι → K) :
    ‖a i • α i‖ ≤ ‖∑ j ∈ s, a j • α j‖ := by
  have h := TauCeti.IsTOrthogonalFamily.mul_norm_smul_le hα hi a
  simpa using h

/-- Reindexing an orthogonal family along an injective map yields an orthogonal family. -/
theorem IsOrthogonalFamily.comp {α : ι → V} (hα : IsOrthogonalFamily K α)
    {f : κ → ι} (hf : Function.Injective f) :
    IsOrthogonalFamily K (α ∘ f) :=
  TauCeti.IsTOrthogonalFamily.comp hα hf

/-- Over a finite index type, a family is orthogonal if and only if the `1`-orthogonality
inequality holds on `Finset.univ`. -/
theorem isOrthogonalFamily_univ_iff [Fintype ι] {α : ι → V} :
    IsOrthogonalFamily K α ↔
      ∀ a : ι → K, (Finset.univ.sup fun i ↦ ‖a i • α i‖₊) ≤ ‖∑ i, a i • α i‖₊ := by
  classical
  rw [isOrthogonalFamily_def]
  refine ⟨fun h a ↦ h Finset.univ a, fun h s a ↦ ?_⟩
  let a' : ι → K := fun i ↦ if i ∈ s then a i else 0
  have hsum : ∑ i, a' i • α i = ∑ i ∈ s, a i • α i := by
    simp only [a', ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
  have hsup : (s.sup fun i ↦ ‖a i • α i‖₊) ≤ Finset.univ.sup fun i ↦ ‖a' i • α i‖₊ := by
    refine Finset.sup_le fun i hi ↦ ?_
    have hi' : ‖a i • α i‖₊ = ‖a' i • α i‖₊ := by simp [a', hi]
    rw [hi']
    exact Finset.le_sup (f := fun j ↦ ‖a' j • α j‖₊) (Finset.mem_univ i)
  exact hsup.trans (hsum ▸ h a')

end Seminormed

section Ultrametric

variable [SeminormedRing K] [SeminormedAddCommGroup V] [Module K V] [IsUltrametricDist V]

/-- In an ultrametric module, the norm of a nonempty finite linear combination of an orthogonal
family equals the maximum of the norms of its terms. -/
theorem IsOrthogonalFamily.norm_sum_eq_sup' {α : ι → V} (hα : IsOrthogonalFamily K α)
    {s : Finset ι} (hs : s.Nonempty) (a : ι → K) :
    ‖∑ i ∈ s, a i • α i‖ = s.sup' hs fun i ↦ ‖a i • α i‖ := by
  refine le_antisymm (hs.norm_sum_le_sup'_norm fun i ↦ a i • α i) ?_
  exact Finset.sup'_le hs _ fun i hi ↦ hα.norm_smul_le hi a

/-- In an ultrametric module, a family is orthogonal if and only if the norm of every nonempty
finite linear combination equals the maximum of the norms of its terms. -/
theorem isOrthogonalFamily_iff_norm_eq {α : ι → V} :
    IsOrthogonalFamily K α ↔
      ∀ (s : Finset ι) (hs : s.Nonempty) (a : ι → K),
        ‖∑ i ∈ s, a i • α i‖ = s.sup' hs fun i ↦ ‖a i • α i‖ := by
  refine ⟨fun hα s hs a ↦ hα.norm_sum_eq_sup' hs a, fun h ↦ ?_⟩
  rw [isOrthogonalFamily_iff_isTOrthogonalFamily, TauCeti.isTOrthogonalFamily_one_iff]
  intro s a
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · refine le_antisymm (s.nnNorm_sum_le_sup_nnNorm _) (Finset.sup_le fun i hi ↦ ?_)
    rw [← NNReal.coe_le_coe]
    exact (Finset.le_sup' (fun j ↦ ‖a j • α j‖) hi).trans (h s hs a).ge

/-- Over a nonempty finite index type in an ultrametric module, a family is orthogonal if and
only if `‖∑ i, a i • α i‖ = max_i ‖a i • α i‖` for every scalar family `a : ι → K`. -/
theorem isOrthogonalFamily_univ_iff_norm_eq [Fintype ι] [Nonempty ι] {α : ι → V} :
    IsOrthogonalFamily K α ↔
      ∀ a : ι → K,
        ‖∑ i, a i • α i‖ = Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖a i • α i‖ := by
  classical
  rw [isOrthogonalFamily_univ_iff]
  refine ⟨fun h a ↦ le_antisymm (Finset.univ_nonempty.norm_sum_le_sup'_norm _) ?_, fun h a ↦ ?_⟩
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i hi ↦ ?_
    exact_mod_cast (Finset.le_sup (f := fun j ↦ ‖a j • α j‖₊) hi).trans (h a)
  · refine Finset.sup_le fun i hi ↦ ?_
    rw [← NNReal.coe_le_coe]
    exact (Finset.le_sup' (fun j ↦ ‖a j • α j‖) hi).trans (h a).ge

end Ultrametric

/-- An orthogonal family of nonzero vectors over a ring acting without zero divisors is linearly
independent. -/
theorem IsOrthogonalFamily.linearIndependent [SeminormedRing K] [NormedAddCommGroup V]
    [Module K V] [NoZeroSMulDivisors K V] {α : ι → V} (hα : IsOrthogonalFamily K α)
    (h0 : ∀ i, α i ≠ 0) :
    LinearIndependent K α :=
  TauCeti.IsTOrthogonalFamily.linearIndependent hα zero_lt_one h0

/-- Adjoining a vector `w` orthogonal to the span of a finite orthogonal family (`‖w‖ ≤ ‖w - z‖`
for all `z` in the span) yields an orthogonal family. -/
theorem IsOrthogonalFamily.finCons [NormedField K] [NormedAddCommGroup V] [NormedSpace K V]
    [IsUltrametricDist V] {n : ℕ} {α : Fin n → V} (hα : IsOrthogonalFamily K α) {w : V}
    (hw : ∀ z ∈ Submodule.span K (Set.range α), ‖w‖ ≤ ‖w - z‖) :
    IsOrthogonalFamily K (Fin.cons w α) :=
  TauCeti.IsTOrthogonalFamily.finCons hα hw

end OrthogonalFamily

/-! ### 2. Ultrametric orthogonal bases -/

section OrthogonalBasis

variable {K V ι κ : Type*}

section Seminormed

variable [SeminormedRing K] [SeminormedAddCommGroup V] [Module K V]

variable (K) in
/-- A family `α : ι → V` in a seminormed `K`-module is an **orthogonal basis** if it is
`K`-linearly independent, spans `V`, and is an orthogonal family. -/
def IsOrthogonalBasis (α : ι → V) : Prop :=
  LinearIndependent K α ∧ Submodule.span K (Set.range α) = ⊤ ∧ IsOrthogonalFamily K α

/-- Characterization of `IsOrthogonalBasis` by linear independence, spanning, and
orthogonality. -/
theorem isOrthogonalBasis_def {α : ι → V} :
    IsOrthogonalBasis K α ↔
      LinearIndependent K α ∧ Submodule.span K (Set.range α) = ⊤ ∧ IsOrthogonalFamily K α :=
  Iff.rfl

/-- An orthogonal basis is linearly independent. -/
theorem IsOrthogonalBasis.linearIndependent {α : ι → V} (hα : IsOrthogonalBasis K α) :
    LinearIndependent K α :=
  hα.1

/-- The span of an orthogonal basis is the entire module. -/
theorem IsOrthogonalBasis.span_eq {α : ι → V} (hα : IsOrthogonalBasis K α) :
    Submodule.span K (Set.range α) = ⊤ :=
  hα.2.1

/-- An orthogonal basis is an orthogonal family. -/
theorem IsOrthogonalBasis.isOrthogonalFamily {α : ι → V} (hα : IsOrthogonalBasis K α) :
    IsOrthogonalFamily K α :=
  hα.2.2

/-- Package an orthogonal basis `α : ι → V` as a `Module.Basis ι K V`. -/
noncomputable def IsOrthogonalBasis.toBasis {α : ι → V} (hα : IsOrthogonalBasis K α) :
    Module.Basis ι K V :=
  Module.Basis.mk hα.1 hα.2.1.ge

/-- The underlying family of `hα.toBasis` is `α`. -/
@[simp]
theorem IsOrthogonalBasis.coe_toBasis {α : ι → V} (hα : IsOrthogonalBasis K α) :
    ⇑hα.toBasis = α :=
  Module.Basis.coe_mk hα.1 hα.2.1.ge

/-- Reindexing an orthogonal basis along an equivalence yields an orthogonal basis. -/
theorem IsOrthogonalBasis.comp_equiv {α : ι → V} (hα : IsOrthogonalBasis K α) (e : κ ≃ ι) :
    IsOrthogonalBasis K (α ∘ e) :=
  ⟨hα.1.comp e e.injective, by rw [e.surjective.range_comp α, hα.2.1],
    hα.2.2.comp e.injective⟩

/-- In an ultrametric module, the norm of a nonempty finite linear combination of an orthogonal
basis equals the maximum of the norms of its terms. -/
theorem IsOrthogonalBasis.norm_sum_eq_sup' [IsUltrametricDist V] {α : ι → V}
    (hα : IsOrthogonalBasis K α) {s : Finset ι} (hs : s.Nonempty) (a : ι → K) :
    ‖∑ i ∈ s, a i • α i‖ = s.sup' hs fun i ↦ ‖a i • α i‖ :=
  hα.2.2.norm_sum_eq_sup' hs a

end Seminormed

/-- In a finite-dimensional normed space over a complete nontrivially normed field, an algebraic
orthogonal basis (`IsOrthogonalBasis K α`) is equivalent to a topological `1`-orthogonal basis
(`TauCeti.IsTOrthogonalBasis K 1 α`). -/
theorem isOrthogonalBasis_iff_isTOrthogonalBasis [NontriviallyNormedField K] [CompleteSpace K]
    [NormedAddCommGroup V] [NormedSpace K V] [FiniteDimensional K V] {α : ι → V} :
    IsOrthogonalBasis K α ↔ TauCeti.IsTOrthogonalBasis K 1 α := by
  refine ⟨fun h ↦ ⟨h.2.2, h.1.ne_zero, by rw [h.2.1]; exact dense_univ⟩, fun h ↦ ?_⟩
  have hli : LinearIndependent K α :=
    h.isTOrthogonalFamily.linearIndependent zero_lt_one h.ne_zero
  have hclosed : IsClosed (Submodule.span K (Set.range α) : Set V) :=
    Submodule.isClosed_of_finiteDimensional _
  have hspan : Submodule.span K (Set.range α) = ⊤ :=
    SetLike.coe_injective (hclosed.closure_eq.symm.trans h.dense_span.closure_eq)
  exact ⟨hli, hspan, h.isTOrthogonalFamily⟩

/-- Over a complete nontrivially normed field, any finite family `α : ι → V` is an algebraic
orthogonal basis if and only if it is a `1`-orthogonal basis in the sense of
`TauCeti.IsTOrthogonalBasis`. -/
theorem isOrthogonalBasis_iff_isTOrthogonalBasis_of_finite [NontriviallyNormedField K]
    [CompleteSpace K] [NormedAddCommGroup V] [NormedSpace K V] [Finite ι] {α : ι → V} :
    IsOrthogonalBasis K α ↔ TauCeti.IsTOrthogonalBasis K 1 α := by
  refine ⟨fun h ↦ ⟨h.2.2, h.1.ne_zero, by rw [h.2.1]; exact dense_univ⟩, fun h ↦ ?_⟩
  have hli : LinearIndependent K α :=
    h.isTOrthogonalFamily.linearIndependent zero_lt_one h.ne_zero
  have hfin : FiniteDimensional K (Submodule.span K (Set.range α)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range α)
  have hclosed : IsClosed (Submodule.span K (Set.range α) : Set V) :=
    Submodule.isClosed_of_finiteDimensional _
  have hspan : Submodule.span K (Set.range α) = ⊤ :=
    SetLike.coe_injective (hclosed.closure_eq.symm.trans h.dense_span.closure_eq)
  exact ⟨hli, hspan, h.isTOrthogonalFamily⟩

end OrthogonalBasis

/-! ### 3. Orthogonal submodules -/

section OrthogonalSubspaces

variable {K V : Type*}

section Seminormed

variable [SeminormedRing K] [SeminormedAddCommGroup V] [Module K V]

/-- Two submodules `U` and `W` of a seminormed `K`-module are **orthogonal**
(`AreOrthogonalSubspaces U W`) if `U ⊓ W = ⊥` and `‖u + w‖ = max ‖u‖ ‖w‖` for all `u ∈ U` and
`w ∈ W`. -/
def AreOrthogonalSubspaces (U W : Submodule K V) : Prop :=
  U ⊓ W = ⊥ ∧ ∀ u ∈ U, ∀ w ∈ W, ‖u + w‖ = max ‖u‖ ‖w‖

/-- Characterization of `AreOrthogonalSubspaces` by trivial intersection and the ultrametric
Pythagorean norm identity `‖u + w‖ = max ‖u‖ ‖w‖`. -/
theorem areOrthogonalSubspaces_def {U W : Submodule K V} :
    AreOrthogonalSubspaces U W ↔
      U ⊓ W = ⊥ ∧ ∀ u ∈ U, ∀ w ∈ W, ‖u + w‖ = max ‖u‖ ‖w‖ :=
  Iff.rfl

/-- Symmetry of orthogonality for pairs of submodules. -/
theorem areOrthogonalSubspaces_comm {U W : Submodule K V} :
    AreOrthogonalSubspaces U W ↔ AreOrthogonalSubspaces W U := by
  simp only [areOrthogonalSubspaces_def, inf_comm]
  refine and_congr_right fun _ ↦ ⟨fun h w hw u hu ↦ ?_, fun h u hu w hw ↦ ?_⟩
  · rw [add_comm, max_comm]
    exact h u hu w hw
  · rw [add_comm, max_comm]
    exact h w hw u hu

/-- Two orthogonal submodules whose join is `⊤` are complementary (`IsCompl U W`). -/
theorem AreOrthogonalSubspaces.isCompl {U W : Submodule K V} (h : AreOrthogonalSubspaces U W)
    (hsup : U ⊔ W = ⊤) :
    IsCompl U W :=
  ⟨disjoint_iff.2 h.1, codisjoint_iff.2 hsup⟩

end Seminormed

/-- In a normed module (where `‖x‖ = 0 → x = 0`), two submodules are orthogonal if and only if
`‖u + w‖ = max ‖u‖ ‖w‖` for all `u ∈ U` and `w ∈ W`. -/
theorem areOrthogonalSubspaces_iff_of_normed [SeminormedRing K] [NormedAddCommGroup V]
    [Module K V] {U W : Submodule K V} :
    AreOrthogonalSubspaces U W ↔ ∀ u ∈ U, ∀ w ∈ W, ‖u + w‖ = max ‖u‖ ‖w‖ := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨eq_bot_iff.2 fun x hx ↦ ?_, h⟩⟩
  have hnorm : ‖x‖ = 0 := by
    have h0 := h x hx.1 (-x) (W.neg_mem hx.2)
    simpa using h0.symm
  exact (Submodule.mem_bot K).2 (norm_eq_zero.1 hnorm)

/-- In a finite-dimensional normed space, two orthogonal submodules whose dimensions sum to the
ambient dimension are complementary (`IsCompl U W`). -/
theorem AreOrthogonalSubspaces.isCompl_of_finrank_eq [NormedField K] [NormedAddCommGroup V]
    [NormedSpace K V] [FiniteDimensional K V] {U W : Submodule K V}
    (h : AreOrthogonalSubspaces U W)
    (hdim : Module.finrank K U + Module.finrank K W = Module.finrank K V) :
    IsCompl U W := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [h.1, finrank_bot, add_zero, hdim] at hsum
  exact h.isCompl (Submodule.eq_top_of_finrank_eq hsum)

end OrthogonalSubspaces

/-! ### 4. Weil's proposition on finite-dimensional ultrametric `ℚ_[p]`-spaces -/

section WeilProposition

private theorem exists_isOrthogonalBasis_aux {p : ℕ} [Fact p.Prime] :
    ∀ (n : ℕ) (V : Type*) [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
      [FiniteDimensional ℚ_[p] V], Module.finrank ℚ_[p] V = n →
      ∃ α : Fin n → V, IsOrthogonalBasis ℚ_[p] α
  | 0, V, _, _, _, _, hn => by
    have hsub : Subsingleton V := Module.finrank_zero_iff.1 hn
    refine ⟨Fin.elim0, linearIndependent_empty_type, ?_, ?_⟩
    · exact eq_top_iff.2 fun x _ ↦ Subsingleton.elim x 0 ▸ Submodule.zero_mem _
    · rw [isOrthogonalFamily_def]
      intro s a
      rw [Finset.eq_empty_of_isEmpty s]
      simp
  | n + 1, V, _, _, _, _, hn => by
    let b : Module.Basis (Fin (n + 1)) ℚ_[p] V :=
      (Module.finBasis ℚ_[p] V).reindex (finCongr hn)
    let eSucc : Fin n → V := fun i ↦ b i.succ
    let W : Submodule ℚ_[p] V := Submodule.span ℚ_[p] (Set.range eSucc)
    have hliSucc : LinearIndependent ℚ_[p] eSucc :=
      b.linearIndependent.comp Fin.succ (Fin.succ_injective n)
    have hfinW : Module.finrank ℚ_[p] W = n := by
      simpa using finrank_span_eq_card hliSucc
    have hb0_notMem : b 0 ∉ W := by
      let S : Set (Fin (n + 1)) := {i | i ≠ 0}
      have h0 : (0 : Fin (n + 1)) ∉ S := by simp [S]
      have hrange : Set.range eSucc = b '' S := by
        ext x
        simp [eSucc, S, Fin.exists_fin_succ]
      rw [show W = Submodule.span ℚ_[p] (b '' S) by simp [W, hrange]]
      exact b.linearIndependent.notMem_span_image h0
    -- Compactness of `{w : W | ‖b 0 - (w : V)‖ ≤ ‖b 0‖}` yields a best approximation `w₀ ∈ W`.
    let f : W → ℝ := fun w ↦ ‖b 0 - (w : V)‖
    let S : Set W := {w : W | f w ≤ ‖b 0‖}
    have hf_cont : Continuous f := Continuous.norm (continuous_const.sub continuous_subtype_val)
    have hS_ne : S.Nonempty := ⟨0, by simp [S, f]⟩
    have hS_closed : IsClosed S := isClosed_Iic.preimage hf_cont
    have hS_bdd : Bornology.IsBounded S := by
      refine (Metric.isBounded_closedBall (x := (0 : W)) (r := ‖b 0‖)).subset
        (fun w (hw : f w ≤ ‖b 0‖) ↦ ?_)
      rw [Metric.mem_closedBall, dist_zero_right, ← Submodule.norm_coe]
      have hsub : (w : V) = b 0 + -(b 0 - (w : V)) := by abel
      rw [hsub]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      rw [norm_neg]
      exact max_le le_rfl hw
    have hproperW : ProperSpace W := FiniteDimensional.proper ℚ_[p] W
    have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
    obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := hS_compact.exists_isMinOn hS_ne hf_cont.continuousOn
    have hmin_all : ∀ w : W, ‖b 0 - (w₀ : V)‖ ≤ ‖b 0 - (w : V)‖ := by
      intro w
      by_cases hw : w ∈ S
      · exact hw₀_min hw
      · have hgt : ‖b 0‖ < ‖b 0 - (w : V)‖ := lt_of_not_ge hw
        exact le_trans hw₀_mem hgt.le
    let v₀ : V := b 0 - (w₀ : V)
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have hmem : b 0 ∈ W := by
        rw [sub_eq_zero.1 h0]
        exact w₀.2
      exact hb0_notMem hmem
    have hv₀_orth : ∀ z ∈ W, ‖v₀‖ ≤ ‖v₀ - z‖ := by
      intro z hz
      have hident : v₀ - z = b 0 - ((w₀ + ⟨z, hz⟩ : W) : V) := by
        simp [v₀]
        abel
      rw [hident]
      exact hmin_all (w₀ + ⟨z, hz⟩)
    obtain ⟨e, he⟩ := exists_isOrthogonalBasis_aux n W hfinW
    let e' : Fin n → V := fun i ↦ (e i : V)
    have hspan_e' : Submodule.span ℚ_[p] (Set.range e') = W := by
      have hrange : Set.range e' = W.subtype '' Set.range e := by
        ext x
        simp [e']
      rw [hrange, Submodule.span_image, he.span_eq, Submodule.map_top, Submodule.range_subtype]
    have he'_orth : IsOrthogonalFamily ℚ_[p] e' := by
      rw [isOrthogonalFamily_def]
      intro s a
      have hcoe : (∑ i ∈ s, a i • e' i) = ((∑ i ∈ s, a i • e i : W) : V) := by
        simp [e']
      have hterm : ∀ i, ‖a i • e' i‖₊ = ‖a i • e i‖₊ := fun i ↦ by
        change ‖a i • (e i : V)‖₊ = ‖(a i • e i : W)‖₊
        rw [← Submodule.coe_smul]
        rfl
      simp only [hterm, hcoe]
      exact isOrthogonalFamily_def.1 he.isOrthogonalFamily s a
    have hcons_orth : IsOrthogonalFamily ℚ_[p] (Fin.cons (α := fun _ ↦ V) v₀ e') :=
      he'_orth.finCons (fun z hz ↦ hv₀_orth z (hspan_e' ▸ hz))
    have hcons_ne : ∀ i, Fin.cons (α := fun _ ↦ V) v₀ e' i ≠ 0 := by
      refine Fin.cases (by simpa using hv₀_ne) (fun i h ↦ ?_)
      simp only [Fin.cons_succ] at h
      exact he.linearIndependent.ne_zero i (Subtype.ext h)
    have hcons_li : LinearIndependent ℚ_[p] (Fin.cons (α := fun _ ↦ V) v₀ e') :=
      hcons_orth.linearIndependent hcons_ne
    have hcons_span :
        Submodule.span ℚ_[p] (Set.range (Fin.cons (α := fun _ ↦ V) v₀ e')) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_eq_card hcons_li, Fintype.card_fin, hn]
    exact ⟨Fin.cons (α := fun _ ↦ V) v₀ e', hcons_li, hcons_span, hcons_orth⟩

/-- **Weil's proposition (orthogonal basis existence)**: every finite-dimensional ultrametric
$\mathbb{Q}_p$-vector space admits an orthogonal basis. -/
theorem exists_isOrthogonalBasis {p : ℕ} [Fact p.Prime] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℚ_[p] V] [IsUltrametricDist V] [FiniteDimensional ℚ_[p] V] :
    ∃ α : Fin (Module.finrank ℚ_[p] V) → V, IsOrthogonalBasis ℚ_[p] α :=
  exists_isOrthogonalBasis_aux (Module.finrank ℚ_[p] V) V rfl

/-- **Weil's proposition (orthogonal direct-sum decomposition)**: every finite-dimensional
ultrametric $\mathbb{Q}_p$-vector space decomposes as an internal direct sum of
$\dim_{\mathbb{Q}_p}(V)$ pairwise orthogonal one-dimensional subspaces, with the norm of any sum
equal to the maximum of the norms of its components. -/
theorem exists_directSum_finrank_one_orthogonal {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [FiniteDimensional ℚ_[p] V] :
    ∃ L : Fin (Module.finrank ℚ_[p] V) → Submodule ℚ_[p] V,
      (∀ i, Module.finrank ℚ_[p] (L i) = 1) ∧
      DirectSum.IsInternal L ∧
      (∀ i j, i ≠ j → AreOrthogonalSubspaces (L i) (L j)) ∧
      ∀ x : Fin (Module.finrank ℚ_[p] V) → V, (∀ i, x i ∈ L i) →
        ‖∑ i, x i‖₊ = Finset.univ.sup fun i ↦ ‖x i‖₊ := by
  classical
  obtain ⟨α, hα⟩ := exists_isOrthogonalBasis (p := p) (V := V)
  let L : Fin (Module.finrank ℚ_[p] V) → Submodule ℚ_[p] V := fun i ↦ Submodule.span ℚ_[p] {α i}
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro i
    exact finrank_span_singleton (hα.linearIndependent.ne_zero i)
  · refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      hα.linearIndependent.iSupIndep_span_singleton ?_
    rw [← Submodule.span_range_eq_iSup, hα.span_eq]
  · intro i j hij
    refine ⟨disjoint_iff.1 (hα.linearIndependent.iSupIndep_span_singleton.pairwiseDisjoint hij),
      fun u hu w hw ↦ ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hw
    let f : Fin (Module.finrank ℚ_[p] V) → ℚ_[p] :=
      fun k ↦ if k = i then c else if k = j then d else 0
    have hsum : ∑ k ∈ insert i {j}, f k • α k = c • α i + d • α j := by
      rw [Finset.sum_insert (Finset.notMem_singleton.2 hij), Finset.sum_singleton]
      simp [f, hij.symm]
    have hnorm := hα.norm_sum_eq_sup' (Finset.insert_nonempty i {j}) f
    rw [hsum, Finset.sup'_insert (Finset.singleton_nonempty j), Finset.sup'_singleton] at hnorm
    simpa [f, hij.symm] using hnorm
  · intro x hx
    choose c hc using fun i ↦ Submodule.mem_span_singleton.1 (hx i)
    have hsum : ∑ i, x i = ∑ i, c i • α i := Finset.sum_congr rfl fun i _ ↦ (hc i).symm
    have hsup : (Finset.univ.sup fun i ↦ ‖x i‖₊) =
        Finset.univ.sup fun i ↦ ‖c i • α i‖₊ :=
      Finset.sup_congr rfl fun i _ ↦ congrArg nnNorm (hc i).symm
    rw [hsum, hsup]
    exact (TauCeti.isTOrthogonalFamily_one_iff.1 hα.isOrthogonalFamily) Finset.univ c

end WeilProposition

/-! ### 5. Disjoint norm-range criterion -/

section DisjointNormRanges

/-- **Disjoint norm-range criterion**: in an ultrametric normed space over a normed field `K`, a
spanning family `α : ι → V` of nonzero vectors whose lines `{c • α i | c ∈ Kˣ}` have pairwise
disjoint nonzero norm ranges is an orthogonal basis. -/
theorem isOrthogonalBasis_of_pairwise_disjoint_norm_ranges {K V ι : Type*} [NormedField K]
    [NormedAddCommGroup V] [NormedSpace K V] [IsUltrametricDist V] {α : ι → V}
    (h0 : ∀ i, α i ≠ 0) (hspan : Submodule.span K (Set.range α) = ⊤)
    (hdisj : Pairwise (Disjoint on fun i ↦ Set.range (fun c : Kˣ ↦ ‖(c : K) • α i‖))) :
    IsOrthogonalBasis K α := by
  classical
  have horth : IsOrthogonalFamily K α := by
    rw [isOrthogonalFamily_iff_isTOrthogonalFamily, TauCeti.isTOrthogonalFamily_one_iff]
    intro s a
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sup_insert, ← ih]
      set x : V := a i • α i
      set y : V := ∑ j ∈ s, a j • α j
      by_cases hxy : ‖x‖₊ = ‖y‖₊
      · have hx0 : ‖x‖₊ = 0 := by
          rcases s.eq_empty_or_nonempty with rfl | hs
          · simpa [y] using hxy
          · obtain ⟨j, hj, hsup⟩ :=
              Finset.exists_mem_eq_sup' hs (fun k ↦ ‖a k • α k‖₊)
            have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
            have h1 : ‖x‖₊ = ‖a j • α j‖₊ := by
              rw [hxy, ih, ← Finset.sup'_eq_sup hs, hsup]
            have hnorm : ‖a i • α i‖ = ‖a j • α j‖ :=
              congrArg NNReal.toReal h1
            by_contra hne
            have hai : a i ≠ 0 := fun h ↦ hne (by simp [x, h])
            have haj : a j ≠ 0 := by
              intro h
              have h0norm : ‖a i • α i‖ = 0 := by simpa [h] using hnorm
              exact hne (nnNorm_eq_zero.2 (norm_eq_zero.1 h0norm))
            have hmem_i : ‖a i • α i‖ ∈ Set.range (fun c : Kˣ ↦ ‖(c : K) • α i‖) :=
              ⟨Units.mk0 (a i) hai, rfl⟩
            have hmem_j : ‖a i • α i‖ ∈ Set.range (fun c : Kˣ ↦ ‖(c : K) • α j‖) :=
              ⟨Units.mk0 (a j) haj, hnorm.symm⟩
            exact (Set.disjoint_left.1 (hdisj hij)) hmem_i hmem_j
        have hy0 : ‖y‖₊ = 0 := hxy.symm.trans hx0
        have hx_eq : x = 0 := nnNorm_eq_zero.1 hx0
        have hy_eq : y = 0 := nnNorm_eq_zero.1 hy0
        simp [hx_eq, hy_eq]
      · exact IsUltrametricDist.nnNorm_add_eq_max_of_nnNorm_ne_nnNorm hxy
  exact ⟨horth.linearIndependent h0, hspan, horth⟩

/-- **Disjoint span-norm-set criterion**: in an ultrametric normed $\mathbb{Q}_p$-vector space, a
spanning family `α : ι → V` of nonzero vectors whose one-dimensional spans
`Submodule.span ℚ_[p] {α i}` have pairwise intersection `{0}` in norm sets is an orthogonal
basis. -/
theorem isOrthogonalBasis_of_disjoint_span_norm_sets {p : ℕ} [Fact p.Prime] {V ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V] {α : ι → V}
    (h0 : ∀ i, α i ≠ 0) (hspan : Submodule.span ℚ_[p] (Set.range α) = ⊤)
    (hdisj : ∀ i j, i ≠ j →
      {r : ℝ | ∃ v ∈ Submodule.span ℚ_[p] {α i}, ‖v‖ = r} ∩
        {r : ℝ | ∃ v ∈ Submodule.span ℚ_[p] {α j}, ‖v‖ = r} = {0}) :
    IsOrthogonalBasis ℚ_[p] α := by
  refine isOrthogonalBasis_of_pairwise_disjoint_norm_ranges h0 hspan fun i j hij ↦ ?_
  rw [Function.onFun, Set.disjoint_left]
  rintro r ⟨c₁, rfl⟩ ⟨c₂, hEq⟩
  have hmem_i : ‖(c₁ : ℚ_[p]) • α i‖ ∈
      {r : ℝ | ∃ v ∈ Submodule.span ℚ_[p] {α i}, ‖v‖ = r} :=
    ⟨(c₁ : ℚ_[p]) • α i, Submodule.smul_mem _ _ (Submodule.subset_span rfl), rfl⟩
  have hmem_j : ‖(c₁ : ℚ_[p]) • α i‖ ∈
      {r : ℝ | ∃ v ∈ Submodule.span ℚ_[p] {α j}, ‖v‖ = r} :=
    ⟨(c₂ : ℚ_[p]) • α j, Submodule.smul_mem _ _ (Submodule.subset_span rfl), hEq⟩
  have hzero : ‖(c₁ : ℚ_[p]) • α i‖ = 0 := by
    have hmem : ‖(c₁ : ℚ_[p]) • α i‖ ∈ ({0} : Set ℝ) := (hdisj i j hij) ▸ ⟨hmem_i, hmem_j⟩
    simpa using hmem
  have hne : (c₁ : ℚ_[p]) • α i ≠ 0 := smul_ne_zero c₁.ne_zero (h0 i)
  exact hne (norm_eq_zero.1 hzero)

end DisjointNormRanges

/-! ### 6. Integral-coordinate criterion over `ℤ_[p]` -/

section PadicIntCriterion

/-- **Integral-coordinate criterion for orthogonal families**: over a finite index type `ι`, a
family `α : ι → V` in an ultrametric normed $\mathbb{Q}_p$-vector space is orthogonal if and only
if `‖∑ i, (a i : ℚ_[p]) • α i‖ = max_i ‖(a i : ℚ_[p]) • α i‖` for every `a : ι → ℤ_[p]` having
at least one coordinate `a k = 1`. -/
theorem isOrthogonalFamily_iff_padicInt_one {p : ℕ} [Fact p.Prime] {V ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V] [Fintype ι]
    {α : ι → V} :
    IsOrthogonalFamily ℚ_[p] α ↔
      ∀ (a : ι → ℤ_[p]) (k : ι), a k = 1 →
        ‖∑ i, (a i : ℚ_[p]) • α i‖ =
          Finset.univ.sup' ⟨k, Finset.mem_univ k⟩ fun i ↦ ‖(a i : ℚ_[p]) • α i‖ := by
  refine ⟨fun hα a k _ ↦ hα.norm_sum_eq_sup' ⟨k, Finset.mem_univ k⟩ (fun i ↦ (a i : ℚ_[p])),
    fun h ↦ ?_⟩
  rw [isOrthogonalFamily_univ_iff]
  intro c
  by_cases hc : ∀ i, c i = 0
  · simp [hc]
  · push Not at hc
    obtain ⟨i₀, hi₀⟩ := hc
    have huniv : (Finset.univ : Finset ι).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
    obtain ⟨k, _, hk_max⟩ := Finset.exists_mem_eq_sup' huniv (fun i ↦ ‖c i‖)
    have hck_pos : 0 < ‖c k‖ := by
      have hle : ‖c i₀‖ ≤ ‖c k‖ := by
        rw [← hk_max]
        exact Finset.le_sup' (fun i ↦ ‖c i‖) (Finset.mem_univ i₀)
      exact lt_of_lt_of_le (norm_pos_iff.2 hi₀) hle
    have hck_ne : c k ≠ 0 := norm_pos_iff.1 hck_pos
    have hdiv_le : ∀ i, ‖c i / c k‖ ≤ 1 := fun i ↦ by
      rw [norm_div]
      refine div_le_one_of_le₀ ?_ (norm_nonneg _)
      rw [← hk_max]
      exact Finset.le_sup' (fun j ↦ ‖c j‖) (Finset.mem_univ i)
    let a : ι → ℤ_[p] := fun i ↦ Padic.lift (c i / c k) (hdiv_le i)
    have hak : a k = 1 := PadicInt.ext (by simp [a, div_self hck_ne])
    have ha_eq := h a k hak
    have hcoe_a : ∀ i, ((a i : ℤ_[p]) : ℚ_[p]) = c i / c k := fun _ ↦ rfl
    simp only [hcoe_a] at ha_eq
    have hscale : ∑ i, c i • α i = c k • ∑ i, (c i / c k) • α i := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, mul_div_cancel₀ _ hck_ne]
    refine Finset.sup_le fun i _ ↦ ?_
    have hle_sup : ‖(c i / c k) • α i‖ ≤ ‖∑ j, (c j / c k) • α j‖ := by
      rw [ha_eq]
      exact Finset.le_sup' (fun j ↦ ‖(c j / c k) • α j‖) (Finset.mem_univ i)
    have hnorm_i : ‖c i • α i‖ ≤ ‖∑ j, c j • α j‖ := by
      have hterm : ‖c i • α i‖ = ‖c k‖ * ‖(c i / c k) • α i‖ := by
        rw [← norm_smul, smul_smul, mul_div_cancel₀ _ hck_ne]
      rw [hterm, hscale, norm_smul (c k) (∑ i, (c i / c k) • α i)]
      exact mul_le_mul_of_nonneg_left hle_sup (norm_nonneg (c k))
    exact NNReal.coe_le_coe.1 hnorm_i

/-- **Integral-coordinate criterion for orthogonal bases**: a linearly independent spanning family
`α : ι → V` in an ultrametric normed $\mathbb{Q}_p$-vector space is an orthogonal basis if and
only if `‖∑ i, (a i : ℚ_[p]) • α i‖ = max_i ‖(a i : ℚ_[p]) • α i‖` for every `a : ι → ℤ_[p]`
having at least one coordinate `a k = 1`. -/
theorem isOrthogonalBasis_iff_padicInt_one {p : ℕ} [Fact p.Prime] {V ι : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V] [Fintype ι]
    {α : ι → V} (hli : LinearIndependent ℚ_[p] α)
    (hspan : Submodule.span ℚ_[p] (Set.range α) = ⊤) :
    IsOrthogonalBasis ℚ_[p] α ↔
      ∀ (a : ι → ℤ_[p]) (k : ι), a k = 1 →
        ‖∑ i, (a i : ℚ_[p]) • α i‖ =
          Finset.univ.sup' ⟨k, Finset.mem_univ k⟩ fun i ↦ ‖(a i : ℚ_[p]) • α i‖ := by
  rw [isOrthogonalBasis_def, ← isOrthogonalFamily_iff_padicInt_one]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hli, hspan, h⟩⟩

end PadicIntCriterion

/-! ### 7. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Positive non-vacuity witness**: for every prime `p` and `n > 0`, `Fin n → ℚ_[p]` is
nontrivial and the standard unit basis vectors form an orthogonal basis. -/
theorem exists_nontrivial_padic_orthogonalBasis (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) :
    Nontrivial (Fin n → ℚ_[p]) ∧ ∃ α : Fin n → Fin n → ℚ_[p], IsOrthogonalBasis ℚ_[p] α := by
  classical
  have hne : NeZero n := ⟨hn.ne'⟩
  refine ⟨inferInstance, fun i ↦ Pi.single i (1 : ℚ_[p]), ?_, ?_, ?_⟩
  · exact Pi.linearIndependent_single_one (Fin n) ℚ_[p]
  · have h := (Pi.basisFun ℚ_[p] (Fin n)).span_eq
    have hcoe : (⇑(Pi.basisFun ℚ_[p] (Fin n))) = fun i ↦ Pi.single i (1 : ℚ_[p]) := by
      ext i j
      simp [Pi.basisFun_apply]
    rwa [hcoe] at h
  · rw [isOrthogonalFamily_univ_iff]
    intro a
    refine Finset.sup_le fun i _ ↦ ?_
    let s : Fin n → ℚ_[p] := ∑ j : Fin n, a j • Pi.single j (1 : ℚ_[p])
    have hsingle : s i = a i := by
      simp [s, Finset.sum_apply, Pi.single_apply]
    have hnorm_i : ‖a i • Pi.single i (1 : ℚ_[p])‖ = ‖a i‖ := by
      rw [norm_smul, Pi.norm_single, norm_one, mul_one]
    have hle : ‖a i‖ ≤ ‖s‖ := by
      rw [← hsingle]
      exact norm_le_pi_norm s i
    exact NNReal.coe_le_coe.1 (hnorm_i.le.trans hle)

/-- **Negative sharpness witness**: in `Fin 2 → ℚ_[p]`, the vectors `(1, 0)` and `(1, p)` are
`ℚ_[p]`-linearly independent and span the entire space, yet fail to form an orthogonal basis
because `‖(1, p) - (1, 0)‖ = ‖(0, p)‖ = p⁻¹ < 1 = max ‖(1, 0)‖ ‖(1, p)‖`. -/
private theorem not_isOrthogonalBasis_padic_two_witness (p : ℕ) [Fact p.Prime] :
    let α : Fin 2 → Fin 2 → ℚ_[p] := ![![(1 : ℚ_[p]), 0], ![(1 : ℚ_[p]), (p : ℚ_[p])]]
    LinearIndependent ℚ_[p] α ∧ Submodule.span ℚ_[p] (Set.range α) = ⊤ ∧
      ¬ IsOrthogonalBasis ℚ_[p] α := by
  classical
  intro α
  have hp_one : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hli : LinearIndependent ℚ_[p] α := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc0 : c 0 + c 1 = 0 := by
      have h0 := congr_fun hc 0
      simpa [α] using h0
    have hc1 : c 1 * (p : ℚ_[p]) = 0 := by
      have h1 := congr_fun hc 1
      simpa [α] using h1
    have hc1_eq : c 1 = 0 := (mul_eq_zero.1 hc1).resolve_right hp_ne
    have hc0_eq : c 0 = 0 := by simpa [hc1_eq] using hc0
    fin_cases i <;> simp [hc0_eq, hc1_eq]
  have hspan : Submodule.span ℚ_[p] (Set.range α) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_fin_fun]
  refine ⟨hli, hspan, fun horth ↦ ?_⟩
  have hcomb := horth.norm_sum_eq_sup' Finset.univ_nonempty ![-1, 1]
  have hdiff : (∑ i : Fin 2, (![-1, 1] : Fin 2 → ℚ_[p]) i • α i) =
      ![(0 : ℚ_[p]), (p : ℚ_[p])] := by
    ext i
    fin_cases i <;> simp [α]
  have hnorm_diff : ‖(∑ i : Fin 2, (![-1, 1] : Fin 2 → ℚ_[p]) i • α i)‖ = (p : ℝ)⁻¹ := by
    rw [hdiff]
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      fin_cases i
      · simp
      · simp [Padic.norm_p]
    · have h1 := norm_le_pi_norm ![(0 : ℚ_[p]), (p : ℚ_[p])] 1
      simpa [Padic.norm_p] using h1
  have hnorm_zero : ‖(![(-1 : ℚ_[p]), 1] 0) • α 0‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i <;> simp [α]
    · have h0 := norm_le_pi_norm ((![(-1 : ℚ_[p]), 1] 0) • α 0) 0
      simpa [α] using h0
  have hsup_ge : (1 : ℝ) ≤
      Finset.univ.sup' Finset.univ_nonempty
        fun i : Fin 2 ↦ ‖(![(-1 : ℚ_[p]), 1] i) • α i‖ := by
    rw [← hnorm_zero]
    exact Finset.le_sup' (fun i : Fin 2 ↦ ‖(![(-1 : ℚ_[p]), 1] i) • α i‖) (Finset.mem_univ 0)
  rw [hnorm_diff] at hcomb
  exact not_lt_of_ge (hcomb ▸ hsup_ge) (inv_lt_one_of_one_lt₀ hp_one)

end Witnesses

end PaperLib.Ultrametric
