/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.FlagVarieties.CompleteFlag
public import PaperLib.RepresentationTheory.NilpotentOrbit.GrothendieckSpringer
public import PaperLib.RepresentationTheory.Quiver.RepresentationSpace
public import PaperLib.RepresentationTheory.Quiver.WeightLattice
public import PaperLib.RepresentationTheory.HeckeAlgebra.QuiverHecke.Presentation
public import TauCeti.RepresentationTheory.Quiver.FiniteRepType.Gabriel

/-!
# Quiver Compositions, Strictly Stable Partial Quiver Flags, and Quiver Classification

This module develops quiver compositions, strictly stable partial quiver flags, the quiver
Springer resolution incidence locus, and Dynkin / cyclic affine type-`A` quiver predicates under
standard Lean axioms:

1. **Quiver compositions (`PaperLib.RepresentationTheory.QuiverComposition`)**: ordered lists of
   nonzero step dimension vectors summing pointwise to `d : V → ℕ`, partial dimension vectors
   `partialDim`, complete compositions `IsCompleteComposition` (`Compf(d)`), and the bijection
   `completeCompositionEquivWeightFiber` onto `QuiverHecke.weightFiber (Quiver.totalDim d) d`.
2. **Partial quiver flags and strict stability (`PaperLib.RepresentationTheory.PartialQuiverFlag`,
   `PaperLib.RepresentationTheory.IsStrictlyStableFlag`)**: vertexwise monotone subspace chains of
   dimensions `partialDim c j i` with base-change `TauCeti.GaugeGroup` action, strict stability
   `ρ_a(V_i^{j+1}) ⊆ V_l^j`, path-nilpotency along paths of length at least `c.steps.length`,
   strict stabilizer submodules `strictStabilizerSubmodule`, flag fibers `StrictQuiverFlagFiber`,
   and the quiver flag Springer resolution locus `QuiverFlagResolutionPoint` with its fiber
   equivalence `strictQuiverFlagFiberEquivResolutionFiber`.
3. **Dynkin and cyclic affine type-`A` quivers (`PaperLib.RepresentationTheory.IsDynkinQuiver`,
   `PaperLib.RepresentationTheory.IsCyclicAffineTypeAQuiver`)**: Gabriel's Tits-form equivalence
   `isDynkinQuiver_iff_titsForm_posDef` and positive/negative witnesses on `TauCeti.Quiver.OneLoop`
   and `TauCeti.Quiver.Kronecker Unit`.

## Main definitions

- `PaperLib.RepresentationTheory.QuiverComposition`,
  `PaperLib.RepresentationTheory.QuiverComposition.partialDim`,
  `PaperLib.RepresentationTheory.IsCompleteComposition`,
  `PaperLib.RepresentationTheory.stepVertex`,
  `PaperLib.RepresentationTheory.completeCompositionEquivWeightFiber`
- `PaperLib.RepresentationTheory.PartialQuiverFlag`,
  `PaperLib.RepresentationTheory.PartialQuiverFlag.toPartialFlag`,
  `PaperLib.RepresentationTheory.PartialQuiverFlag.stdFlag`,
  `PaperLib.RepresentationTheory.IsStrictlyStableFlag`,
  `PaperLib.RepresentationTheory.strictStabilizerSubmodule`,
  `PaperLib.RepresentationTheory.StrictQuiverFlagFiber`,
  `PaperLib.RepresentationTheory.QuiverFlagResolutionPoint`,
  `PaperLib.RepresentationTheory.strictQuiverFlagFiberEquivResolutionFiber`
- `PaperLib.RepresentationTheory.IsDynkinQuiver`,
  `PaperLib.RepresentationTheory.IsCyclicAffineTypeAQuiver`

## Main results

- `PaperLib.RepresentationTheory.QuiverComposition.partialDim_zero`,
  `PaperLib.RepresentationTheory.QuiverComposition.partialDim_last`,
  `PaperLib.RepresentationTheory.QuiverComposition.partialDim_succ`,
  `PaperLib.RepresentationTheory.QuiverComposition.monotone_partialDim`,
  `PaperLib.RepresentationTheory.IsCompleteComposition.length_eq_totalDim`,
  `PaperLib.RepresentationTheory.existsUnique_single_of_totalDim_eq_one`
- `PaperLib.RepresentationTheory.isStrictlyStableFlag_zero`,
  `PaperLib.RepresentationTheory.isStrictlyStableFlag_smul_iff`,
  `PaperLib.RepresentationTheory.IsStrictlyStableFlag.evalPath_map_le`,
  `PaperLib.RepresentationTheory.IsStrictlyStableFlag.evalPath_eq_zero_of_length_ge`
- `PaperLib.RepresentationTheory.isDynkinQuiver_iff_titsForm_posDef`,
  `PaperLib.RepresentationTheory.isCyclicAffineTypeAQuiver_oneLoop`,
  `PaperLib.RepresentationTheory.not_isDynkinQuiver_oneLoop`,
  `PaperLib.RepresentationTheory.isDynkinQuiver_kronecker_unit`,
  `PaperLib.RepresentationTheory.not_isCyclicAffineTypeAQuiver_kronecker_unit`

## References

- N. Chriss and V. Ginzburg, *Representation Theory and Complex Geometry*, Birkhäuser Boston, 2009,
  DOI: `10.1007/978-0-8176-4938-8`.
- M. Auslander, I. Reiten, and S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  Studies in Advanced Mathematics **36**, Cambridge University Press, 1995,
  DOI: `10.1017/cbo9780511623608`.
- C. Stroppel and B. Webster, *Quiver Schur algebras and q-Fock space*, preprint,
  `arXiv:1110.1115`, 2011.
-/

public section

/-! ### Quiver compositions and strictly stable quiver flags -/

namespace PaperLib.RepresentationTheory

open TauCeti QuiverHecke

section QuiverCompositions

/-- A composition `c ∈ Comp(d)` of a dimension vector `d : V → ℕ` is an ordered list of nonzero
step dimension vectors summing pointwise to `d`. -/
@[ext]
structure QuiverComposition {V : Type*} (d : V → ℕ) where
  /-- Ordered list of nonzero step dimension vectors. -/
  steps : List (V → ℕ)
  /-- Each step dimension vector is nonzero. -/
  step_ne_zero : ∀ s ∈ steps, s ≠ 0
  /-- The step dimension vectors sum pointwise to `d`. -/
  sum_eq : steps.sum = d

namespace QuiverComposition

variable {V : Type*} {d : V → ℕ}

/-- Pointwise sum of the step dimension vectors at vertex `i : V` equals `d i`. -/
theorem sum_steps_apply (c : QuiverComposition d) (i : V) :
    (c.steps.map fun s ↦ s i).sum = d i := by
  have h := congrFun c.sum_eq i
  have hsum : ∀ l : List (V → ℕ), l.sum i = (l.map fun s ↦ s i).sum := fun l ↦ by
    induction l with
    | nil => rfl
    | cons a t ih => simp [ih]
  rwa [hsum] at h

/-- Partial dimension vector `partialDim c j` after `j` steps (`0 ≤ j ≤ c.steps.length`). -/
def partialDim (c : QuiverComposition d) (j : Fin (c.steps.length + 1)) (i : V) : ℕ :=
  ((c.steps.take j.val).map fun s ↦ s i).sum

/-- Definitional unfolding of `PaperLib.RepresentationTheory.QuiverComposition.partialDim`. -/
theorem partialDim_def (c : QuiverComposition d) (j : Fin (c.steps.length + 1)) (i : V) :
    c.partialDim j i = ((c.steps.take j.val).map fun s ↦ s i).sum := by
  rfl

/-- At `j = 0`, `c.partialDim 0 i = 0`. -/
@[simp, grind =]
theorem partialDim_zero (c : QuiverComposition d) (i : V) : c.partialDim 0 i = 0 := by
  simp [partialDim_def]

/-- At `j = Fin.last c.steps.length`, `c.partialDim (Fin.last _) i = d i`. -/
@[simp, grind =]
theorem partialDim_last (c : QuiverComposition d) (i : V) :
    c.partialDim (Fin.last c.steps.length) i = d i := by
  rw [partialDim_def, Fin.val_last, List.take_length]
  exact c.sum_steps_apply i

/-- Successive partial dimensions satisfy `partialDim c j.succ i = partialDim c j.castSucc i +
c.steps[j.val] i`. -/
@[simp, grind =]
theorem partialDim_succ (c : QuiverComposition d) (j : Fin c.steps.length) (i : V) :
    c.partialDim j.succ i = c.partialDim j.castSucc i + c.steps[j.val] i := by
  rw [partialDim_def, Fin.val_succ, List.take_succ_eq_append_getElem j.isLt, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]
  rfl

/-- Partial dimensions are monotone in the step index `j`. -/
theorem monotone_partialDim (c : QuiverComposition d) (i : V) :
    Monotone (fun j ↦ c.partialDim j i) := by
  have hstep : ∀ k : Fin c.steps.length,
      c.partialDim k.castSucc i ≤ c.partialDim k.succ i := fun k ↦ by
    rw [partialDim_succ]; exact Nat.le_add_right _ _
  exact Fin.monotone_iff_le_succ.mpr hstep

/-- Every partial dimension `c.partialDim j i` is bounded above by `d i`. -/
theorem partialDim_le (c : QuiverComposition d) (j : Fin (c.steps.length + 1)) (i : V) :
    c.partialDim j i ≤ d i := by
  simpa [partialDim_last] using c.monotone_partialDim i (Fin.le_last j)

end QuiverComposition

section CompleteComposition

variable {V : Type*} [Fintype V]

/-- A quiver composition `c` of `d : V → ℕ` is *complete* (`Compf(d)`) if every step dimension
vector has total dimension `1`. -/
def IsCompleteComposition {d : V → ℕ} (c : QuiverComposition d) : Prop :=
  ∀ s ∈ c.steps, _root_.Quiver.totalDim s = 1

/-- Definitional unfolding of `PaperLib.RepresentationTheory.IsCompleteComposition`. -/
theorem isCompleteComposition_def {d : V → ℕ} (c : QuiverComposition d) :
    IsCompleteComposition c = (∀ s ∈ c.steps, _root_.Quiver.totalDim s = 1) := by
  rfl

/-- Characterization of `PaperLib.RepresentationTheory.IsCompleteComposition`. -/
@[grind =]
theorem isCompleteComposition_iff {d : V → ℕ} (c : QuiverComposition d) :
    IsCompleteComposition c ↔ ∀ s ∈ c.steps, _root_.Quiver.totalDim s = 1 :=
  Iff.rfl

private lemma totalDim_list_sum (l : List (V → ℕ)) :
    _root_.Quiver.totalDim l.sum = (l.map _root_.Quiver.totalDim).sum := by
  induction l with
  | nil => simp [_root_.Quiver.totalDim_def]
  | cons a t ih =>
    rw [List.sum_cons, _root_.Quiver.totalDim_add, List.map_cons, List.sum_cons, ih]

/-- Any complete composition of `d` has length equal to `Quiver.totalDim d`. -/
theorem IsCompleteComposition.length_eq_totalDim {d : V → ℕ} {c : QuiverComposition d}
    (hc : IsCompleteComposition c) :
    c.steps.length = _root_.Quiver.totalDim d := by
  have hsum : _root_.Quiver.totalDim d = (c.steps.map _root_.Quiver.totalDim).sum := by
    have h := totalDim_list_sum c.steps
    rwa [c.sum_eq] at h
  have hones : c.steps.map _root_.Quiver.totalDim = List.replicate c.steps.length 1 :=
    List.eq_replicate_iff.mpr ⟨by simp, fun x hx ↦ by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
      exact hc s hs⟩
  rw [hones, List.sum_replicate, smul_eq_mul, mul_one] at hsum
  exact hsum.symm

section WeightFiberBijection

variable [DecidableEq V]

/-- Every step vector of total dimension `1` is the indicator of a unique vertex. -/
theorem existsUnique_single_of_totalDim_eq_one {s : V → ℕ}
    (hs : _root_.Quiver.totalDim s = 1) :
    ∃! v : V, s = fun i ↦ if i = v then 1 else 0 := by
  have hsum : ∑ i : V, s i = 1 := by rwa [← _root_.Quiver.totalDim_apply]
  have hpos : ∃ v : V, 0 < s v := by
    by_contra h0
    push Not at h0
    have hz : ∑ i : V, s i = 0 := Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (h0 i)
    omega
  obtain ⟨v, hv⟩ := hpos
  have hle : s v ≤ ∑ i : V, s i :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
  have hv1 : s v = 1 := by omega
  have hrest : ∀ i : V, i ≠ v → s i = 0 := fun i hi ↦ by
    have h2 : s i + s v ≤ ∑ x : V, s x :=
      Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ v) hi
    omega
  refine ⟨v, funext fun i ↦ ?_, fun v' hv' ↦ ?_⟩
  · split_ifs with h
    · subst h; exact hv1
    · exact hrest i h
  · by_contra hne
    have h0 := congrFun hv' v
    rw [ite_eq_right (Ne.symm hne), hv1] at h0
    omega

private lemma list_sum_map_eq_fin_sum {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ k : Fin l.length, f l[k.val] := by
  have hofFn : List.ofFn (fun k : Fin l.length ↦ f l[k.val]) = l.map f := by
    refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ by simp
  rw [← hofFn, List.sum_ofFn]

/-- Canonical vertex index of a single unit step in a complete quiver composition. -/
noncomputable def stepVertex {d : V → ℕ}
    (c : {c : QuiverComposition d // IsCompleteComposition c}) (k : Fin c.1.steps.length) : V :=
  Classical.choose
    (existsUnique_single_of_totalDim_eq_one (c.2 c.1.steps[k.val] (List.getElem_mem _)))

/-- The `k`-th step vector of a complete quiver composition is the indicator of `stepVertex c k`. -/
theorem stepVertex_spec {d : V → ℕ}
    (c : {c : QuiverComposition d // IsCompleteComposition c}) (k : Fin c.1.steps.length) :
    c.1.steps[k.val] = fun i ↦ if i = stepVertex c k then 1 else 0 :=
  (Classical.choose_spec (existsUnique_single_of_totalDim_eq_one
    (c.2 c.1.steps[k.val] (List.getElem_mem _)))).1

/-- Uniqueness of `stepVertex c k`: if the `k`-th step vector is the indicator of `v`, then
`stepVertex c k = v`. -/
theorem stepVertex_eq_of_eq {d : V → ℕ}
    (c : {c : QuiverComposition d // IsCompleteComposition c}) (k : Fin c.1.steps.length) (v : V)
    (hv : c.1.steps[k.val] = fun i ↦ if i = v then 1 else 0) :
    stepVertex c k = v :=
  ((Classical.choose_spec (existsUnique_single_of_totalDim_eq_one
    (c.2 c.1.steps[k.val] (List.getElem_mem _)))).2 v hv).symm

/-- Bijection between complete compositions `{c : QuiverComposition d // IsCompleteComposition c}`
and the KLR weight fiber `QuiverHecke.weightFiber (totalDim d) d`. -/
noncomputable def completeCompositionEquivWeightFiber (d : V → ℕ) :
    {c : QuiverComposition d // IsCompleteComposition c} ≃
      QuiverHecke.weightFiber (_root_.Quiver.totalDim d) d where
  toFun c :=
    ⟨fun k ↦ stepVertex c (k.cast c.2.length_eq_totalDim.symm), by
      rw [QuiverHecke.mem_weightFiber_iff]
      ext i
      rw [QuiverHecke.wordWeight_apply]
      have hlen : c.1.steps.length = _root_.Quiver.totalDim d := c.2.length_eq_totalDim
      have hstep : ∀ k : Fin c.1.steps.length,
          (if stepVertex c k = i then (1 : ℕ) else 0) = c.1.steps[k.val] i := fun k ↦ by
        have hch := congrFun (stepVertex_spec c k) i
        simpa [eq_comm] using hch.symm
      have hsum_eq := c.1.sum_steps_apply i
      rw [list_sum_map_eq_fin_sum] at hsum_eq
      rw [← hsum_eq, Finset.card_eq_sum_ones, Finset.sum_filter]
      refine Fintype.sum_equiv (Fin.castOrderIso hlen.symm).toEquiv _
        (fun k ↦ c.1.steps[k.val] i) fun k ↦ ?_
      exact hstep (Fin.cast hlen.symm k)⟩
  invFun w :=
    ⟨{ steps := List.ofFn fun k : Fin (_root_.Quiver.totalDim d) ↦
         fun i ↦ if i = w.1 k then 1 else 0
       step_ne_zero := fun s hs h0 ↦ by
         obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
         have hk := congrFun h0 (w.1 k)
         simp at hk
       sum_eq := funext fun i ↦ by
         have hmap : ((List.ofFn fun k : Fin (_root_.Quiver.totalDim d) ↦
             fun j ↦ if j = w.1 k then 1 else 0).sum i) =
               ∑ k : Fin (_root_.Quiver.totalDim d), if i = w.1 k then 1 else 0 := by
           simp [List.sum_ofFn, Finset.sum_apply]
         rw [hmap]
         have hw := QuiverHecke.mem_weightFiber_iff.mp w.2
         have hwi := congrFun hw i
         rw [QuiverHecke.wordWeight_apply, Finset.card_filter] at hwi
         simpa [eq_comm] using hwi },
      fun s hs ↦ by
        obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
        rw [_root_.Quiver.totalDim_apply]
        simp⟩
  left_inv c := by
    ext1
    apply QuiverComposition.ext
    have hlen : c.1.steps.length = _root_.Quiver.totalDim d := c.2.length_eq_totalDim
    refine List.ext_getElem (by simp [hlen]) fun m hm1 hm2 ↦ ?_
    simp only [List.getElem_ofFn]
    exact (stepVertex_spec c ⟨m, hm2⟩).symm
  right_inv w := by
    refine Subtype.ext (funext fun k ↦ ?_)
    have hlen : (List.ofFn fun j : Fin (_root_.Quiver.totalDim d) ↦
        fun i ↦ if i = w.1 j then 1 else 0).length = _root_.Quiver.totalDim d := by simp
    refine stepVertex_eq_of_eq _ (k.cast hlen.symm) (w.1 k) ?_
    simp [List.getElem_ofFn]

/-- Evaluation of `completeCompositionEquivWeightFiber` at a strand index `k`. -/
@[simp, grind =]
theorem completeCompositionEquivWeightFiber_apply (d : V → ℕ)
    (c : {c : QuiverComposition d // IsCompleteComposition c})
    (k : Fin (_root_.Quiver.totalDim d)) :
    (completeCompositionEquivWeightFiber d c).1 k =
      stepVertex c (k.cast c.2.length_eq_totalDim.symm) := by
  rfl

/-- Underlying step list of `(completeCompositionEquivWeightFiber d).symm w`. -/
@[simp, grind =]
theorem completeCompositionEquivWeightFiber_symm_steps (d : V → ℕ)
    (w : QuiverHecke.weightFiber (_root_.Quiver.totalDim d) d) :
    ((completeCompositionEquivWeightFiber d).symm w).1.steps =
      List.ofFn fun k : Fin (_root_.Quiver.totalDim d) ↦ fun i ↦ if i = w.1 k then 1 else 0 := by
  rfl

end WeightFiberBijection

end CompleteComposition

end QuiverCompositions

/-! ### Partial quiver flags, strict stability, and Springer resolution points -/

section QuiverFlags

/-- A partial quiver flag of composition `c : QuiverComposition d` in the coordinate space
`∀ i, Fin (d i) → k` over a division ring `k` is a family of monotone subspace chains
`subspace i : Fin (c.steps.length + 1) → Submodule k (Fin (d i) → k)` starting at `⊥`, ending at
`⊤`, and having dimensions `c.partialDim j i`. -/
@[ext]
structure PartialQuiverFlag (k : Type*) [DivisionRing k] {V : Type*} {d : V → ℕ}
    (c : QuiverComposition d) where
  /-- The `j`-th subspace at vertex `i` (`0 ≤ j ≤ c.steps.length`). -/
  subspace : ∀ i : V, Fin (c.steps.length + 1) → Submodule k (Fin (d i) → k)
  /-- Initial subspace is `⊥` at every vertex. -/
  subspace_zero : ∀ i : V, subspace i 0 = ⊥
  /-- Terminal subspace is `⊤` at every vertex. -/
  subspace_last : ∀ i : V, subspace i (Fin.last c.steps.length) = ⊤
  /-- Monotonicity along the filtration at every vertex. -/
  mono : ∀ i : V, Monotone (subspace i)
  /-- Exact dimension `dim_k(V_i^j) = c.partialDim j i` at every vertex and step. -/
  finrank_subspace : ∀ (i : V) (j : Fin (c.steps.length + 1)),
    Module.finrank k (subspace i j) = c.partialDim j i

namespace PartialQuiverFlag

section DivisionRing

variable {k : Type*} [DivisionRing k] {V : Type*} {d : V → ℕ} {c : QuiverComposition d}

attribute [simp] subspace_zero subspace_last finrank_subspace

/-- Every vertex chain of a `PartialQuiverFlag` satisfies `Module.IsPartialFlag`. -/
theorem isPartialFlag (F : PartialQuiverFlag k c) (i : V) :
    Module.IsPartialFlag (fun j ↦ c.partialDim j i) (F.subspace i) :=
  ⟨inferInstance, F.mono i, F.finrank_subspace i⟩

/-- Bundled `Module.PartialFlag` at vertex `i : V`. -/
def toPartialFlag (F : PartialQuiverFlag k c) (i : V) :
    Module.PartialFlag k (fun j ↦ c.partialDim j i) (Fin (d i) → k) where
  subspace := F.subspace i
  finiteDimensional := inferInstance
  mono := F.mono i
  finrank_subspace := F.finrank_subspace i

/-- Definitional unfolding of `PaperLib.RepresentationTheory.PartialQuiverFlag.toPartialFlag`. -/
theorem toPartialFlag_def (F : PartialQuiverFlag k c) (i : V) :
    F.toPartialFlag i = ⟨F.subspace i, inferInstance, F.mono i, F.finrank_subspace i⟩ := by
  rfl

/-- Subspace of `F.toPartialFlag i` at index `j`. -/
@[simp, grind =]
theorem toPartialFlag_subspace (F : PartialQuiverFlag k c) (i : V)
    (j : Fin (c.steps.length + 1)) :
    (F.toPartialFlag i).subspace j = F.subspace i j := by
  rfl

variable (k) in
/-- Standard coordinate partial quiver flag of composition `c`, whose `(i, j)`-subspace is the
span of the first `c.partialDim j i` standard basis vectors of `Fin (d i) → k`. -/
noncomputable def stdFlag (c : QuiverComposition d) : PartialQuiverFlag k c where
  subspace i j :=
    (Module.stdCompleteFlag k (d i)).subspace ⟨c.partialDim j i,
      Nat.lt_succ_of_le (c.partialDim_le j i)⟩
  subspace_zero i := by simp
  subspace_last i := by
    simp only [QuiverComposition.partialDim_last]
    exact (Module.stdCompleteFlag k (d i)).subspace_last
  mono i a b hab :=
    (Module.stdCompleteFlag k (d i)).mono (Fin.mk_le_mk.mpr (c.monotone_partialDim i hab))
  finrank_subspace i j := by
    rw [(Module.stdCompleteFlag k (d i)).finrank_subspace]

variable (k) in
/-- Subspace of `PartialQuiverFlag.stdFlag k c` at vertex `i` and step index `j`. -/
@[simp, grind =]
theorem stdFlag_subspace (c : QuiverComposition d) (i : V) (j : Fin (c.steps.length + 1)) :
    (stdFlag k c).subspace i j =
      (Module.stdCompleteFlag k (d i)).subspace ⟨c.partialDim j i,
        Nat.lt_succ_of_le (c.partialDim_le j i)⟩ := by
  rfl

/-- `PartialQuiverFlag` is canonically inhabited by `PartialQuiverFlag.stdFlag`. -/
noncomputable instance instInhabited : Inhabited (PartialQuiverFlag k c) :=
  ⟨stdFlag k c⟩

end DivisionRing

section FieldGaugeAction

variable {k : Type*} [Field k] {V : Type*} {d : V → ℕ} {c : QuiverComposition d}

/-- Base-change action of the vertex gauge group `TauCeti.GaugeGroup k (fun i ↦ Fin (d i) → k)`
on `PartialQuiverFlag k c`. -/
instance instSMulGaugeGroup :
    SMul (GaugeGroup k (fun i ↦ Fin (d i) → k)) (PartialQuiverFlag k c) where
  smul g F :=
    { subspace := fun i j ↦ (F.subspace i j).map (g i).toLinearMap
      subspace_zero := fun i ↦ by simp
      subspace_last := fun i ↦ by simp [LinearMap.range_eq_top.mpr (g i).surjective]
      mono := fun i _ _ hij ↦ Submodule.map_mono (F.mono i hij)
      finrank_subspace := fun i j ↦
        ((g i).finrank_map_eq (F.subspace i j)).trans (F.finrank_subspace i j) }

/-- Subspace formula for `g • F` under the gauge group action. -/
@[simp, grind =]
theorem smul_subspace (g : GaugeGroup k (fun i ↦ Fin (d i) → k)) (F : PartialQuiverFlag k c)
    (i : V) (j : Fin (c.steps.length + 1)) :
    (g • F).subspace i j = (F.subspace i j).map (g i).toLinearMap := by
  rfl

/-- Multiplicative left action of `TauCeti.GaugeGroup` on `PartialQuiverFlag k c`. -/
instance instMulActionGaugeGroup :
    MulAction (GaugeGroup k (fun i ↦ Fin (d i) → k)) (PartialQuiverFlag k c) where
  one_smul F := by ext i j x; simp
  mul_smul g₁ g₂ F := by
    ext i j x
    simp only [smul_subspace, Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(g₂ i) y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, rfl⟩

end FieldGaugeAction

end PartialQuiverFlag

section StrictStability

variable {k V : Type*} [Field k] [Quiver V] {d : V → ℕ} {c : QuiverComposition d}

/-- A partial quiver flag `F` is *strictly stable* under a representation
`ρ : TauCeti.dimensionRepSpace k V d` if `ρ_a(V_i^{j+1}) ⊆ V_l^j` for every arrow `a : i ⟶ l`
and every step index `j : Fin c.steps.length`. -/
def IsStrictlyStableFlag (ρ : dimensionRepSpace k V d) (F : PartialQuiverFlag k c) : Prop :=
  ∀ (i l : V) (a : i ⟶ l) (j : Fin c.steps.length),
    (F.subspace i j.succ).map (ρ i l a) ≤ F.subspace l j.castSucc

/-- Definitional unfolding of `PaperLib.RepresentationTheory.IsStrictlyStableFlag`. -/
theorem isStrictlyStableFlag_def (ρ : dimensionRepSpace k V d) (F : PartialQuiverFlag k c) :
    IsStrictlyStableFlag ρ F =
      ∀ (i l : V) (a : i ⟶ l) (j : Fin c.steps.length),
        (F.subspace i j.succ).map (ρ i l a) ≤ F.subspace l j.castSucc := by
  rfl

/-- Characterization of `PaperLib.RepresentationTheory.IsStrictlyStableFlag`. -/
@[grind =]
theorem isStrictlyStableFlag_iff (ρ : dimensionRepSpace k V d) (F : PartialQuiverFlag k c) :
    IsStrictlyStableFlag ρ F ↔
      ∀ (i l : V) (a : i ⟶ l) (j : Fin c.steps.length),
        (F.subspace i j.succ).map (ρ i l a) ≤ F.subspace l j.castSucc :=
  Iff.rfl

/-- The zero quiver representation strictly stabilizes every partial quiver flag. -/
theorem isStrictlyStableFlag_zero (F : PartialQuiverFlag k c) :
    IsStrictlyStableFlag (0 : dimensionRepSpace k V d) F := by
  intro i l a j
  rw [RepSpace.zero_apply, Submodule.map_zero]
  exact bot_le

/-- Strict stability is invariant under simultaneous vertex gauge transformations. -/
theorem isStrictlyStableFlag_smul_iff (g : GaugeGroup k (fun i ↦ Fin (d i) → k))
    (ρ : dimensionRepSpace k V d) (F : PartialQuiverFlag k c) :
    IsStrictlyStableFlag (g • ρ) (g • F) ↔ IsStrictlyStableFlag ρ F := by
  have himg (i l : V) (a : i ⟶ l) (j : Fin c.steps.length) :
      ((g • F).subspace i j.succ).map ((g • ρ) i l a) =
        ((F.subspace i j.succ).map (ρ i l a)).map (g l).toLinearMap := by
    rw [PartialQuiverFlag.smul_subspace, RepSpace.gaugeSmul_apply, Submodule.map_comp,
      Submodule.map_comp, ← Submodule.map_comp (g i).toLinearMap (g i).symm.toLinearMap]
    have hid : (g i).symm.toLinearMap.comp (g i).toLinearMap = LinearMap.id :=
      LinearMap.ext fun v ↦ (g i).symm_apply_apply v
    rw [hid, Submodule.map_id]
  refine ⟨fun h i l a j ↦ ?_, fun h i l a j ↦ ?_⟩
  · have hle := h i l a j
    rw [himg, PartialQuiverFlag.smul_subspace] at hle
    intro y hy
    have hmem : (g l) y ∈ (F.subspace l j.castSucc).map (g l).toLinearMap :=
      hle (Submodule.mem_map_of_mem hy)
    rcases hmem with ⟨z, hz, hzy⟩
    exact (g l).injective hzy ▸ hz
  · rw [himg, PartialQuiverFlag.smul_subspace]
    exact Submodule.map_mono (h i l a j)

/-- Along any quiver path `p : Quiver.Path i l` of length `m`, a strictly stable flag satisfies
`ρ(p)(V_i^r) ⊆ V_l^j` whenever `r ≤ j + m`. -/
theorem IsStrictlyStableFlag.evalPath_map_le {ρ : dimensionRepSpace k V d}
    {F : PartialQuiverFlag k c} (hF : IsStrictlyStableFlag ρ F) :
    ∀ {i l : V} (p : _root_.Quiver.Path i l) (j r : Fin (c.steps.length + 1)),
      r.val ≤ j.val + p.length →
        (F.subspace i r).map (ρ.evalPath p) ≤ F.subspace l j := by
  intro i l p
  induction p with
  | nil =>
    intro j r hle
    rw [RepSpace.evalPath_nil, Submodule.map_id]
    exact F.mono i (Fin.mk_le_mk.mpr hle)
  | @cons m l' p a ih =>
    intro j r hle
    rw [_root_.Quiver.Path.length_cons] at hle
    by_cases htop : j.val = c.steps.length
    · have hjlast : j = Fin.last c.steps.length := Fin.ext htop
      rw [hjlast, F.subspace_last l']
      exact le_top
    · have hjl : j.val < c.steps.length := lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) htop
      let j₀ : Fin c.steps.length := ⟨j.val, hjl⟩
      have h1 : (F.subspace i r).map (ρ.evalPath p) ≤ F.subspace m j₀.succ :=
        ih j₀.succ r (by simp [j₀]; omega)
      rw [RepSpace.evalPath_cons, Submodule.map_comp]
      have hstep := hF m l' a j₀
      have hj0 : j₀.castSucc = j := Fin.ext rfl
      rw [hj0] at hstep
      exact (Submodule.map_mono h1).trans hstep

/-- If `F` is strictly `ρ`-stable, then `ρ` vanishes along every quiver path of length at least
`c.steps.length` (in particular, `ρ` is path-nilpotent). -/
theorem IsStrictlyStableFlag.evalPath_eq_zero_of_length_ge {ρ : dimensionRepSpace k V d}
    {F : PartialQuiverFlag k c} (hF : IsStrictlyStableFlag ρ F) {i l : V}
    (p : _root_.Quiver.Path i l) (hp : c.steps.length ≤ p.length) :
    ρ.evalPath p = 0 := by
  have htop : (⊤ : Submodule k (Fin (d i) → k)).map (ρ.evalPath p) ≤ ⊥ := by
    rw [← F.subspace_last i, ← F.subspace_zero l]
    exact hF.evalPath_map_le p 0 (Fin.last c.steps.length) (by simpa using hp)
  apply LinearMap.ext
  intro v
  have hv : ρ.evalPath p v ∈ (⊤ : Submodule k (Fin (d i) → k)).map (ρ.evalPath p) :=
    Submodule.mem_map_of_mem trivial
  exact (Submodule.mem_bot k).mp (htop hv)

variable (k V c) in
/-- The `k`-submodule of representations in `TauCeti.dimensionRepSpace k V d` for which `F` is
strictly stable. -/
def strictStabilizerSubmodule (F : PartialQuiverFlag k c) :
    Submodule k (dimensionRepSpace k V d) where
  carrier := {ρ | IsStrictlyStableFlag ρ F}
  zero_mem' := isStrictlyStableFlag_zero F
  add_mem' {ρ₁ ρ₂} h₁ h₂ i l a j := by
    rintro _ ⟨v, hv, rfl⟩
    rw [RepSpace.add_apply, LinearMap.add_apply]
    exact (F.subspace l j.castSucc).add_mem (h₁ i l a j ⟨v, hv, rfl⟩)
      (h₂ i l a j ⟨v, hv, rfl⟩)
  smul_mem' r {ρ} hρ i l a j := by
    rintro _ ⟨v, hv, rfl⟩
    rw [RepSpace.smul_apply, LinearMap.smul_apply]
    exact (F.subspace l j.castSucc).smul_mem r (hρ i l a j ⟨v, hv, rfl⟩)

/-- Membership in `strictStabilizerSubmodule` is equivalent to `IsStrictlyStableFlag`. -/
@[simp, grind =]
theorem mem_strictStabilizerSubmodule_iff {F : PartialQuiverFlag k c}
    {ρ : dimensionRepSpace k V d} :
    ρ ∈ strictStabilizerSubmodule k V c F ↔ IsStrictlyStableFlag ρ F :=
  Iff.rfl

/-- The strictly stable quiver flag fiber `Fl_str(ρ, c)` of all partial flags `F` of composition
`c` strictly stabilized by `ρ`. -/
def StrictQuiverFlagFiber (ρ : dimensionRepSpace k V d) (c : QuiverComposition d) :
    Set (PartialQuiverFlag k c) :=
  {F | IsStrictlyStableFlag ρ F}

/-- Definitional unfolding of `PaperLib.RepresentationTheory.StrictQuiverFlagFiber`. -/
theorem strictQuiverFlagFiber_def (ρ : dimensionRepSpace k V d) (c : QuiverComposition d) :
    StrictQuiverFlagFiber ρ c = {F : PartialQuiverFlag k c | IsStrictlyStableFlag ρ F} := by
  rfl

/-- Membership characterization for `PaperLib.RepresentationTheory.StrictQuiverFlagFiber`. -/
@[simp, grind =]
theorem mem_strictQuiverFlagFiber_iff {ρ : dimensionRepSpace k V d} {c : QuiverComposition d}
    {F : PartialQuiverFlag k c} :
    F ∈ StrictQuiverFlagFiber ρ c ↔ IsStrictlyStableFlag ρ F :=
  Iff.rfl

variable (k V) in
/-- Total space `𝒬(c)` of the quiver flag Springer resolution: pairs `(F, ρ)` of a partial
quiver flag `F` of composition `c` and a representation `ρ` strictly stabilizing `F`, realized as
the incidence locus `PaperLib.LieAlgebra.parabolicGrothendieckSpringer` of
`strictStabilizerSubmodule`. -/
@[expose] def QuiverFlagResolutionPoint (c : QuiverComposition d) :
    Set (PartialQuiverFlag k c × dimensionRepSpace k V d) :=
  PaperLib.LieAlgebra.parabolicGrothendieckSpringer (strictStabilizerSubmodule k V c)

/-- Definitional unfolding of `PaperLib.RepresentationTheory.QuiverFlagResolutionPoint`. -/
theorem quiverFlagResolutionPoint_def (c : QuiverComposition d) :
    QuiverFlagResolutionPoint k V c =
      PaperLib.LieAlgebra.parabolicGrothendieckSpringer (strictStabilizerSubmodule k V c) := by
  rfl

/-- Membership characterization for `PaperLib.RepresentationTheory.QuiverFlagResolutionPoint`. -/
@[simp, grind =]
theorem mem_quiverFlagResolutionPoint_iff {c : QuiverComposition d}
    {p : PartialQuiverFlag k c × dimensionRepSpace k V d} :
    p ∈ QuiverFlagResolutionPoint k V c ↔ IsStrictlyStableFlag p.2 p.1 := by
  rw [quiverFlagResolutionPoint_def, PaperLib.LieAlgebra.mem_parabolicGrothendieckSpringer_iff,
    mem_strictStabilizerSubmodule_iff]

/-- Equivalence between `StrictQuiverFlagFiber ρ c` and the fiber of
`QuiverFlagResolutionPoint k V c` over `ρ`. -/
def strictQuiverFlagFiberEquivResolutionFiber (ρ : dimensionRepSpace k V d)
    (c : QuiverComposition d) :
    StrictQuiverFlagFiber ρ c ≃
      {p : QuiverFlagResolutionPoint k V c //
        PaperLib.LieAlgebra.parabolicGrothendieckSpringerLieProj p = ρ} where
  toFun F := ⟨⟨(F.1, ρ), (mem_quiverFlagResolutionPoint_iff).mpr F.2⟩, rfl⟩
  invFun p := ⟨p.1.1.1, by
    have hp := mem_quiverFlagResolutionPoint_iff.mp p.1.2
    have hproj : p.1.1.2 = ρ := p.2
    simpa [hproj] using hp⟩
  left_inv _ := rfl
  right_inv p := by
    ext1
    rcases p with ⟨⟨⟨F, ρ'⟩, h⟩, hρ⟩
    have hEq : ρ' = ρ := hρ
    subst hEq
    rfl

/-- Underlying pair of `strictQuiverFlagFiberEquivResolutionFiber ρ c F`. -/
@[simp, grind =]
theorem strictQuiverFlagFiberEquivResolutionFiber_coe (ρ : dimensionRepSpace k V d)
    (c : QuiverComposition d) (F : StrictQuiverFlagFiber ρ c) :
    ((strictQuiverFlagFiberEquivResolutionFiber ρ c F).1 :
        PartialQuiverFlag k c × dimensionRepSpace k V d) =
      (F.1, ρ) := by
  rfl

/-- Underlying flag of `(strictQuiverFlagFiberEquivResolutionFiber ρ c).symm p`. -/
@[simp, grind =]
theorem strictQuiverFlagFiberEquivResolutionFiber_symm_coe (ρ : dimensionRepSpace k V d)
    (c : QuiverComposition d)
    (p : {p : QuiverFlagResolutionPoint k V c //
      PaperLib.LieAlgebra.parabolicGrothendieckSpringerLieProj p = ρ}) :
    ((strictQuiverFlagFiberEquivResolutionFiber ρ c).symm p : PartialQuiverFlag k c) =
      p.1.1.1 := by
  rfl

end StrictStability

end QuiverFlags

/-! ### Dynkin and cyclic affine type-A quiver predicates and A₂ witnesses -/

section QuiverClassification

/-- A quiver `V` is a *Dynkin quiver* if its underlying graph is connected, it has no loops
and at most one arrow between any unordered pair of vertices (`Subsingleton (a ⟶ b)` and
`Nonempty (a ⟶ b) → IsEmpty (b ⟶ a)`), and its underlying graph is isomorphic to the Dynkin
diagram of a valid simply-laced Dynkin type (`A`, `D`, or `E`). -/
def IsDynkinQuiver (V : Type*) [Quiver V] : Prop :=
  (TauCeti.Quiver.underlyingGraph V).Connected ∧
  (∀ a b : V, Subsingleton (a ⟶ b) ∧ (Nonempty (a ⟶ b) → IsEmpty (b ⟶ a))) ∧
  ∃ t : TauCeti.DynkinType, t.Valid ∧ t.IsSimplyLaced ∧
    Nonempty (TauCeti.Quiver.underlyingGraph V ≃g diagramGraph t.cartanMatrix)

/-- Definitional characterization of `PaperLib.RepresentationTheory.IsDynkinQuiver`. -/
@[grind =]
theorem isDynkinQuiver_iff (V : Type*) [Quiver V] :
    IsDynkinQuiver V ↔
      (TauCeti.Quiver.underlyingGraph V).Connected ∧
      (∀ a b : V, Subsingleton (a ⟶ b) ∧ (Nonempty (a ⟶ b) → IsEmpty (b ⟶ a))) ∧
      ∃ t : TauCeti.DynkinType, t.Valid ∧ t.IsSimplyLaced ∧
        Nonempty (TauCeti.Quiver.underlyingGraph V ≃g diagramGraph t.cartanMatrix) :=
  Iff.rfl

/-- A connected finite quiver is a Dynkin quiver if and only if its Tits quadratic form is
positive definite (`Gabriel.lean`). -/
theorem isDynkinQuiver_iff_titsForm_posDef (V : Type*) [Quiver V] [Fintype V]
    [∀ a b : V, Fintype (a ⟶ b)] (hconn : (TauCeti.Quiver.underlyingGraph V).Connected) :
    IsDynkinQuiver V ↔ (TauCeti.titsForm V).PosDef := by
  rw [isDynkinQuiver_iff, and_iff_right hconn]
  refine (and_congr_left' ⟨fun h a b ↦ ?_, fun h a b ↦ ⟨?_, ?_⟩⟩).trans
    (titsForm_posDef_iff_card_hom_add_card_hom_le_one_and_exists_dynkinType_iso hconn).symm
  · have hsub : Fintype.card (a ⟶ b) ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr (h a b).1
    by_cases hne : Nonempty (a ⟶ b)
    · have hemp : IsEmpty (b ⟶ a) := (h a b).2 hne
      have h0 : Fintype.card (b ⟶ a) = 0 := Fintype.card_eq_zero
      omega
    · have h0 : Fintype.card (a ⟶ b) = 0 := Fintype.card_eq_zero_iff.mpr ⟨fun f ↦ hne ⟨f⟩⟩
      have hsub2 : Fintype.card (b ⟶ a) ≤ 1 :=
        Fintype.card_le_one_iff_subsingleton.mpr (h b a).1
      omega
  · exact Fintype.card_le_one_iff_subsingleton.mp (by have := h a b; omega)
  · rintro ⟨f⟩
    refine ⟨fun g ↦ ?_⟩
    have h1 : 0 < Fintype.card (a ⟶ b) := Fintype.card_pos_iff.mpr ⟨f⟩
    have h2 : 0 < Fintype.card (b ⟶ a) := Fintype.card_pos_iff.mpr ⟨g⟩
    have := h a b
    omega

/-- A quiver `V` is a *cyclic affine type-A quiver* (`Ã_{n-1}` for `n ≥ 1`, including the
one-loop Jordan quiver `Ã₀` at `n = 1`) if its vertices are in bijection with `Fin n` for some
`0 < n` such that each `(u ⟶ v)` is subsingleton and nonempty if and only if
`(e u).val + 1 ≡ (e v).val [MOD n]`. -/
def IsCyclicAffineTypeAQuiver (V : Type*) [Quiver V] : Prop :=
  ∃ (n : ℕ) (_ : 0 < n) (e : V ≃ Fin n),
    ∀ u v : V, Subsingleton (u ⟶ v) ∧ (Nonempty (u ⟶ v) ↔ ((e u).val + 1) % n = (e v).val)

/-- Definitional characterization of `PaperLib.RepresentationTheory.IsCyclicAffineTypeAQuiver`. -/
@[grind =]
theorem isCyclicAffineTypeAQuiver_iff (V : Type*) [Quiver V] :
    IsCyclicAffineTypeAQuiver V ↔
      ∃ (n : ℕ) (_ : 0 < n) (e : V ≃ Fin n),
        ∀ u v : V, Subsingleton (u ⟶ v) ∧ (Nonempty (u ⟶ v) ↔ ((e u).val + 1) % n = (e v).val) :=
  Iff.rfl

/-- Positive witness: `TauCeti.Quiver.OneLoop` is a cyclic affine type-`A` quiver (`n = 1`). -/
theorem isCyclicAffineTypeAQuiver_oneLoop : IsCyclicAffineTypeAQuiver Quiver.OneLoop := by
  refine ⟨1, Nat.one_pos, ⟨fun _ ↦ 0, fun _ ↦ .vertex, fun u ↦ by cases u; rfl,
    fun i ↦ Fin.ext (by omega)⟩, fun u v ↦ ⟨?_, ?_⟩⟩
  · cases u; cases v
    exact ⟨fun a b ↦ by cases a; cases b; rfl⟩
  · cases u; cases v
    simp [Nonempty.intro Quiver.OneLoop.loop]

/-- Negative witness: `TauCeti.Quiver.OneLoop` is not a Dynkin quiver (`1 + 1 > 1`). -/
theorem not_isDynkinQuiver_oneLoop : ¬ IsDynkinQuiver Quiver.OneLoop := fun h ↦
  ((h.2.1 .vertex .vertex).2 ⟨Quiver.OneLoop.loop⟩).false Quiver.OneLoop.loop

/-- Positive witness: `TauCeti.Quiver.Kronecker Unit` (`0 → 1`) is a Dynkin quiver of type `A₂`. -/
theorem isDynkinQuiver_kronecker_unit : IsDynkinQuiver (Quiver.Kronecker Unit) := by
  let e : Quiver.Kronecker Unit ≃ Fin (TauCeti.DynkinType.A 2).rank :=
    ⟨fun | .src => ⟨0, by simp⟩ | .tgt => ⟨1, by simp⟩,
      fun i ↦ if i.val = 0 then .src else .tgt,
      fun u ↦ by cases u <;> rfl,
      fun i ↦ by
        rcases i with ⟨iv, hi⟩
        have hiv : iv = 0 ∨ iv = 1 := by simp at hi; omega
        rcases hiv with rfl | rfl <;> rfl⟩
  have he0 : (e .src).val = 0 := rfl
  have he1 : (e .tgt).val = 1 := rfl
  have hadj : ∀ u v : Quiver.Kronecker Unit,
      (TauCeti.Quiver.underlyingGraph (Quiver.Kronecker Unit)).Adj u v ↔
        (diagramGraph (TauCeti.DynkinType.A 2).cartanMatrix).Adj (e u) (e v) := by
    intro u v
    rw [TauCeti.Quiver.underlyingGraph_adj]
    have hd : ∀ i j : Fin (TauCeti.DynkinType.A 2).rank,
        (diagramGraph (TauCeti.DynkinType.A 2).cartanMatrix).Adj i j ↔
          i.val + 1 = j.val ∨ j.val + 1 = i.val := fun i j ↦ diagramGraph_A_adj 2 i j
    rw [hd]
    cases u <;> cases v
    · simp
    · rw [he0, he1]
      exact iff_of_true ⟨Quiver.Kronecker.src_ne_tgt, Or.inl ⟨()⟩⟩ (Or.inl rfl)
    · rw [he0, he1]
      exact iff_of_true ⟨Quiver.Kronecker.src_ne_tgt.symm, Or.inr ⟨()⟩⟩ (Or.inr rfl)
    · simp
  have hsingle : ∀ a b : Quiver.Kronecker Unit,
      Subsingleton (a ⟶ b) ∧ (Nonempty (a ⟶ b) → IsEmpty (b ⟶ a)) := by
    intro a b
    cases a <;> cases b
    · exact ⟨⟨fun f ↦ by cases f⟩, fun h ↦ by rcases h with ⟨f⟩; cases f⟩
    · exact ⟨⟨fun f g ↦ by cases f; cases g; rfl⟩,
        fun _ ↦ ⟨fun g ↦ by cases g⟩⟩
    · exact ⟨⟨fun f ↦ by cases f⟩, fun h ↦ by rcases h with ⟨f⟩; cases f⟩
    · exact ⟨⟨fun f ↦ by cases f⟩, fun h ↦ by rcases h with ⟨f⟩; cases f⟩
  have hiso : TauCeti.Quiver.underlyingGraph (Quiver.Kronecker Unit) ≃g
      diagramGraph (TauCeti.DynkinType.A 2).cartanMatrix := ⟨e, (hadj _ _).symm⟩
  have hconn : (TauCeti.Quiver.underlyingGraph (Quiver.Kronecker Unit)).Connected := by
    have : Nonempty (Quiver.Kronecker Unit) := ⟨.src⟩
    refine ⟨fun u v ↦ ?_⟩
    cases u <;> cases v
    · exact SimpleGraph.Reachable.refl _
    · exact (TauCeti.Quiver.underlyingGraph_adj.mpr ⟨by simp, Or.inl ⟨()⟩⟩).reachable
    · exact (TauCeti.Quiver.underlyingGraph_adj.mpr ⟨by simp, Or.inr ⟨()⟩⟩).reachable
    · exact SimpleGraph.Reachable.refl _
  exact ⟨hconn, hsingle, .A 2, by simp, TauCeti.DynkinType.isSimplyLaced_A 2, ⟨hiso⟩⟩

/-- Negative witness: `TauCeti.Quiver.Kronecker Unit` is not a cyclic affine type-`A` quiver. -/
theorem not_isCyclicAffineTypeAQuiver_kronecker_unit :
    ¬ IsCyclicAffineTypeAQuiver (Quiver.Kronecker Unit) := by
  rintro ⟨n, hn, e, h⟩
  have hcard : Fintype.card (Quiver.Kronecker Unit) = n := by
    simpa using Fintype.card_congr e
  have hn2 : n = 2 := by simpa using hcard.symm
  subst hn2
  have h01 : Nonempty (Quiver.Kronecker.src ⟶ Quiver.Kronecker.tgt) := ⟨()⟩
  have hmod := (h .src .tgt).2.mp h01
  have hback : ((e .tgt).val + 1) % 2 = (e .src).val := by omega
  obtain ⟨a⟩ := (h .tgt .src).2.mpr hback
  exact a.elim

/-- Concrete `A₂` quiver `0 → 1` (`TauCeti.Quiver.Kronecker Unit`) with dimension vector
`d = (1, 1)`, exhibiting:
1. a complete composition `c` (`[(0, 1), (1, 0)]`),
2. a nontrivial representation `ρ_id` with `ρ_id .src .tgt () = LinearMap.id` strictly stabilizing
   the standard flag of `c`, and
3. the opposite complete composition `c'` (`[(1, 0), (0, 1)]`) for which `ρ_id` admits no strictly
   stable flag (`StrictQuiverFlagFiber ρ_id c' = ∅`). -/
private theorem a2_strictlyStableFlag_witnesses (k : Type*) [Field k] :
    let d : Quiver.Kronecker Unit → ℕ := fun _ ↦ 1
    let s₀ : Quiver.Kronecker Unit → ℕ := fun | .src => 1 | .tgt => 0
    let s₁ : Quiver.Kronecker Unit → ℕ := fun | .src => 0 | .tgt => 1
    let c : QuiverComposition d :=
      { steps := [s₁, s₀]
        step_ne_zero := by
          intro s hs h0
          rcases List.mem_cons.mp hs with rfl | hs'
          · have ht := congrFun h0 .tgt; simp [s₁] at ht
          · rw [List.mem_singleton] at hs'; subst hs'
            have ht := congrFun h0 .src; simp [s₀] at ht
        sum_eq := funext fun v ↦ by cases v <;> simp [d, s₀, s₁] }
    let c' : QuiverComposition d :=
      { steps := [s₀, s₁]
        step_ne_zero := by
          intro s hs h0
          rcases List.mem_cons.mp hs with rfl | hs'
          · have ht := congrFun h0 .src; simp [s₀] at ht
          · rw [List.mem_singleton] at hs'; subst hs'
            have ht := congrFun h0 .tgt; simp [s₁] at ht
        sum_eq := funext fun v ↦ by cases v <;> simp [d, s₀, s₁] }
    let ρId : dimensionRepSpace k (Quiver.Kronecker Unit) d := fun i j a ↦
      match i, j, a with
      | .src, .tgt, () => LinearMap.id
      | .src, .src, e | .tgt, .src, e | .tgt, .tgt, e => isEmptyElim e
    IsCompleteComposition c ∧
    PartialQuiverFlag.stdFlag k c ∈ StrictQuiverFlagFiber ρId c ∧
    StrictQuiverFlagFiber ρId c' = ∅ := by
  intro d s₀ s₁ c c' ρId
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | hs'
    · rw [_root_.Quiver.totalDim_apply]; simp [s₁]
    · rw [List.mem_singleton] at hs'; subst hs'
      rw [_root_.Quiver.totalDim_apply]; simp [s₀]
  · intro i l a j
    match i, l, a with
    | .src, .tgt, () =>
      have hlen : c.steps.length = 2 := rfl
      rcases j with ⟨jv, hj⟩
      have hjv : jv = 0 ∨ jv = 1 := by omega
      rcases hjv with rfl | rfl
      · have hdim : c.partialDim ⟨1, by omega⟩ .src = 0 := by
          simp [QuiverComposition.partialDim_def, c, s₁]
        have hbot : (PartialQuiverFlag.stdFlag k c).subspace .src ⟨1, by omega⟩ = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro v hv
          have hfin := (PartialQuiverFlag.stdFlag k c).finrank_subspace .src ⟨1, by omega⟩
          rw [hdim] at hfin
          have hsub : Subsingleton ((PartialQuiverFlag.stdFlag k c).subspace .src ⟨1, by omega⟩) :=
            Module.finrank_zero_iff.mp hfin
          exact congrArg Subtype.val (Subsingleton.elim (⟨v, hv⟩ : _) 0)
        change ((PartialQuiverFlag.stdFlag k c).subspace .src ⟨1, by omega⟩).map
            (ρId .src .tgt ()) ≤
          (PartialQuiverFlag.stdFlag k c).subspace .tgt ⟨0, by omega⟩
        rw [hbot, Submodule.map_bot]
        exact bot_le
      · have hdim : c.partialDim ⟨1, by omega⟩ .tgt = 1 := by
          simp [QuiverComposition.partialDim_def, c, s₁]
        have htop : (PartialQuiverFlag.stdFlag k c).subspace .tgt ⟨1, by omega⟩ = ⊤ :=
          Submodule.eq_top_of_finrank_eq
            (by rw [(PartialQuiverFlag.stdFlag k c).finrank_subspace, hdim, Module.finrank_fin_fun])
        change ((PartialQuiverFlag.stdFlag k c).subspace .src ⟨2, by omega⟩).map
            (ρId .src .tgt ()) ≤
          (PartialQuiverFlag.stdFlag k c).subspace .tgt ⟨1, by omega⟩
        rw [htop]
        exact le_top
    | .src, .src, e | .tgt, .src, e | .tgt, .tgt, e => exact isEmptyElim e
  · ext F
    simp only [Set.mem_empty_iff_false, iff_false, mem_strictQuiverFlagFiber_iff]
    intro hF
    have hle := hF .src .tgt () 0
    have hdim_src : c'.partialDim (0 : Fin 2).succ .src = 1 := by
      simp [QuiverComposition.partialDim_def, c', s₀]
    have htop_src : F.subspace .src (0 : Fin 2).succ = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [F.finrank_subspace, hdim_src, Module.finrank_fin_fun])
    have hzero_tgt : F.subspace .tgt (0 : Fin 2).castSucc = ⊥ := F.subspace_zero .tgt
    change (F.subspace .src (0 : Fin 2).succ).map (ρId .src .tgt ()) ≤
      F.subspace .tgt (0 : Fin 2).castSucc at hle
    rw [htop_src, hzero_tgt] at hle
    have h1 : (1 : Fin 1 → k) ∈ (⊤ : Submodule k (Fin 1 → k)).map (ρId .src .tgt ()) :=
      ⟨1, trivial, rfl⟩
    have h0 := (Submodule.mem_bot k).mp (hle h1)
    exact one_ne_zero (congrFun h0 0)

end QuiverClassification

end PaperLib.RepresentationTheory
