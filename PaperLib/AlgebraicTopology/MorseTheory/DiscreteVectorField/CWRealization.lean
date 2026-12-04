module

public import PaperLib.AlgebraicTopology.MorseTheory.DiscreteVectorField.CellularComplex
public import PaperLib.Topology.CWComplex.SubcomplexLattice
public import TauCeti.AlgebraicTopology.Cellular.Incidence

import PaperLib.AlgebraicTopology.Cellular.Subcomplex

/-!
# CW Complex Realization and Cohomology–Dual-Homology Isomorphism

This module connects finite Hausdorff CW complexes `(C, ∅)` from `Mathlib` and `TauCeti` to
`PaperLib.AlgebraicTopology.CellularComplex F` via `TauCeti.universalCellularIncidence` and
`Topology.RelCWComplex.Subcomplex.closure`, proves the identification between topological
generated subcomplexes `Subcomplex.closure` and algebraic `CellularComplex.inducedSubcomplex`, and
establishes the degree-reversing isomorphism `H^q(K) ≃ₗ[F] H_{n-q}(K^*)` for dual cellular
complexes.

## Main declarations

* `PaperLib.AlgebraicTopology.CellularComplex.ofCWComplex`: canonical finite cellular chain complex
  over `F` associated to any finite Hausdorff CW complex `(C, ∅)`.
* `PaperLib.AlgebraicTopology.CellularComplex.ofCWComplex_inducedSubcomplex_eq_closure`: exact
  cell-set agreement between `K.inducedSubcomplex A` and
  `RelCWComplex.Subcomplex.closure C (⋃ e ∈ A, ...)`.
* `PaperLib.AlgebraicTopology.CellularComplex.cohomologyDualEquiv`: canonical linear equivalence
  `K.Cohomology q ≃ₗ[F] K.dual.Homology (K.dimBound - q)` for `q ≤ K.dimBound`.

## References

* Aldo Gonzalez-Lorenzo, Alexandra Bac, Jean-Luc Mari, and Pedro Real (2017),
  "Allowing cycles in discrete Morse theory", Topology and its Applications 228,
  `doi:10.1016/j.topol.2017.05.008`.
* Robin Forman (1998), "Morse Theory for Cell Complexes", Advances in Mathematics 134(1),
  `doi:10.1006/aima.1997.1650`.
* Rudolf Fritsch and Renzo Piccinini (1990), "Cellular Structures in Topology",
  Cambridge University Press, `doi:10.1017/cbo9780511983948`.
* Allen Hatcher (2002), "Algebraic Topology", Cambridge University Press, `ISBN 0-521-79540-0`.
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex

namespace PaperLib.AlgebraicTopology

namespace CellularComplex

section CWBridge

/-- Smallest CW subcomplex of `C` containing the open cell `e`. -/
@[expose]
def cwFaceSubcomplex {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X)
    [CWComplex C] (e : Σ q : ℕ, RelCWComplex.cell C q) : RelCWComplex.Subcomplex C :=
  RelCWComplex.Subcomplex.closure C (RelCWComplex.openCell (C := C) e.1 e.2)

private lemma cwFaceSubcomplex_self_mem {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X)
    [CWComplex C] (q : ℕ) (j : RelCWComplex.cell C q) :
    j ∈ (cwFaceSubcomplex C ⟨q, j⟩).I q := by
  have hsub : RelCWComplex.openCell (C := C) q j ⊆ cwFaceSubcomplex C ⟨q, j⟩ :=
    RelCWComplex.Subcomplex.subset_closure (RelCWComplex.openCell_subset_complex q j)
  obtain ⟨x, hx⟩ := RelCWComplex.openCell_nonempty (C := C) q j
  have hxU : x ∈ (∅ : Set X) ∪ ⋃ (n : ℕ) (i : (cwFaceSubcomplex C ⟨q, j⟩).I n),
      RelCWComplex.openCell (C := C) n i.1 :=
    (cwFaceSubcomplex C ⟨q, j⟩).union.symm.subset (hsub hx)
  rcases hxU with hxD | hxU
  · exact False.elim hxD
  · obtain ⟨m, hxU'⟩ := Set.mem_iUnion.mp hxU
    obtain ⟨⟨i, hi⟩, hxi⟩ := Set.mem_iUnion.mp hxU'
    have heq : (⟨q, j⟩ : Σ k, RelCWComplex.cell C k) = ⟨m, i⟩ :=
      RelCWComplex.eq_of_not_disjoint_openCell (Set.not_disjoint_iff.mpr ⟨x, hx, hxi⟩)
    obtain rfl : q = m := (Sigma.mk.inj_iff.mp heq).1
    obtain rfl : j = i := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    exact hi

private lemma cwFaceSubcomplex_mem_spec {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X)
    [CWComplex C] {q m : ℕ} {j : RelCWComplex.cell C q} {i : RelCWComplex.cell C m}
    (hi : i ∈ (cwFaceSubcomplex C ⟨q, j⟩).I m) :
    m < q ∨ (⟨m, i⟩ : Σ k, RelCWComplex.cell C k) = ⟨q, j⟩ := by
  set S := cwFaceSubcomplex C ⟨q, j⟩
  let I' : ∀ k, Set (RelCWComplex.cell C k) :=
    fun k ↦ if hk : k < q then S.I k else if hkeq : k = q then {hkeq ▸ j} else ∅
  have hI'_lt : ∀ {p}, p < q → I' p = S.I p := fun {p} hp ↦ by
    change (if hk : p < q then S.I p else if hkeq : p = q then {hkeq ▸ j} else ∅) = S.I p
    simp only [hp, ↓reduceDIte]
  have hI'_eq : I' q = {j} := by
    change (if hk : q < q then S.I q else if hkeq : q = q then {hkeq ▸ j} else ∅) = {j}
    simp only [lt_irrefl, ↓reduceDIte]
  have hclosed : RelCWComplex.IsCellularClosed C I' := by
    rw [RelCWComplex.isCellularClosed_iff]
    intro k a ha
    by_cases hkq : k < q
    · rw [hI'_lt hkq] at ha
      have hS := RelCWComplex.isCellularClosed_iff.mp S.isCellularClosed_I k a ha
      refine hS.trans (Set.union_subset_union_right ∅ (Set.iUnion₂_mono fun p hp ↦ ?_))
      rw [hI'_lt (lt_trans hp hkq)]
    · by_cases heq : k = q
      · subst heq
        rw [hI'_eq, Set.mem_singleton_iff] at ha
        subst ha
        have hjS : a ∈ S.I k := cwFaceSubcomplex_self_mem C k a
        have hS := RelCWComplex.isCellularClosed_iff.mp S.isCellularClosed_I k a hjS
        refine hS.trans (Set.union_subset_union_right ∅ (Set.iUnion₂_mono fun p hp ↦ ?_))
        rw [hI'_lt hp]
      · have hzero : I' k = ∅ := by
          change (if hk : k < q then S.I k else
            if hkeq : k = q then {hkeq ▸ j} else ∅) = ∅
          simp only [hkq, heq, ↓reduceDIte]
        rw [hzero] at ha
        exact False.elim ha
  let E' := RelCWComplex.Subcomplex.ofIsCellularClosed hclosed
  have hopen : RelCWComplex.openCell (C := C) q j ⊆ E' := by
    intro x hx
    rw [RelCWComplex.Subcomplex.coe_ofIsCellularClosed]
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨q, ⟨j, by rw [hI'_eq]; rfl⟩, hx⟩)
  have hle : S ≤ E' := (RelCWComplex.Subcomplex.closure_le_iff_of_subset
    (RelCWComplex.openCell_subset_complex q j)).mpr hopen
  have hi' : i ∈ I' m := RelCWComplex.Subcomplex.le_iff_I_subset.mp hle m hi
  by_cases hmq : m < q
  · exact Or.inl hmq
  · by_cases heq : m = q
    · subst heq
      rw [hI'_eq, Set.mem_singleton_iff] at hi'
      subst hi'
      exact Or.inr rfl
    · have hzero : I' m = ∅ := by
        change (if hk : m < q then S.I m else if hkeq : m = q then {hkeq ▸ j} else ∅) = ∅
        simp only [hmq, heq, ↓reduceDIte]
      rw [hzero] at hi'
      exact False.elim hi'

lemma cwFaceSubcomplex_injective {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X)
    [CWComplex C] : Function.Injective (cwFaceSubcomplex C) := by
  rintro ⟨q₁, j₁⟩ ⟨q₂, j₂⟩ heq
  have h1 : j₁ ∈ (cwFaceSubcomplex C ⟨q₂, j₂⟩).I q₁ := heq ▸ cwFaceSubcomplex_self_mem C q₁ j₁
  have h2 : j₂ ∈ (cwFaceSubcomplex C ⟨q₁, j₁⟩).I q₂ := heq.symm ▸ cwFaceSubcomplex_self_mem C q₂ j₂
  rcases cwFaceSubcomplex_mem_spec C h1 with hlt | hsigma
  · rcases cwFaceSubcomplex_mem_spec C h2 with hlt' | hsigma'
    · omega
    · exact hsigma'.symm
  · exact hsigma

/-- Finite type instance on degree-`q` cells of a finite CW complex `C`. -/
@[expose, instance_reducible]
def cwFintypeCell {X : Type*} [TopologicalSpace X] (C : Set X)
    [CWComplex C] [RelCWComplex.Finite C] (q : ℕ) : Fintype (RelCWComplex.cell C q) :=
  let _ : _root_.Finite (Σ k : ℕ, RelCWComplex.cell C k) :=
    RelCWComplex.finite_iff_finite_cells.mp inferInstance
  let _ : _root_.Finite (RelCWComplex.cell C q) :=
    _root_.Finite.of_injective (fun c ↦ (⟨q, c⟩ : Σ k, RelCWComplex.cell C k))
      (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  Fintype.ofFinite _

/-- Upper dimension bound of a finite CW complex `C`. -/
@[expose]
def cwDimBound {X : Type*} [TopologicalSpace X] (C : Set X)
    [CWComplex C] [RelCWComplex.Finite C] : ℕ :=
  let _ : _root_.Finite (Σ q : ℕ, RelCWComplex.cell C q) :=
    RelCWComplex.finite_iff_finite_cells.mp inferInstance
  let _ : Fintype (Σ q : ℕ, RelCWComplex.cell C q) := Fintype.ofFinite _
  (Finset.univ : Finset (Σ q : ℕ, RelCWComplex.cell C q)).sup Sigma.fst

/-- Degree-`(q' + 1) → q'` cellular boundary operator for a CW complex `C` over `F`. -/
@[expose]
def cwBoundaryStep {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X)
    [CWComplex C] (F : Type*) [Field F] (q' : ℕ) :
    (RelCWComplex.cell C (q' + 1) →₀ F) →ₗ[F] (RelCWComplex.cell C q' →₀ F) :=
  Finsupp.linearCombination F fun j : RelCWComplex.cell C (q' + 1) ↦
    (TauCeti.cellularBoundaryColumn C (ULift ℤ) q' j).mapRange
      (fun z ↦ (z.down : F)) (by simp)

/-- Degree-`q` cellular boundary operator for a CW complex `C` over `F`. -/
@[expose]
def cwBoundary {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X)
    [CWComplex C] (F : Type*) [Field F] :
    ∀ q : ℕ, (RelCWComplex.cell C q →₀ F) →ₗ[F] (RelCWComplex.cell C (q - 1) →₀ F)
  | 0 => 0
  | q' + 1 => cwBoundaryStep C F q'

lemma cwBoundary_zero {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X)
    [CWComplex C] (F : Type*) [Field F] :
    cwBoundary C F 0 = 0 := rfl

lemma cwBoundary_succ {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X)
    [CWComplex C] (F : Type*) [Field F] (q' : ℕ) :
    cwBoundary C F (q' + 1) = cwBoundaryStep C F q' := rfl

lemma cwBoundaryStep_single {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X)
    [CWComplex C] (F : Type*) [Field F] (q' : ℕ) (j : RelCWComplex.cell C (q' + 1)) :
    cwBoundaryStep C F q' (Finsupp.single j 1) =
      (TauCeti.cellularBoundaryColumn C (ULift ℤ) q' j).mapRange
        (fun z ↦ (z.down : F)) (by simp) := by
  simp [cwBoundaryStep]

lemma cwBoundary_comp_succ {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X)
    [CWComplex C] (F : Type*) [Field F] (q : ℕ) :
    (cwBoundary C F q).comp (cwBoundary C F (q + 1)) = 0 := by
  cases q with
  | zero =>
    apply LinearMap.ext
    intro x
    simp [cwBoundary]
  | succ q' =>
    apply LinearMap.ext
    intro x
    rw [← Finsupp.sum_single x, Finsupp.sum, LinearMap.comp_apply, map_sum, map_sum,
      LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hsm : Finsupp.single j (x j) = x j • Finsupp.single j (1 : F) := by
      simp
    rw [hsm, map_smul, map_smul, smul_eq_zero]
    right
    rw [cwBoundary_succ, cwBoundary_succ, cwBoundaryStep_single, cwBoundaryStep,
      Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    ext k
    rw [Finsupp.sum_apply, Finsupp.zero_apply, Finsupp.sum]
    simp_rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply,
      TauCeti.cellularBoundaryColumn_apply]
    let φ : ULift ℤ →+* F := (Int.castRingHom F).comp ULift.ringEquiv.toRingHom
    have hsum := congrArg φ (TauCeti.sum_cellularIncidence_mul C (ULift ℤ) q' k j)
    simp only [map_sum, map_mul, map_zero] at hsum
    exact hsum

/-- Canonical finite cellular chain complex `(K, ∂)` over `F` associated to any finite Hausdorff
CW complex `(C, ∅)`, using `TauCeti.universalCellularIncidence` for boundary coefficients and
`Topology.RelCWComplex.Subcomplex.closure` for the face partial order. -/
@[expose]
def ofCWComplex {X : Type*} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]
    [RelCWComplex.Finite C] (F : Type*) [Field F] : CellularComplex F where
  dimBound := cwDimBound C
  Cell := RelCWComplex.cell C
  instFintypeCell := cwFintypeCell C
  instDecidableEqCell _ := Classical.decEq _
  isEmpty_cell_of_gt {q} hgt := by
    let _ : _root_.Finite (Σ q : ℕ, RelCWComplex.cell C q) :=
      RelCWComplex.finite_iff_finite_cells.mp inferInstance
    let _ : Fintype (Σ q : ℕ, RelCWComplex.cell C q) := Fintype.ofFinite _
    exact ⟨fun c ↦ absurd (Finset.le_sup (f := Sigma.fst)
      (Finset.mem_univ (⟨q, c⟩ : Σ q : ℕ, RelCWComplex.cell C q))) (Nat.not_le.mpr hgt)⟩
  boundary := cwBoundary C F
  boundary_zero := cwBoundary_zero C F
  boundary_comp_succ := cwBoundary_comp_succ C F
  faceOrder := @PartialOrder.lift (Σ q, RelCWComplex.cell C q) (RelCWComplex.Subcomplex C)
    Topology.RelCWComplex.Subcomplex.instPartialOrder (cwFaceSubcomplex C)
    (cwFaceSubcomplex_injective C)
  dim_le_of_faceLE {x y} hle := by
    rcases x with ⟨q, i⟩
    rcases y with ⟨p, j⟩
    have hi : i ∈ (cwFaceSubcomplex C ⟨p, j⟩).I q :=
      RelCWComplex.Subcomplex.le_iff_I_subset.mp hle q (cwFaceSubcomplex_self_mem C q i)
    rcases cwFaceSubcomplex_mem_spec C hi with hlt | hsigma
    · exact hlt.le
    · have hqp : q = p := (Sigma.mk.inj_iff.mp hsigma).1
      exact hqp.le
  eq_of_faceLE_of_dim_eq {q} τ σ hle := by
    have hτ : τ ∈ (cwFaceSubcomplex C ⟨q, σ⟩).I q :=
      RelCWComplex.Subcomplex.le_iff_I_subset.mp hle q (cwFaceSubcomplex_self_mem C q τ)
    rcases cwFaceSubcomplex_mem_spec C hτ with hlt | hsigma
    · exact absurd hlt (lt_irrefl q)
    · exact eq_of_heq (Sigma.mk.inj_iff.mp hsigma).2
  faceLE_of_mem_support_boundary {q} σ τ hτ := by
    rw [Finsupp.mem_support_iff] at hτ
    change (cwBoundaryStep C F q (Finsupp.single σ 1)) τ ≠ 0 at hτ
    dsimp [cwBoundaryStep] at hτ
    simp only [Finsupp.linearCombination_single, one_smul, Finsupp.mapRange_apply,
      TauCeti.cellularBoundaryColumn_apply] at hτ
    have hne : TauCeti.cellularIncidence C (ULift ℤ) q τ σ ≠ 0 := by
      intro hz
      apply hτ
      rw [hz]
      simp
    have hτS : τ ∈ (cwFaceSubcomplex C ⟨q + 1, σ⟩).I q := by
      by_contra hnot
      exact hne (TauCeti.cellularIncidence_eq_zero_of_mem_of_notMem C
        (cwFaceSubcomplex C ⟨q + 1, σ⟩) (ULift ℤ) (cwFaceSubcomplex_self_mem C (q + 1) σ) hnot)
    exact (RelCWComplex.Subcomplex.closure_le_iff_of_subset
      (RelCWComplex.openCell_subset_complex q τ)).mpr
      ((cwFaceSubcomplex C ⟨q + 1, σ⟩).openCell_subset_of_mem hτS)

/-- Exact cell-set agreement between the algebraic generated subcomplex
`(CellularComplex.ofCWComplex C F).inducedSubcomplex A` and the topological subcomplex hull
`RelCWComplex.Subcomplex.closure C (⋃ e ∈ A, RelCWComplex.openCell e.1 e.2)`. -/
theorem ofCWComplex_inducedSubcomplex_eq_closure {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] [RelCWComplex.Finite C] (F : Type*) [Field F]
    (A : Set (Σ q : ℕ, RelCWComplex.cell C q)) (q : ℕ) (τ : RelCWComplex.cell C q) :
    (τ : (ofCWComplex C F).Cell q) ∈
        ((ofCWComplex C F).inducedSubcomplex A).cellSet q ↔
      τ ∈ (RelCWComplex.Subcomplex.closure C
        (⋃ e ∈ A, RelCWComplex.openCell (C := C) e.1 e.2)).I q := by
  have hunion : (⋃ e ∈ A, RelCWComplex.openCell (C := C) e.1 e.2) =
      ⋃ e : A, RelCWComplex.openCell (C := C) e.1.1 e.1.2 := by
    ext x
    simp
  let A' : Set (ofCWComplex C F).TotalCell := A
  let τ' : (ofCWComplex C F).Cell q := τ
  change τ' ∈ ((ofCWComplex C F).inducedSubcomplex A').cellSet q ↔ _
  rw [hunion, RelCWComplex.Subcomplex.closure_iUnion, RelCWComplex.Subcomplex.iSup_I,
    (ofCWComplex C F).mem_inducedSubcomplex_iff]
  simp only [Set.mem_iUnion, Subtype.exists]
  refine exists_congr fun e ↦ ⟨fun ⟨he, hle⟩ ↦ ⟨he, ?_⟩, fun ⟨he, hτ⟩ ↦ ⟨he, ?_⟩⟩
  · change cwFaceSubcomplex C ⟨q, τ⟩ ≤ cwFaceSubcomplex C e at hle
    exact RelCWComplex.Subcomplex.le_iff_I_subset.mp hle q (cwFaceSubcomplex_self_mem C q τ)
  · change cwFaceSubcomplex C ⟨q, τ⟩ ≤ cwFaceSubcomplex C e
    exact (RelCWComplex.Subcomplex.closure_le_iff_of_subset
      (RelCWComplex.openCell_subset_complex q τ)).mpr
      ((cwFaceSubcomplex C e).openCell_subset_of_mem hτ)

end CWBridge

section CohomologyDual

private lemma eqRec_heq' {α : Sort*} {P : α → Sort*} {a b : α} (h : a = b) (x : P a) :
    HEq (h ▸ x) x := by
  subst h
  rfl

lemma dualCellEquivOfAdd_left_inv {F : Type*} [Field F] (K : CellularComplex F)
    (p q : ℕ) (hpq : p + q = K.dimBound) (e : K.dual.Cell p) :
    (⟨⟨q, by omega⟩, (show q = K.dimBound - p by omega) ▸
      ((show K.dimBound - p = q by omega) ▸ e.2)⟩ : K.dual.Cell p) = e := by
  rcases e with ⟨⟨p', hp'⟩, c⟩
  have hp'q : p' = q := by omega
  subst hp'q
  have hq : K.dimBound - p = p' := by omega
  subst hq
  rfl

lemma dualCellEquivOfAdd_right_inv {F : Type*} [Field F] (K : CellularComplex F)
    (p q : ℕ) (hpq : p + q = K.dimBound) (τ : K.Cell q) :
    ((show K.dimBound - p = q by omega) ▸
      ((show q = K.dimBound - p by omega) ▸ τ)) = τ := by
  have hq : K.dimBound - p = q := by omega
  subst hq
  rfl

/-- Bijection between `K.dual.Cell p` and `K.Cell q` whenever `p + q = K.dimBound`. -/
@[expose]
def dualCellEquivOfAdd {F : Type*} [Field F] (K : CellularComplex F) (p q : ℕ)
    (hpq : p + q = K.dimBound) :
    K.dual.Cell p ≃ K.Cell q where
  toFun e := (show K.dimBound - p = q by omega) ▸ e.2
  invFun τ := ⟨⟨q, by omega⟩, (show q = K.dimBound - p by omega) ▸ τ⟩
  left_inv := dualCellEquivOfAdd_left_inv K p q hpq
  right_inv := dualCellEquivOfAdd_right_inv K p q hpq

/-- Linear equivalence between dual `p`-chains `K.dual.Chain p` and primal `q`-chains `K.Chain q`
whenever `p + q = K.dimBound`. -/
@[expose]
def dualChainEquivOfAdd {F : Type*} [Field F] (K : CellularComplex F) (p q : ℕ)
    (hpq : p + q = K.dimBound) :
    K.dual.Chain p ≃ₗ[F] K.Chain q :=
  Finsupp.domLCongr (dualCellEquivOfAdd K p q hpq)

/-- Cell type of `CellularComplex.ofCWComplex C F` in degree `q`. -/
@[simp]
lemma ofCWComplex_cell {X : Type*} [TopologicalSpace X] [T2Space X]
    (C : Set X) [CWComplex C] [RelCWComplex.Finite C] (F : Type*) [Field F] (q : ℕ) :
    (ofCWComplex C F).Cell q = RelCWComplex.cell C q := rfl

@[simp]
lemma dualChainEquivOfAdd_apply {F : Type*} [Field F] (K : CellularComplex F) (p q : ℕ)
    (hpq : p + q = K.dimBound) (x : K.dual.Chain p) (τ : K.Cell q) :
    dualChainEquivOfAdd K p q hpq x τ =
      x ((dualCellEquivOfAdd K p q hpq).symm τ) := by
  change (Finsupp.domCongr (dualCellEquivOfAdd K p q hpq) x) τ = _
  rw [Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain, Finsupp.mapDomain_equiv_apply]

lemma dualChainEquivOfAdd_boundary {F : Type*} [Field F] (K : CellularComplex F)
    (p' q : ℕ) (hpq : (p' + 1) + q = K.dimBound) (x : K.dual.Chain (p' + 1)) :
    dualChainEquivOfAdd K p' (q + 1) (by omega)
        (K.dual.boundary (p' + 1) x) =
      K.coboundary q (dualChainEquivOfAdd K (p' + 1) q hpq x) := by
  ext σ
  have h1 : K.dimBound - p' = q + 1 := by omega
  have h2 : K.dimBound - (p' + 1) = q := by omega
  rw [dualChainEquivOfAdd_apply, K.coboundary_apply, K.pairing_def]
  let σ₀ : K.dualCellType p' := ⟨⟨q + 1, by omega⟩, h1.symm ▸ σ⟩
  let x₀ : K.dualCellType (p' + 1) →₀ F := x
  have hstep : K.dual.boundary (p' + 1) x
      ((dualCellEquivOfAdd K p' (q + 1) (by omega)).symm σ) =
      K.dualBoundaryStep p' x₀ σ₀ := rfl
  rw [hstep, K.dualBoundaryStep_apply (by omega) x₀ (q + 1) (by omega) (h1.symm ▸ σ)]
  refine (Fintype.sum_equiv (dualCellEquivOfAdd K (p' + 1) q hpq) _ _ fun τ ↦ ?_).trans rfl
  rcases τ with ⟨⟨pτ, hpτ⟩, cτ⟩
  have hcoe : (dualCellEquivOfAdd K (p' + 1) q hpq) ⟨⟨pτ, hpτ⟩, cτ⟩ = h2 ▸ cτ := rfl
  rw [K.shiftedBoundaryCoeff_eq_of_eq h1 h2 (h1.symm ▸ σ) σ (eqRec_heq' h1.symm σ)
      cτ (h2 ▸ cτ) (eqRec_heq' h2 cτ).symm,
    K.shiftedBoundaryCoeff_eq, hcoe]
  have hx : x₀ ⟨⟨pτ, hpτ⟩, cτ⟩ = dualChainEquivOfAdd K (p' + 1) q hpq x (h2 ▸ cτ) := by
    rw [dualChainEquivOfAdd_apply]
    congr 1
    exact ((dualCellEquivOfAdd K (p' + 1) q hpq).symm_apply_apply ⟨⟨pτ, hpτ⟩, cτ⟩).symm
  rw [hx, mul_comm]

/-- Membership of a dual chain in `K.dual.Cycles p` corresponds to membership in `K.Cocycles q`
when `p + q = K.dimBound`. -/
lemma mem_dualCycles_iff_mem_cocycles {F : Type*} [Field F] (K : CellularComplex F)
    (p q : ℕ) (hpq : p + q = K.dimBound) (x : K.Chain q) :
    (dualChainEquivOfAdd K p q hpq).symm x ∈ K.dual.Cycles p ↔ x ∈ K.Cocycles q := by
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  cases p with
  | zero =>
    have hdual0 : K.dual.boundary 0 ((dualChainEquivOfAdd K 0 q hpq).symm x) = 0 := rfl
    have hcob0 : K.coboundary q x = 0 := by
      ext σ
      exact False.elim ((K.isEmpty_cell_of_gt (by omega)).false σ)
    simp only [hdual0, hcob0]
  | succ p' =>
    have hcomm :=
      dualChainEquivOfAdd_boundary K p' q hpq ((dualChainEquivOfAdd K (p' + 1) q hpq).symm x)
    rw [LinearEquiv.apply_symm_apply] at hcomm
    rw [← hcomm]
    constructor
    · intro h
      rw [h, map_zero]
    · intro h
      exact (dualChainEquivOfAdd K p' (q + 1) (by omega)).injective
        (h.trans (map_zero _).symm)

@[simp]
lemma mem_dualBoundaries_iff_mem_coboundaries {F : Type*} [Field F] (K : CellularComplex F)
    (p q : ℕ) (hpq : p + q = K.dimBound) (y : K.Chain q) :
    (dualChainEquivOfAdd K p q hpq).symm y ∈ K.dual.Boundaries p ↔ y ∈ K.Coboundaries q := by
  cases q with
  | zero =>
    rw [K.coboundaries_zero, Submodule.mem_bot, K.dual.boundaries_def, LinearMap.mem_range]
    have hempty : IsEmpty (K.dual.Cell (p + 1)) :=
      K.dual.isEmpty_cell_of_gt (by simp; omega)
    constructor
    · rintro ⟨z, hz⟩
      have hz0 : z = 0 := by
        ext τ
        exact False.elim (hempty.false τ)
      rw [hz0, map_zero] at hz
      exact (dualChainEquivOfAdd K p 0 hpq).symm.injective (hz.symm.trans (map_zero _).symm)
    · rintro rfl
      exact ⟨0, map_zero _⟩
  | succ q' =>
    have hpq' : (p + 1) + q' = K.dimBound := by omega
    rw [K.coboundaries_succ, LinearMap.mem_range, K.dual.boundaries_def, LinearMap.mem_range]
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨dualChainEquivOfAdd K (p + 1) q' hpq' z, ?_⟩
      have hcomm := dualChainEquivOfAdd_boundary K p q' hpq' z
      rw [← hcomm, hz, LinearEquiv.apply_symm_apply]
    · rintro ⟨z, rfl⟩
      refine ⟨(dualChainEquivOfAdd K (p + 1) q' hpq').symm z, ?_⟩
      have hcomm := dualChainEquivOfAdd_boundary K p q' hpq'
        ((dualChainEquivOfAdd K (p + 1) q' hpq').symm z)
      rw [LinearEquiv.apply_symm_apply] at hcomm
      apply (dualChainEquivOfAdd K p (q' + 1) hpq).injective
      rw [LinearEquiv.apply_symm_apply]
      exact hcomm

/-- Canonical linear equivalence `H^q(K) ≃ₗ[F] H_{n - q}(K^*)` between the `q`-th cohomology of
`K` and the `(dimBound - q)`-th homology of the dual complex `K^*`, for `q ≤ K.dimBound`. -/
@[expose]
def cohomologyDualEquiv {F : Type*} [Field F] (K : CellularComplex F) {q : ℕ}
    (hq : q ≤ K.dimBound) :
    K.Cohomology q ≃ₗ[F] K.dual.Homology (K.dimBound - q) :=
  let hpq : (K.dimBound - q) + q = K.dimBound := Nat.sub_add_cancel hq
  let eCycles : K.Cocycles q ≃ₗ[F] K.dual.Cycles (K.dimBound - q) :=
    { toFun := fun x ↦ ⟨(dualChainEquivOfAdd K (K.dimBound - q) q hpq).symm x.1,
        (mem_dualCycles_iff_mem_cocycles K (K.dimBound - q) q hpq x.1).mpr x.2⟩
      invFun := fun y ↦ ⟨dualChainEquivOfAdd K (K.dimBound - q) q hpq y.1,
        (mem_dualCycles_iff_mem_cocycles K (K.dimBound - q) q hpq
          (dualChainEquivOfAdd K (K.dimBound - q) q hpq y.1)).mp (by simp)⟩
      left_inv := fun ⟨x, hx⟩ ↦ by ext; simp
      right_inv := fun ⟨y, hy⟩ ↦ by ext; simp
      map_add' := fun x y ↦ by ext; simp
      map_smul' := fun c x ↦ by ext; simp }
  Submodule.Quotient.equiv
    ((K.Coboundaries q).comap (K.Cocycles q).subtype)
    ((K.dual.Boundaries (K.dimBound - q)).comap (K.dual.Cycles (K.dimBound - q)).subtype)
    eCycles
    (by
      ext ⟨x, hx⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
      constructor
      · rintro ⟨⟨y, hy⟩, hyB, hyx⟩
        have hyx' : (dualChainEquivOfAdd K (K.dimBound - q) q hpq).symm y = x :=
          congrArg Subtype.val hyx
        rw [← hyx']
        exact (mem_dualBoundaries_iff_mem_coboundaries K (K.dimBound - q) q hpq y).mpr hyB
      · intro hxB
        refine ⟨eCycles.symm ⟨x, hx⟩, ?_, eCycles.apply_symm_apply ⟨x, hx⟩⟩
        change (dualChainEquivOfAdd K (K.dimBound - q) q hpq) x ∈ K.Coboundaries q
        rw [← mem_dualBoundaries_iff_mem_coboundaries K (K.dimBound - q) q hpq,
          LinearEquiv.symm_apply_apply]
        exact hxB)

end CohomologyDual

end CellularComplex

end PaperLib.AlgebraicTopology
