module

public import PaperLib.RepresentationTheory.SymmetricGroup.FullyDeletedModule
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import TauCeti.LinearAlgebra.End.FamilyInvariant

import TauCeti.Algebra.Lie.GeneralLinear.Finrank

/-!
# Special Linear Traceless Matrices, Cartan Submodules, and Linear Irreducibility

For a finite index type $\iota$ and a commutative ring $R$, the special linear Lie algebra
$\mathfrak{sl}_\iota(R)$ (`LieAlgebra.SpecialLinear.sl ι R`) of traceless $\iota \times \iota$
matrices contains the diagonal Cartan $R$-submodule $\mathfrak{h}_\iota(R)$
(`Matrix.tracelessDiagSubmodule ι R`), defined as the image under `Matrix.diagonalLinearMap` of the
zero-sum coordinate submodule $Z_\iota(R) \le R^\iota$ (`Matrix.tracelessDiagCoordSubmodule ι R`,
with alias `Matrix.zeroSumSubmodule ι R`), which is factored onto the canonical symmetric-group
augmentation submodule `Equiv.Perm.zeroSumSubmodule` via `Fintype.equivFin ι`.

This module establishes the bridge to `Equiv.Perm.zeroSumSubmodule`
(`Matrix.tracelessDiagCoordSubmodule_eq_comap_equiv`, `Matrix.zeroSumSubmodule_fin_eq`,
`Matrix.zeroSumSubmoduleEquivPerm`), the coordinate equivalence `Matrix.zeroSumEntryEquiv` away from
a chosen index $i_0 \in \iota$, deduces finite freeness (`Module.Free` and `Module.Finite`) of both
$Z_\iota(R)$ and $\mathfrak{h}_\iota(R)$ over any commutative ring $R$, proves surjectivity of
$\mathrm{tr} \circ \mathrm{diag}$ and $\mathrm{tr}$ when $\iota$ is nonempty, and derives the rank
and root-space codimension formulas
$\mathrm{rk}_R Z_\iota(R) = \mathrm{rk}_R \mathfrak{h}_\iota(R) = |\iota| - 1$ and
$\mathrm{rk}_R \mathfrak{sl}_\iota(R) - \mathrm{rk}_R \mathfrak{h}_\iota(R) = |\iota|^2 - |\iota|$
over any commutative ring satisfying `StrongRankCondition` (handling both empty and nonempty
$\iota$ cleanly via `TauCeti.finrank_sl`). It then develops endomorphism-family invariance and
linear irreducibility (`Module.End.IsSetInvariant`, `Module.End.IsLinearIrreducible`) over an
arbitrary semiring, bridges them to `Module.End.invtSubmodule` and `Submodule.familyInvariant`,
proves Schur eigenspace centrality over commutative rings, and gives examples of irreducible and
reducible endomorphism families over arbitrary fields.

## Main declarations

* `Matrix.tracelessDiagCoordSubmodule`, `Matrix.zeroSumSubmodule`,
  `Matrix.tracelessDiagCoordSubmodule_eq_comap_equiv`, `Matrix.zeroSumSubmodule_fin_eq`,
  `Matrix.zeroSumSubmoduleEquivPerm`: the zero-sum coordinate submodule $Z_\iota(R) \le R^\iota$
  factored onto `Equiv.Perm.zeroSumSubmodule`, its alias, and canonical reindexing bridges.
* `Matrix.tracelessDiagSubmodule`, `Matrix.zeroSumEquivTracelessDiag`,
  `Matrix.tracelessDiagSubmodule_le_sl`: the traceless diagonal Cartan submodule
  $\mathfrak{h}_\iota(R) \le \mathfrak{sl}_\iota(R)$ and its canonical $R$-linear isomorphism
  with $Z_\iota(R)$.
* `Matrix.zeroSumEntryEquiv`, `Matrix.instModuleFreeZeroSumSubmodule`,
  `Matrix.instModuleFiniteZeroSumSubmodule`, `Matrix.instModuleFreeTracelessDiagSubmodule`,
  `Matrix.instModuleFiniteTracelessDiagSubmodule`: coordinate isomorphism with
  $\{i : \iota // i \neq i_0\} \to R$ and finite-free module instances over any commutative ring.
* `Matrix.traceLinearMap_comp_diagonalLinearMap_surjective`, `Matrix.traceLinearMap_surjective`,
  `Matrix.finrank_zeroSumSubmodule`, `Matrix.finrank_tracelessDiagSubmodule`,
  `Matrix.finrank_sl_sub_finrank_tracelessDiagSubmodule`: trace surjectivity, Cartan ranks
  $|\iota| - 1$, and root-space codimension $|\iota|^2 - |\iota|$ under `StrongRankCondition R`.
* `Module.End.IsSetInvariant`, `Module.End.isSetInvariant_iff_forall_mem_invtSubmodule`,
  `Module.End.subset_familyInvariant_iff`, `Module.End.IsLinearIrreducible`,
  `Module.End.IsLinearIrreducible.mono`: endomorphism-family invariance and linear irreducibility
  over semirings.
* `Module.End.isSetInvariant_ker_sub_smul_id`,
  `Module.End.IsLinearIrreducible.eq_smul_id_of_commutes`:
  eigenspace invariance and Schur centrality over commutative rings.
* `Module.End.isLinearIrreducible_univ_fin`,
  `Module.End.isSetInvariant_singleton_proj_smulRight_span_single_finTwo`,
  `Module.End.not_isSetInvariant_univ_span_single_finTwo`,
  `Module.End.not_isLinearIrreducible_singleton_proj_smulRight_finTwo`: examples of irreducible
  and reducible endomorphism families over arbitrary fields.
-/

public section

section TracelessCartan

namespace Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section CommRing

variable {ι R : Type*} [Fintype ι] [CommRing R]

variable (ι R) in
/-- The $R$-submodule $Z_\iota(R) \le R^\iota$ of coordinate vectors whose diagonal matrix has
trace $0$, factored onto the canonical augmentation submodule `Equiv.Perm.zeroSumSubmodule` via
`Fintype.equivFin ι`. -/
@[expose]
noncomputable def tracelessDiagCoordSubmodule : Submodule R (ι → R) :=
  (Equiv.Perm.zeroSumSubmodule R (Fintype.card ι)).comap
    (LinearEquiv.funCongrLeft R R (Fintype.equivFin ι).symm).toLinearMap

variable (ι R) in
lemma tracelessDiagCoordSubmodule_def :
    tracelessDiagCoordSubmodule ι R =
      (Equiv.Perm.zeroSumSubmodule R (Fintype.card ι)).comap
        (LinearEquiv.funCongrLeft R R (Fintype.equivFin ι).symm).toLinearMap :=
  rfl

variable (ι R) in
/-- Alias for `Matrix.tracelessDiagCoordSubmodule`, factoring the finite-index zero-sum coordinate
submodule onto `Equiv.Perm.zeroSumSubmodule`. -/
noncomputable abbrev zeroSumSubmodule : Submodule R (ι → R) :=
  tracelessDiagCoordSubmodule ι R

lemma mem_tracelessDiagCoordSubmodule_iff {d : ι → R} :
    d ∈ tracelessDiagCoordSubmodule ι R ↔ ∑ i : ι, d i = 0 := by
  change ∑ j : Fin (Fintype.card ι), d ((Fintype.equivFin ι).symm j) = 0 ↔ _
  rw [Equiv.sum_comp (Fintype.equivFin ι).symm d]

/-- For any equivalence $e : \iota \simeq \mathrm{Fin}\,m$, `Matrix.tracelessDiagCoordSubmodule`
is the pullback of `Equiv.Perm.zeroSumSubmodule R m` along `e.symm`. -/
theorem tracelessDiagCoordSubmodule_eq_comap_equiv {m : ℕ} (e : ι ≃ Fin m) :
    tracelessDiagCoordSubmodule ι R =
      (Equiv.Perm.zeroSumSubmodule R m).comap
        (LinearEquiv.funCongrLeft R R e.symm).toLinearMap := by
  ext d
  rw [mem_tracelessDiagCoordSubmodule_iff]
  change ∑ i : ι, d i = 0 ↔ ∑ j : Fin m, d (e.symm j) = 0
  rw [Equiv.sum_comp e.symm d]

variable (R) in
/-- On $\iota = \mathrm{Fin}\,m$, `Matrix.zeroSumSubmodule (Fin m) R` (and hence
`Matrix.tracelessDiagCoordSubmodule (Fin m) R`) coincides literally with the canonical
`Equiv.Perm.zeroSumSubmodule R m`. -/
theorem zeroSumSubmodule_fin_eq (m : ℕ) :
    zeroSumSubmodule (Fin m) R = Equiv.Perm.zeroSumSubmodule R m := by
  ext d
  rw [mem_tracelessDiagCoordSubmodule_iff, Equiv.Perm.mem_zeroSumSubmodule_iff]

/-- Canonical $R$-linear equivalence identifying `Matrix.zeroSumSubmodule ι R` with
`Equiv.Perm.zeroSumSubmodule R m` induced by any reindexing equivalence $e : \iota \simeq
\mathrm{Fin}\,m$. -/
@[expose]
def zeroSumSubmoduleEquivPerm {m : ℕ} (e : ι ≃ Fin m) :
    zeroSumSubmodule ι R ≃ₗ[R] Equiv.Perm.zeroSumSubmodule R m where
  toFun d := ⟨fun j ↦ d.1 (e.symm j), by
    rw [Equiv.Perm.mem_zeroSumSubmodule_iff, Equiv.sum_comp e.symm d.1]
    exact mem_tracelessDiagCoordSubmodule_iff.mp d.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨fun i ↦ v.1 (e i), by
    rw [mem_tracelessDiagCoordSubmodule_iff, Equiv.sum_comp e v.1]
    exact (Equiv.Perm.mem_zeroSumSubmodule_iff R m).mp v.2⟩
  left_inv d := by
    apply Subtype.ext
    funext i
    simp
  right_inv v := by
    apply Subtype.ext
    funext j
    simp

@[simp, grind =]
lemma zeroSumSubmoduleEquivPerm_apply {m : ℕ} (e : ι ≃ Fin m)
    (d : zeroSumSubmodule ι R) (j : Fin m) :
    (zeroSumSubmoduleEquivPerm (R := R) e d : Fin m → R) j = d.1 (e.symm j) :=
  rfl

@[simp, grind =]
lemma zeroSumSubmoduleEquivPerm_symm_apply {m : ℕ} (e : ι ≃ Fin m)
    (v : Equiv.Perm.zeroSumSubmodule R m) (i : ι) :
    ((zeroSumSubmoduleEquivPerm (R := R) e).symm v : ι → R) i = v.1 (e i) :=
  rfl

section DecidableIndex

variable [DecidableEq ι]

variable (ι R) in
lemma zeroSumSubmodule_def :
    zeroSumSubmodule ι R =
      LinearMap.ker (Matrix.traceLinearMap ι R R ∘ₗ Matrix.diagonalLinearMap ι R R) := by
  ext d
  rw [mem_tracelessDiagCoordSubmodule_iff]
  change ∑ i : ι, d i = 0 ↔ (Matrix.diagonal d).trace = 0
  rw [Matrix.trace_diagonal]

@[simp, grind =]
lemma mem_zeroSumSubmodule_iff {d : ι → R} :
    d ∈ zeroSumSubmodule ι R ↔ (Matrix.diagonal d).trace = 0 := by
  rw [zeroSumSubmodule_def]
  rfl

variable (ι R) in
/-- The Cartan $R$-submodule $\mathfrak{h}_\iota(R) \le \mathrm{M}_\iota(R)$ of traceless diagonal
$\iota \times \iota$ matrices over a commutative ring $R$, defined as the image of
`Matrix.zeroSumSubmodule` under `Matrix.diagonalLinearMap`. -/
@[expose]
noncomputable def tracelessDiagSubmodule : Submodule R (Matrix ι ι R) :=
  (zeroSumSubmodule ι R).map (Matrix.diagonalLinearMap ι R R)

variable (ι R) in
lemma tracelessDiagSubmodule_def :
    tracelessDiagSubmodule ι R = (zeroSumSubmodule ι R).map (Matrix.diagonalLinearMap ι R R) :=
  rfl

variable (ι R) in
/-- Canonical $R$-linear isomorphism $Z_\iota(R) \simeq_R \mathfrak{h}_\iota(R)$ between
`Matrix.zeroSumSubmodule` and `Matrix.tracelessDiagSubmodule` induced by `Matrix.diagonal`. -/
@[expose]
noncomputable def zeroSumEquivTracelessDiag :
    zeroSumSubmodule ι R ≃ₗ[R] tracelessDiagSubmodule ι R :=
  Submodule.equivMapOfInjective (Matrix.diagonalLinearMap ι R R)
    Matrix.diagonal_injective (zeroSumSubmodule ι R)

variable (ι R) in
lemma zeroSumEquivTracelessDiag_def :
    zeroSumEquivTracelessDiag ι R =
      Submodule.equivMapOfInjective (Matrix.diagonalLinearMap ι R R)
        Matrix.diagonal_injective (zeroSumSubmodule ι R) :=
  rfl

@[simp, grind =]
lemma zeroSumEquivTracelessDiag_apply (d : zeroSumSubmodule ι R) :
    ((zeroSumEquivTracelessDiag ι R d : tracelessDiagSubmodule ι R) : Matrix ι ι R) =
      Matrix.diagonal d.1 :=
  rfl

@[simp, grind =]
lemma zeroSumEquivTracelessDiag_symm_apply (A : tracelessDiagSubmodule ι R) :
    ((zeroSumEquivTracelessDiag ι R).symm A : ι → R) = Matrix.diag A.1 := by
  ext i
  have h := congrFun (congrFun (congrArg Subtype.val
    ((zeroSumEquivTracelessDiag ι R).apply_symm_apply A)) i) i
  simpa only [zeroSumEquivTracelessDiag_apply, Matrix.diagonal_apply_eq, Matrix.diag_apply] using h

/-- A matrix $A \in \mathrm{M}_\iota(R)$ belongs to `Matrix.tracelessDiagSubmodule` if and only if
$A$ is diagonal and $\mathrm{tr}(A) = 0$. -/
@[simp, grind =]
theorem mem_tracelessDiagSubmodule_iff {A : Matrix ι ι R} :
    A ∈ tracelessDiagSubmodule ι R ↔ A.IsDiag ∧ A.trace = 0 := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨isDiag_diagonal d, mem_zeroSumSubmodule_iff.mp hd⟩
  · rintro ⟨hdiag, htr⟩
    refine ⟨diag A, ?_, hdiag.diagonal_diag⟩
    rw [SetLike.mem_coe, mem_zeroSumSubmodule_iff, hdiag.diagonal_diag, htr]

/-- Over any commutative ring $R$, the traceless diagonal Cartan submodule
`Matrix.tracelessDiagSubmodule` is contained in the special linear Lie algebra
`LieAlgebra.SpecialLinear.sl`. -/
theorem tracelessDiagSubmodule_le_sl :
    tracelessDiagSubmodule ι R ≤ (LieAlgebra.SpecialLinear.sl ι R).toSubmodule := by
  intro A hA
  rw [LieSubalgebra.mem_toSubmodule, LieAlgebra.SpecialLinear.mem_sl_iff]
  exact (mem_tracelessDiagSubmodule_iff.mp hA).2

/-- Explicit $R$-linear coordinate equivalence identifying `Matrix.zeroSumSubmodule ι R` with the
free coordinates away from a chosen index $i_0 \in \iota$, recovering the $i_0$-th entry as minus
the sum of the remaining entries. -/
@[expose]
def zeroSumEntryEquiv (i₀ : ι) : zeroSumSubmodule ι R ≃ₗ[R] ({i : ι // i ≠ i₀} → R) where
  toFun d i := d.val i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := ⟨fun i ↦ if h : i = i₀ then -∑ k : {k : ι // k ≠ i₀}, g k else g ⟨i, h⟩, by
    rw [mem_zeroSumSubmodule_iff, Matrix.trace_diagonal, Fintype.sum_eq_add_sum_subtype_ne _ i₀]
    simp only [dite_true]
    apply neg_add_eq_zero.mpr
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [dite_eq_right k.property]⟩
  left_inv d := by
    apply Subtype.ext
    funext i
    dsimp only
    split
    · rename_i h
      subst h
      have hd := mem_zeroSumSubmodule_iff.mp d.property
      rw [Matrix.trace_diagonal, Fintype.sum_eq_add_sum_subtype_ne _ i] at hd
      exact neg_eq_of_add_eq_zero_left hd
    · rfl
  right_inv g := by
    funext k
    exact dite_eq_right k.property

lemma zeroSumEntryEquiv_def (i₀ : ι) (d : zeroSumSubmodule ι R) :
    zeroSumEntryEquiv i₀ d = fun i : {i : ι // i ≠ i₀} ↦ d.val i.val :=
  rfl

@[simp, grind =]
lemma zeroSumEntryEquiv_apply (i₀ : ι) (d : zeroSumSubmodule ι R) (i : {i : ι // i ≠ i₀}) :
    zeroSumEntryEquiv i₀ d i = d.val i.val :=
  rfl

@[simp, grind =]
lemma zeroSumEntryEquiv_symm_apply_of_ne (i₀ : ι) (g : {i : ι // i ≠ i₀} → R) {i : ι}
    (h : i ≠ i₀) :
    ((zeroSumEntryEquiv (R := R) i₀).symm g).val i = g ⟨i, h⟩ :=
  congrFun ((zeroSumEntryEquiv (R := R) i₀).apply_symm_apply g) ⟨i, h⟩

@[simp, grind =]
lemma zeroSumEntryEquiv_symm_apply_self (i₀ : ι) (g : {i : ι // i ≠ i₀} → R) :
    ((zeroSumEntryEquiv (R := R) i₀).symm g).val i₀ = -∑ k : {k : ι // k ≠ i₀}, g k := by
  have htr := mem_zeroSumSubmodule_iff.mp ((zeroSumEntryEquiv (R := R) i₀).symm g).property
  rw [Matrix.trace_diagonal, Fintype.sum_eq_add_sum_subtype_ne _ i₀] at htr
  have hne (k : {k : ι // k ≠ i₀}) :
      ((zeroSumEntryEquiv (R := R) i₀).symm g).val k.val = g k :=
    zeroSumEntryEquiv_symm_apply_of_ne i₀ g k.property
  simp only [hne] at htr
  exact (neg_eq_of_add_eq_zero_left htr).symm

end DecidableIndex

/-- `Matrix.zeroSumSubmodule ι R` is a free $R$-module over any commutative ring $R$. -/
instance instModuleFreeZeroSumSubmodule : Module.Free R (zeroSumSubmodule ι R) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · infer_instance
  · exact Module.Free.of_equiv (zeroSumEntryEquiv (R := R) i₀).symm

/-- `Matrix.zeroSumSubmodule ι R` is a finitely generated $R$-module over any commutative ring
$R$. -/
instance instModuleFiniteZeroSumSubmodule : Module.Finite R (zeroSumSubmodule ι R) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · infer_instance
  · exact Module.Finite.equiv (zeroSumEntryEquiv (R := R) i₀).symm

section DecidableInstances

variable [DecidableEq ι]

/-- `Matrix.tracelessDiagSubmodule ι R` is a free $R$-module over any commutative ring $R$. -/
instance instModuleFreeTracelessDiagSubmodule : Module.Free R (tracelessDiagSubmodule ι R) :=
  Module.Free.of_equiv (zeroSumEquivTracelessDiag ι R)

/-- `Matrix.tracelessDiagSubmodule ι R` is a finitely generated $R$-module over any commutative
ring $R$. -/
instance instModuleFiniteTracelessDiagSubmodule : Module.Finite R (tracelessDiagSubmodule ι R) :=
  Module.Finite.equiv (zeroSumEquivTracelessDiag ι R)

variable (ι R) in
/-- When $\iota$ is nonempty, the composite $R$-linear form
$\mathrm{tr} \circ \mathrm{diag} : (\iota \to R) \to R$ is surjective over any commutative ring
$R$. -/
theorem traceLinearMap_comp_diagonalLinearMap_surjective [Nonempty ι] :
    Function.Surjective (Matrix.traceLinearMap ι R R ∘ₗ Matrix.diagonalLinearMap ι R R) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  intro c
  refine ⟨Pi.single i₀ c, ?_⟩
  simp

end DecidableInstances

end CommRing

section TraceSurjective

/-- When $\iota$ is nonempty, the matrix trace linear form
`Matrix.traceLinearMap ι R R` is surjective over any commutative ring $R$. -/
theorem traceLinearMap_surjective (ι R : Type*) [Fintype ι] [Nonempty ι] [CommRing R] :
    Function.Surjective (Matrix.traceLinearMap ι R R) := by
  classical
  intro c
  obtain ⟨d, hd⟩ := traceLinearMap_comp_diagonalLinearMap_surjective ι R c
  exact ⟨Matrix.diagonal d, hd⟩

end TraceSurjective

section Finrank

variable (ι R : Type*) [Fintype ι] [CommRing R] [StrongRankCondition R]

/-- Over a commutative ring $R$ satisfying `StrongRankCondition`, the $R$-module rank of
`Matrix.zeroSumSubmodule ι R` is $|\iota| - 1$. -/
@[simp]
theorem finrank_zeroSumSubmodule :
    Module.finrank R (zeroSumSubmodule ι R) = Fintype.card ι - 1 := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp [Module.finrank_zero_of_subsingleton]
  · rw [(zeroSumEntryEquiv (R := R) i₀).finrank_eq]
    simp [Fintype.card_subtype_compl]

/-- Over a commutative ring $R$ satisfying `StrongRankCondition`, the $R$-module rank of
`Matrix.tracelessDiagSubmodule ι R` is $|\iota| - 1$. -/
@[simp]
theorem finrank_tracelessDiagSubmodule [DecidableEq ι] :
    Module.finrank R (tracelessDiagSubmodule ι R) = Fintype.card ι - 1 := by
  rw [← (zeroSumEquivTracelessDiag ι R).finrank_eq, finrank_zeroSumSubmodule]

/-- Over a commutative ring $R$ satisfying `StrongRankCondition`, the root-space codimension of
`Matrix.tracelessDiagSubmodule ι R` inside `LieAlgebra.SpecialLinear.sl ι R` equals
$|\iota|^2 - |\iota|$. -/
theorem finrank_sl_sub_finrank_tracelessDiagSubmodule [DecidableEq ι] :
    Module.finrank R (LieAlgebra.SpecialLinear.sl ι R) -
      Module.finrank R (tracelessDiagSubmodule ι R) = Fintype.card ι ^ 2 - Fintype.card ι := by
  rw [TauCeti.finrank_sl, finrank_tracelessDiagSubmodule]
  rcases isEmpty_or_nonempty ι with hι | hne
  · simp
  · have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos
    have hsq : Fintype.card ι ≤ Fintype.card ι ^ 2 := Nat.le_self_pow two_ne_zero _
    omega

end Finrank

end Matrix

end TracelessCartan

section EndomorphismSetInvariance

namespace Module.End

section Semiring

variable {S V : Type*} [Semiring S] [AddCommMonoid V] [Module S V]

/-- An $S$-submodule $W \le V$ is invariant under a family $F \subseteq \mathrm{End}_S(V)$ of
$S$-linear endomorphisms (`Module.End.IsSetInvariant`) if $f(w) \in W$ for all $f \in F$ and
$w \in W$. -/
def IsSetInvariant (F : Set (V →ₗ[S] V)) (W : Submodule S V) : Prop :=
  ∀ f ∈ F, ∀ w ∈ W, f w ∈ W

lemma isSetInvariant_def (F : Set (V →ₗ[S] V)) (W : Submodule S V) :
    IsSetInvariant F W ↔ ∀ f ∈ F, ∀ w ∈ W, f w ∈ W :=
  Iff.rfl

@[simp, grind =]
lemma isSetInvariant_iff {F : Set (V →ₗ[S] V)} {W : Submodule S V} :
    IsSetInvariant F W ↔ ∀ f ∈ F, ∀ w ∈ W, f w ∈ W :=
  Iff.rfl

/-- Bridge to `Module.End.invtSubmodule`: $W$ is $F$-invariant if and only if
$W \in \mathrm{invtSubmodule}\,f$ for every $f \in F$. -/
theorem isSetInvariant_iff_forall_mem_invtSubmodule {F : Set (V →ₗ[S] V)} {W : Submodule S V} :
    IsSetInvariant F W ↔ ∀ f ∈ F, W ∈ invtSubmodule f := by
  simp [IsSetInvariant, mem_invtSubmodule_iff_forall_mem_of_mem]

/-- The bottom submodule $\bot \le V$ is $F$-invariant for any family $F \subseteq
\mathrm{End}_S(V)$. -/
theorem isSetInvariant_bot (F : Set (V →ₗ[S] V)) :
    IsSetInvariant F (⊥ : Submodule S V) := by
  intro f _ w hw
  rw [Submodule.mem_bot] at hw ⊢
  rw [hw, map_zero]

/-- The top submodule $\top \le V$ is $F$-invariant for any family $F \subseteq
\mathrm{End}_S(V)$. -/
theorem isSetInvariant_top (F : Set (V →ₗ[S] V)) :
    IsSetInvariant F (⊤ : Submodule S V) :=
  fun _ _ _ _ ↦ Submodule.mem_top

/-- Antitonicity of `Module.End.IsSetInvariant`: if $F_1 \subseteq F_2$ and $W$ is $F_2$-invariant,
then $W$ is $F_1$-invariant. -/
theorem IsSetInvariant.anti {F₁ F₂ : Set (V →ₗ[S] V)} (hF : F₁ ⊆ F₂) {W : Submodule S V}
    (hW : IsSetInvariant F₂ W) : IsSetInvariant F₁ W :=
  fun f hf ↦ hW f (hF hf)

/-- A family $F \subseteq \mathrm{End}_S(V)$ of $S$-linear endomorphisms of $V$ is linearly
irreducible on $V$ (`Module.End.IsLinearIrreducible`) if $V$ is nontrivial and every $F$-invariant
submodule $W \le V$ satisfies $W = \bot$ or $W = \top$. -/
def IsLinearIrreducible (F : Set (V →ₗ[S] V)) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule S V, IsSetInvariant F W → W = ⊥ ∨ W = ⊤

lemma isLinearIrreducible_def (F : Set (V →ₗ[S] V)) :
    IsLinearIrreducible F ↔
      Nontrivial V ∧ ∀ W : Submodule S V, IsSetInvariant F W → W = ⊥ ∨ W = ⊤ :=
  Iff.rfl

@[simp, grind =]
lemma isLinearIrreducible_iff {F : Set (V →ₗ[S] V)} :
    IsLinearIrreducible F ↔
      Nontrivial V ∧ ∀ W : Submodule S V, IsSetInvariant F W → W = ⊥ ∨ W = ⊤ :=
  Iff.rfl

/-- Upward monotonicity of `Module.End.IsLinearIrreducible`: if $F_1 \subseteq F_2$ and $F_1$ is
linearly irreducible on $V$, then $F_2$ is linearly irreducible on $V$. -/
theorem IsLinearIrreducible.mono {F₁ F₂ : Set (V →ₗ[S] V)} (hF : F₁ ⊆ F₂)
    (h₁ : IsLinearIrreducible F₁) : IsLinearIrreducible F₂ :=
  ⟨h₁.1, fun W hW ↦ h₁.2 W (hW.anti hF)⟩

end Semiring

section CommSemiring

variable {R V ι : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]

/-- Bridge to `Submodule.familyInvariant`: a family $F \subseteq \mathrm{End}_R(V)$ is contained in
`Submodule.familyInvariant W` for an indexed family $W : \iota \to \mathrm{Submodule}_R(V)$ if and
only if every $W_i$ is $F$-invariant. -/
theorem subset_familyInvariant_iff {F : Set (V →ₗ[R] V)} {W : ι → Submodule R V} :
    F ⊆ (Submodule.familyInvariant W : Set (V →ₗ[R] V)) ↔ ∀ i, IsSetInvariant F (W i) := by
  simp only [Set.subset_def, SetLike.mem_coe, Submodule.mem_familyInvariant, isSetInvariant_iff]
  exact ⟨fun h i f hf ↦ h f hf i, fun h f hf i ↦ h i f hf⟩

/-- Single-submodule specialization of `Module.End.subset_familyInvariant_iff`: a submodule
$W \le V$ is $F$-invariant if and only if $F$ is contained in
`Submodule.familyInvariant (fun _ : Unit ↦ W)`. -/
theorem isSetInvariant_iff_subset_familyInvariant {F : Set (V →ₗ[R] V)} {W : Submodule R V} :
    IsSetInvariant F W ↔ F ⊆ (Submodule.familyInvariant (fun _ : Unit ↦ W) : Set (V →ₗ[R] V)) := by
  rw [subset_familyInvariant_iff, Unique.forall_iff]

end CommSemiring

section CommRing

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- Over a commutative ring $K$, if $T \in \mathrm{End}_K(V)$ commutes with every operator in
$F \subseteq \mathrm{End}_K(V)$, then every eigenspace $\ker(T - \mu\,\mathrm{id}_V)$ is
$F$-invariant. -/
theorem isSetInvariant_ker_sub_smul_id {F : Set (V →ₗ[K] V)} {T : V →ₗ[K] V}
    (hcomm : ∀ f ∈ F, f ∘ₗ T = T ∘ₗ f) (μ : K) :
    IsSetInvariant F (LinearMap.ker (T - μ • LinearMap.id)) := by
  intro f hf w hw
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    sub_eq_zero] at hw ⊢
  have hfT := LinearMap.congr_fun (hcomm f hf) w
  simp only [LinearMap.comp_apply] at hfT
  rw [← hfT, hw, map_smul]

/-- **Schur eigenspace centrality**: over a commutative ring $K$, if $F \subseteq \mathrm{End}_K(V)$
is linearly irreducible on $V$, $T \in \mathrm{End}_K(V)$ commutes with all $f \in F$, and
$v \in V \setminus \{0\}$ satisfies $T(v) = \mu v$, then $T = \mu\,\mathrm{id}_V$. -/
theorem IsLinearIrreducible.eq_smul_id_of_commutes {F : Set (V →ₗ[K] V)}
    (hirr : IsLinearIrreducible F) {T : V →ₗ[K] V} (hcomm : ∀ f ∈ F, f ∘ₗ T = T ∘ₗ f)
    {μ : K} {v : V} (hv : v ≠ 0) (hTv : T v = μ • v) :
    T = μ • LinearMap.id := by
  have hinv := isSetInvariant_ker_sub_smul_id hcomm μ
  have hv_mem : v ∈ LinearMap.ker (T - μ • LinearMap.id) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      hTv, sub_self]
  rcases hirr.2 _ hinv with hbot | htop
  · rw [hbot, Submodule.mem_bot] at hv_mem
    exact (hv hv_mem).elim
  · ext x
    have hx : x ∈ LinearMap.ker (T - μ • LinearMap.id) := htop ▸ Submodule.mem_top
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hx

end CommRing

section Witnesses

/-- For $n \ge 1$ and any field $K$, the full endomorphism family `Set.univ` of
$\mathrm{Fin}\,n \to K$ is linearly irreducible on $\mathrm{Fin}\,n \to K$. -/
theorem isLinearIrreducible_univ_fin {n : ℕ} (hn : 1 ≤ n) (K : Type*) [Field K] :
    IsLinearIrreducible (Set.univ : Set ((Fin n → K) →ₗ[K] (Fin n → K))) := by
  refine ⟨⟨0, Pi.single ⟨0, hn⟩ 1, fun h ↦ ?_⟩, fun W hW ↦ ?_⟩
  · have h0 := congrFun h ⟨0, hn⟩
    simp at h0
  · rw [or_iff_not_imp_left]
    intro hne
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨i, hvi⟩ := Function.ne_iff.mp hv0
    rw [eq_top_iff]
    intro u _
    let f : (Fin n → K) →ₗ[K] (Fin n → K) :=
      (LinearMap.proj i).smulRight ((v i)⁻¹ • u)
    have hf := hW f (Set.mem_univ f) v hvW
    have hfv : f v = u := by
      simp [f, smul_smul, mul_inv_cancel₀ hvi]
    rwa [hfv] at hf

/-- Non-vacuity witness on a $2$-dimensional vector space: over any field $K$, `Set.univ` is
linearly irreducible on $\mathrm{Fin}\,2 \to K$. -/
theorem isLinearIrreducible_univ_finTwo (K : Type*) [Field K] :
    IsLinearIrreducible (Set.univ : Set ((Fin 2 → K) →ₗ[K] (Fin 2 → K))) :=
  isLinearIrreducible_univ_fin (by decide) K

/-- Non-vacuity witness for `Module.End.IsSetInvariant`: over any field $K$, the coordinate line
$K e_0 \le (\mathrm{Fin}\,2 \to K)$ is invariant under the singleton family consisting of the
coordinate projection $(x_0, x_1) \mapsto (x_0, 0)$. -/
theorem isSetInvariant_singleton_proj_smulRight_span_single_finTwo (K : Type*) [Field K] :
    IsSetInvariant
      ({(LinearMap.proj (0 : Fin 2)).smulRight (Pi.single (0 : Fin 2) (1 : K))} :
        Set ((Fin 2 → K) →ₗ[K] (Fin 2 → K)))
      (Submodule.span K {Pi.single (0 : Fin 2) (1 : K)}) := by
  intro f hf w _
  rw [Set.mem_singleton_iff.mp hf]
  exact Submodule.mem_span_singleton.mpr ⟨w 0, rfl⟩

/-- Non-tautology witness for `Module.End.IsSetInvariant`: over any field $K$, the coordinate line
$K e_0 \le (\mathrm{Fin}\,2 \to K)$ is not invariant under `Set.univ`. -/
theorem not_isSetInvariant_univ_span_single_finTwo (K : Type*) [Field K] :
    ¬ IsSetInvariant (Set.univ : Set ((Fin 2 → K) →ₗ[K] (Fin 2 → K)))
        (Submodule.span K {Pi.single (0 : Fin 2) (1 : K)}) := by
  intro h
  let e0 : Fin 2 → K := Pi.single (0 : Fin 2) (1 : K)
  let e1 : Fin 2 → K := Pi.single (1 : Fin 2) (1 : K)
  let f : (Fin 2 → K) →ₗ[K] (Fin 2 → K) := (LinearMap.proj (0 : Fin 2)).smulRight e1
  have he0 : e0 ∈ Submodule.span K {e0} := Submodule.subset_span (Set.mem_singleton e0)
  have hfe0 := h f (Set.mem_univ f) e0 he0
  have hfe0_eq : f e0 = e1 := by simp [f, e0, e1]
  rw [hfe0_eq, Submodule.mem_span_singleton] at hfe0
  rcases hfe0 with ⟨c, hc⟩
  have h1 := congrFun hc 1
  simp [e1] at h1

/-- Non-tautology witness for `Module.End.IsLinearIrreducible`: over any field $K$, the singleton
projection family $\{(x_0, x_1) \mapsto (x_0, 0)\}$ on $\mathrm{Fin}\,2 \to K$ is not linearly
irreducible. -/
theorem not_isLinearIrreducible_singleton_proj_smulRight_finTwo (K : Type*) [Field K] :
    ¬ IsLinearIrreducible
      ({(LinearMap.proj (0 : Fin 2)).smulRight (Pi.single (0 : Fin 2) (1 : K))} :
        Set ((Fin 2 → K) →ₗ[K] (Fin 2 → K))) := by
  intro h
  let e0 : Fin 2 → K := Pi.single (0 : Fin 2) (1 : K)
  let e1 : Fin 2 → K := Pi.single (1 : Fin 2) (1 : K)
  have hinv := isSetInvariant_singleton_proj_smulRight_span_single_finTwo K
  rcases h.2 _ hinv with hbot | htop
  · have hmem : e0 ∈ Submodule.span K {e0} := Submodule.subset_span (Set.mem_singleton e0)
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 := congrFun hmem 0
    simp [e0] at h0
  · have hmem : e1 ∈ Submodule.span K {e0} := htop ▸ Submodule.mem_top
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have h1 := congrFun hc 1
    simp [e0, e1] at h1

end Witnesses

end Module.End

end EndomorphismSetInvariance
