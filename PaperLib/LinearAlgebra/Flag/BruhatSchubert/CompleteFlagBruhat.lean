module

public import PaperLib.AlgebraicGeometry.FlagVarieties.CompleteFlag
public import PaperLib.AlgebraicGeometry.FlagVarieties.ParabolicBruhat
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.GroupTheory.Perm.Poincare

/-!
# Strict Partial Flags, Complete Flag Bruhat Cells, and Schubert Poincaré Polynomials

This module extends the canonical `PaperLib` complete and partial flag theory
(`Module.CompleteFlag`, `Module.PartialFlag`, `Module.CompleteFlag.bruhatCell`,
`Module.CompleteFlag.bruhatCellEquivFun`, `Module.CompleteFlag.equivQuotientUpperTriangular`) and
`TauCeti` Borel/Coxeter foundations (`TauCeti.upperTriangularGroup`,
`TauCeti.unitriangularInversionGroupEquivFun`, `TauCeti.permCoxeterSystem`,
`TauCeti.sum_pow_permCoxeterSystem_length`).

All results are proved under standard Lean axioms.

## Main declarations

- `PaperLib.LinearAlgebra.Flag.IsStrictPartialFlag`,
  `PaperLib.LinearAlgebra.Flag.StrictPartialFlag`: strictly increasing partial subspace
  flags ($d_0 < \dots < d_{r-1}$), functorial `mapEquiv`, `StrictPartialFlag.ofCompleteFlag`,
  dimension monotonicity/strictness characterizations on `Module.PartialFlag`,
  `partialFlagMapEquiv`, `completeFlagEquivFullPartialFlag`, and non-vacuity/sharpness witnesses.
- `PaperLib.LinearAlgebra.Flag.glTransitive_stabilizer_borel`,
  `PaperLib.LinearAlgebra.Flag.gl_orbit_stdCompleteFlag_eq_univ`: transitive
  $\mathrm{GL}_n(K)$-action on `Module.CompleteFlag K n (Fin n → K)` with upper-triangular Borel
  stabilizer `TauCeti.upperTriangularGroup (Fin n) K` and coset identification
  `Module.CompleteFlag.equivQuotientUpperTriangular`.
- `PaperLib.LinearAlgebra.Flag.stdCompleteFlag_mem_bruhatCell_one`,
  `PaperLib.LinearAlgebra.Flag.reducedEchelon_pivot`,
  `PaperLib.LinearAlgebra.Flag.reducedEchelon_below_pivot`,
  `PaperLib.LinearAlgebra.Flag.reducedEchelon_above_pivot_zero`,
  `PaperLib.LinearAlgebra.Flag.reducedEchelon_inversion_entry`,
  `PaperLib.LinearAlgebra.Flag.bruhatCellEquivAffine`: standard-flag membership in $C_1$,
  reduced column-echelon matrix normal forms on `TauCeti.unitriangularInversionGroupEquivFun`,
  and affine coordinate parameterization $C_w \simeq K^{\ell(w)}$.
- `PaperLib.LinearAlgebra.Flag.completeFlag_bruhatPartition`,
  `PaperLib.LinearAlgebra.Flag.completeFlagEquivSigmaBruhatCell`,
  `PaperLib.LinearAlgebra.Flag.completeFlagEquivSigmaAffine`: cellular partition and
  $\Sigma$-cell equivalences $\mathrm{Fl}_n(K^n) \simeq \bigsqcup_{w \in S_n} C_w \simeq
  \bigsqcup_w K^{\ell(w)}$.
- `PaperLib.LinearAlgebra.Flag.schubertPoincarePolynomial`,
  `PaperLib.LinearAlgebra.Flag.finiteField_completeFlag_card_qFactorial`: Schubert Poincaré
  polynomial equality with `QAnalogue.polyQFactorial` and finite-field flag enumeration
  $|\mathrm{Fl}_n(\mathbb{F}_q^n)| = [n]_q!$, with concrete witnesses over $\mathbb{Q}$ and
  $\mathbb{Z}/2\mathbb{Z}$.
-/

public section

namespace PaperLib.LinearAlgebra.Flag

universe u v w

/-! ### Strict partial flags and canonical partial/complete flag API -/

section PartialAndStrictFlags

/-- A chain $E : \mathrm{Fin}\,r \to \mathrm{Submodule}\,K\,V$ is a **strict partial flag** of
dimension profile $d_0 < d_1 < \dots < d_{r-1}$ when `E` satisfies `Module.IsPartialFlag d E`
and `d` is strictly monotone. -/
def IsStrictPartialFlag {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V] [Module K V]
    {r : ℕ} (d : Fin r → ℕ) (E : Fin r → Submodule K V) : Prop :=
  Module.IsPartialFlag d E ∧ StrictMono d

/-- Definitional unfolding of `IsStrictPartialFlag`. -/
@[grind =]
theorem isStrictPartialFlag_iff {K : Type u} {V : Type v} [DivisionRing K] [AddCommGroup V]
    [Module K V] {r : ℕ} {d : Fin r → ℕ} {E : Fin r → Submodule K V} :
    IsStrictPartialFlag d E ↔
      FiniteDimensional K V ∧ StrictMono d ∧ Monotone E ∧
        ∀ j : Fin r, Module.finrank K (E j) = d j :=
  ⟨fun ⟨⟨hfd, hm, hr⟩, hd⟩ ↦ ⟨hfd, hd, hm, hr⟩,
    fun ⟨hfd, hd, hm, hr⟩ ↦ ⟨⟨hfd, hm, hr⟩, hd⟩⟩

section PartialFlagAPI

variable {K : Type u} [DivisionRing K] {r : ℕ} {d : Fin r → ℕ}
  {V : Type v} [AddCommGroup V] [Module K V]

/-- Any inhabited `Module.PartialFlag` dimension profile $d$ is automatically monotone. -/
theorem partialFlag_monotone_dim (E : Module.PartialFlag K d V) : Monotone d := by
  intro i j hij
  have := E.finiteDimensional
  simpa only [E.finrank_subspace] using Submodule.finrank_mono (E.mono hij)

/-- Every dimension $d_j$ in a `Module.PartialFlag` satisfies $d_j \le \dim_K V$. -/
theorem partialFlag_le_finrank_ambient (E : Module.PartialFlag K d V) (j : Fin r) :
    d j ≤ Module.finrank K V := by
  have := E.finiteDimensional
  simpa only [E.finrank_subspace] using Submodule.finrank_le (E.subspace j)

/-- Under a strict dimension profile $(d_0 < \dots < d_{r-1})$, the subspaces of a
`Module.PartialFlag` are strictly monotone. -/
theorem partialFlag_strictMono_subspace (hd : StrictMono d) (E : Module.PartialFlag K d V) :
    StrictMono E.subspace := by
  intro i j hij
  refine lt_of_le_of_ne (E.mono hij.le) fun heq ↦ ?_
  have hdim : d i = d j := by rw [← E.finrank_subspace i, ← E.finrank_subspace j, heq]
  exact (hd hij).ne hdim

/-- The subspaces of a `Module.PartialFlag` are strictly monotone iff its dimension profile
$d$ is strictly monotone. -/
theorem partialFlag_strictMono_subspace_iff (E : Module.PartialFlag K d V) :
    StrictMono E.subspace ↔ StrictMono d := by
  refine ⟨fun h i j hij ↦ ?_, fun hd ↦ partialFlag_strictMono_subspace hd E⟩
  have := E.finiteDimensional
  have hle : d i ≤ d j := partialFlag_monotone_dim E hij.le
  refine lt_of_le_of_ne hle fun heq ↦ (h hij).ne ?_
  exact Submodule.eq_of_le_of_finrank_eq (E.mono hij.le)
    (by rw [E.finrank_subspace, E.finrank_subspace, heq])

/-- A $K$-linear equivalence $e : V \simeq_K W$ induces a bijection
$\mathrm{Fl}(d; V) \simeq \mathrm{Fl}(d; W)$ on `Module.PartialFlag` pushing forward each
subspace. -/
def partialFlagMapEquiv {W : Type w} [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) :
    Module.PartialFlag K d V ≃ Module.PartialFlag K d W where
  toFun E :=
    { subspace := fun j ↦ (E.subspace j).map e.toLinearMap
      finiteDimensional :=
        have := E.finiteDimensional
        Module.Finite.equiv e
      mono := fun _ _ hij ↦ Submodule.map_mono (E.mono hij)
      finrank_subspace := fun j ↦ (e.finrank_map_eq (E.subspace j)).trans (E.finrank_subspace j) }
  invFun E :=
    { subspace := fun j ↦ (E.subspace j).map e.symm.toLinearMap
      finiteDimensional :=
        have := E.finiteDimensional
        Module.Finite.equiv e.symm
      mono := fun _ _ hij ↦ Submodule.map_mono (E.mono hij)
      finrank_subspace := fun j ↦
        (e.symm.finrank_map_eq (E.subspace j)).trans (E.finrank_subspace j) }
  left_inv E := Module.PartialFlag.ext (funext fun j ↦ by
    ext x; simp [Submodule.map_equiv_eq_comap_symm])
  right_inv E := Module.PartialFlag.ext (funext fun j ↦ by
    ext x; simp [Submodule.map_equiv_eq_comap_symm])

/-- Pushing forward a `Module.PartialFlag` along $e$ maps each subspace by `e`. -/
@[simp, grind =]
theorem partialFlagMapEquiv_subspace {W : Type w} [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (E : Module.PartialFlag K d V) (j : Fin r) :
    (partialFlagMapEquiv e E).subspace j = (E.subspace j).map e.toLinearMap := by rfl

/-- Inverse of `partialFlagMapEquiv e`. -/
@[simp]
theorem partialFlagMapEquiv_symm {W : Type w} [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) :
    (partialFlagMapEquiv (d := d) e).symm = partialFlagMapEquiv e.symm := by rfl

/-- Functoriality of `partialFlagMapEquiv` on the identity linear equivalence. -/
@[simp]
theorem partialFlagMapEquiv_refl :
    partialFlagMapEquiv (d := d) (LinearEquiv.refl K V) =
      Equiv.refl (Module.PartialFlag K d V) := by
  ext E j x; simp

/-- Functoriality of `partialFlagMapEquiv` under composition of $K$-linear equivalences. -/
@[simp]
theorem partialFlagMapEquiv_trans {W : Type w} {U : Type*} [AddCommGroup W] [Module K W]
    [AddCommGroup U] [Module K U] (e₁ : V ≃ₗ[K] W) (e₂ : W ≃ₗ[K] U) :
    partialFlagMapEquiv (d := d) (e₁.trans e₂) =
      (partialFlagMapEquiv (d := d) e₁).trans (partialFlagMapEquiv (d := d) e₂) := by
  ext E j x; simp

end PartialFlagAPI

/-- Canonical carrier $\mathrm{Fl}^{\mathrm{str}}(d; V)$ of **strict partial flags** of strictly
monotone dimension profile $d_0 < d_1 < \dots < d_{r-1}$ in a finite-dimensional $K$-vector
space $V$, bundling a `Module.PartialFlag K d V` together with `StrictMono d`. -/
structure StrictPartialFlag (K : Type u) [DivisionRing K] {r : ℕ} (d : Fin r → ℕ)
    (V : Type v) [AddCommGroup V] [Module K V] : Type v where
  /-- Underlying partial flag in `Module.PartialFlag K d V`. -/
  toPartialFlag : Module.PartialFlag K d V
  /-- Strict monotonicity $d_0 < d_1 < \dots < d_{r-1}$ of the dimension profile. -/
  strictMono_dim : StrictMono d

namespace StrictPartialFlag

section API

variable {K : Type u} [DivisionRing K] {r : ℕ} {d : Fin r → ℕ}
  {V : Type v} [AddCommGroup V] [Module K V]

/-- The $j$-th subspace $E_j \le V$ ($0 \le j < r$) of a strict partial flag. -/
@[expose] def subspace (E : StrictPartialFlag K d V) : Fin r → Submodule K V :=
  E.toPartialFlag.subspace

/-- Definitional unfolding of `StrictPartialFlag.subspace`. -/
theorem subspace_def (E : StrictPartialFlag K d V) :
    E.subspace = E.toPartialFlag.subspace := rfl

/-- The subspace family of `StrictPartialFlag.mk P hd` is `P.subspace`. -/
@[simp]
theorem mk_subspace (P : Module.PartialFlag K d V) (hd : StrictMono d) :
    (StrictPartialFlag.mk P hd).subspace = P.subspace := by rfl

/-- Extensionality for strict partial flags in terms of their indexed subspaces. -/
@[ext]
theorem ext {E₁ E₂ : StrictPartialFlag K d V}
    (h : ∀ j : Fin r, E₁.subspace j = E₂.subspace j) : E₁ = E₂ := by
  cases E₁; cases E₂
  congr 1
  exact Module.PartialFlag.ext (funext h)

/-- Every subspace $E_j$ of a strict partial flag has dimension $d_j$. -/
@[simp]
theorem finrank_subspace (E : StrictPartialFlag K d V) (j : Fin r) :
    Module.finrank K (E.subspace j) = d j :=
  E.toPartialFlag.finrank_subspace j

/-- The subspace chain of any strict partial flag is monotone. -/
theorem mono_subspace (E : StrictPartialFlag K d V) : Monotone E.subspace :=
  E.toPartialFlag.mono

/-- Every vector space $V$ carrying a strict partial flag is finite-dimensional over $K$. -/
theorem finiteDimensional (E : StrictPartialFlag K d V) : FiniteDimensional K V :=
  E.toPartialFlag.finiteDimensional

/-- The subspaces of any strict partial flag are strictly increasing: $E_i < E_j$ for $i < j$. -/
theorem strictMono_subspace (E : StrictPartialFlag K d V) : StrictMono E.subspace :=
  partialFlag_strictMono_subspace E.strictMono_dim E.toPartialFlag

/-- Every strict partial flag satisfies `IsStrictPartialFlag` on its subspace chain. -/
theorem isStrictPartialFlag (E : StrictPartialFlag K d V) : IsStrictPartialFlag d E.subspace :=
  ⟨E.toPartialFlag.isPartialFlag, E.strictMono_dim⟩

/-- A $K$-linear equivalence $e : V \simeq_K W$ induces a bijection
$\mathrm{Fl}^{\mathrm{str}}(d; V) \simeq \mathrm{Fl}^{\mathrm{str}}(d; W)$ pushing forward each
subspace. -/
def mapEquiv {W : Type w} [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) :
    StrictPartialFlag K d V ≃ StrictPartialFlag K d W where
  toFun E := ⟨partialFlagMapEquiv e E.toPartialFlag, E.strictMono_dim⟩
  invFun E := ⟨partialFlagMapEquiv e.symm E.toPartialFlag, E.strictMono_dim⟩
  left_inv E := ext fun j ↦ by
    change (partialFlagMapEquiv e.symm (partialFlagMapEquiv e E.toPartialFlag)).subspace j = _
    ext x
    simp [Submodule.map_equiv_eq_comap_symm, subspace_def]
  right_inv E := ext fun j ↦ by
    change (partialFlagMapEquiv e (partialFlagMapEquiv e.symm E.toPartialFlag)).subspace j = _
    ext x
    simp [Submodule.map_equiv_eq_comap_symm, subspace_def]

/-- Pushing forward a strict partial flag along $e$ maps each subspace by `e`. -/
@[simp, grind =]
theorem mapEquiv_subspace {W : Type w} [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (E : StrictPartialFlag K d V) (j : Fin r) :
    (mapEquiv e E).subspace j = (E.subspace j).map e.toLinearMap := by rfl

/-- Inverse of `StrictPartialFlag.mapEquiv e`. -/
@[simp]
theorem mapEquiv_symm {W : Type w} [AddCommGroup W] [Module K W] (e : V ≃ₗ[K] W) :
    (mapEquiv (d := d) e).symm = mapEquiv e.symm := by rfl

/-- Functoriality of `StrictPartialFlag.mapEquiv` on the identity linear equivalence. -/
@[simp]
theorem mapEquiv_refl :
    mapEquiv (d := d) (LinearEquiv.refl K V) = Equiv.refl (StrictPartialFlag K d V) := by
  ext E j x; simp

/-- Functoriality of `StrictPartialFlag.mapEquiv` under composition of $K$-linear equivalences. -/
@[simp]
theorem mapEquiv_trans {W : Type w} {U : Type*} [AddCommGroup W] [Module K W]
    [AddCommGroup U] [Module K U] (e₁ : V ≃ₗ[K] W) (e₂ : W ≃ₗ[K] U) :
    mapEquiv (d := d) (e₁.trans e₂) =
      (mapEquiv (d := d) e₁).trans (mapEquiv (d := d) e₂) := by
  ext E j x; simp

end API

end StrictPartialFlag

section CompleteFlagToPartial

variable {K : Type u} [DivisionRing K] {n r : ℕ} {V : Type v} [AddCommGroup V] [Module K V]

/-- If the index map $\iota : \mathrm{Fin}\,r \to \mathrm{Fin}(n + 1)$ is strictly monotone, the
forgotten partial flag `F.forgetToPartialFlag hι.monotone` has strictly increasing subspaces. -/
theorem completeFlag_forgetToPartialFlag_strictMono {ι : Fin r → Fin (n + 1)} (hι : StrictMono ι)
    (F : Module.CompleteFlag K n V) :
    StrictMono (F.forgetToPartialFlag hι.monotone).subspace :=
  partialFlag_strictMono_subspace (fun _ _ h ↦ Fin.lt_def.mp (hι h)) _

/-- Strictly monotone index selection $\iota : \mathrm{Fin}\,r \to \mathrm{Fin}(n + 1)$ maps a
`Module.CompleteFlag K n V` to a `StrictPartialFlag`. -/
def StrictPartialFlag.ofCompleteFlag {ι : Fin r → Fin (n + 1)} (hι : StrictMono ι)
    (F : Module.CompleteFlag K n V) :
    StrictPartialFlag K (fun j ↦ (ι j).val) V where
  toPartialFlag := F.forgetToPartialFlag hι.monotone
  strictMono_dim _ _ h := Fin.lt_def.mp (hι h)

/-- The $j$-th subspace of `StrictPartialFlag.ofCompleteFlag hι F` is `F.subspace (ι j)`. -/
@[simp, grind =]
theorem StrictPartialFlag.ofCompleteFlag_subspace {ι : Fin r → Fin (n + 1)} (hι : StrictMono ι)
    (F : Module.CompleteFlag K n V) (j : Fin r) :
    (StrictPartialFlag.ofCompleteFlag hι F).subspace j = F.subspace (ι j) := by rfl

/-- When $\dim_K V = n$, complete flags of length $n$ in $V$ stand in bijection with
`Module.PartialFlag`s of full strict dimension profile $(0, 1, \dots, n)$. -/
def completeFlagEquivFullPartialFlag (hV : Module.finrank K V = n) :
    Module.CompleteFlag K n V ≃ Module.PartialFlag K (fun j : Fin (n + 1) ↦ j.val) V where
  toFun F := F.forgetToPartialFlag monotone_id
  invFun E :=
    { subspace := E.subspace
      subspace_zero := by
        have := E.finiteDimensional
        exact Submodule.finrank_eq_zero.mp (E.finrank_subspace 0)
      subspace_last := by
        have := E.finiteDimensional
        exact Submodule.eq_top_of_finrank_eq ((E.finrank_subspace (Fin.last n)).trans hV.symm)
      mono := E.mono
      finrank_subspace := E.finrank_subspace }
  left_inv F := Module.CompleteFlag.ext (funext fun _ ↦ rfl)
  right_inv E := Module.PartialFlag.ext (funext fun _ ↦ rfl)

/-- Evaluation of `completeFlagEquivFullPartialFlag` on subspaces. -/
@[simp, grind =]
theorem completeFlagEquivFullPartialFlag_subspace (hV : Module.finrank K V = n)
    (F : Module.CompleteFlag K n V) (j : Fin (n + 1)) :
    (completeFlagEquivFullPartialFlag hV F).subspace j = F.subspace j := by rfl

end CompleteFlagToPartial

/-- Positive non-vacuity witness for `StrictPartialFlag` and `IsStrictPartialFlag` on $K^n$:
selecting any strictly monotone sequence of indices $\iota : \mathrm{Fin}\,r \to \mathrm{Fin}(n+1)$
from `Module.stdCompleteFlag K n` yields a strict partial flag. -/
theorem exists_strictPartialFlag (K : Type u) [DivisionRing K] {n r : ℕ}
    {ι : Fin r → Fin (n + 1)} (hι : StrictMono ι) :
    ∃ E : StrictPartialFlag K (fun j ↦ (ι j).val) (Fin n → K),
      IsStrictPartialFlag (fun j ↦ (ι j).val) E.subspace :=
  ⟨StrictPartialFlag.ofCompleteFlag hι (Module.stdCompleteFlag K n),
    (StrictPartialFlag.ofCompleteFlag hι (Module.stdCompleteFlag K n)).isStrictPartialFlag⟩

/-- Positive witness for `StrictPartialFlag` and `IsStrictPartialFlag` of profile $(1, 2)$ in
$\mathbb{Q}^3$. -/
theorem exists_strictPartialFlag_fin_three_rat :
    ∃ E : StrictPartialFlag ℚ ![1, 2] (Fin 3 → ℚ),
      IsStrictPartialFlag ![1, 2] E.subspace := by
  let ι : Fin 2 → Fin 4 := ![1, 2]
  have hι : StrictMono ι := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [ι]
  have hprof : (fun j : Fin 2 ↦ (ι j).val) = ![1, 2] := by
    ext j; fin_cases j <;> rfl
  let E0 := StrictPartialFlag.ofCompleteFlag hι (Module.stdCompleteFlag ℚ 3)
  exact ⟨hprof ▸ E0, (hprof ▸ E0).isStrictPartialFlag⟩

/-- Negative non-tautology witness for `Module.IsCompleteFlag`: for $n > 0$, the constant $\bot$
chain is not a complete flag in $K^n$. -/
theorem exists_not_isCompleteFlag (K : Type u) [DivisionRing K] {n : ℕ} (hn : 0 < n) :
    ∃ F : Fin (n + 1) → Submodule K (Fin n → K), ¬ Module.IsCompleteFlag K n (Fin n → K) F := by
  refine ⟨fun _ ↦ ⊥, fun h ↦ ?_⟩
  have htop := h.2.2.2 (Fin.last n)
  simp only [finrank_bot, Fin.val_last] at htop
  omega

/-- Negative witness for `IsStrictPartialFlag`: a valid `Module.IsPartialFlag ![1, 1]` chain in
$\mathbb{Q}^2$ fails `IsStrictPartialFlag ![1, 1]` because the profile `![1, 1]` is not strictly
monotone. -/
theorem exists_not_isStrictPartialFlag :
    ∃ E : Fin 2 → Submodule ℚ (Fin 2 → ℚ),
      Module.IsPartialFlag ![1, 1] E ∧ ¬ IsStrictPartialFlag ![1, 1] E := by
  let ι : Fin 2 → Fin 3 := fun _ ↦ 1
  have hι : Monotone ι := fun _ _ _ ↦ le_rfl
  have hprof : (fun j : Fin 2 ↦ (ι j).val) = ![1, 1] := by
    ext j; fin_cases j <;> rfl
  let E := ((Module.stdCompleteFlag ℚ 2).forgetToPartialFlag hι).subspace
  refine ⟨E, hprof ▸ ((Module.stdCompleteFlag ℚ 2).forgetToPartialFlag hι).isPartialFlag,
    fun h ↦ ?_⟩
  have hlt : (![1, 1] : Fin 2 → ℕ) 0 < (![1, 1] : Fin 2 → ℕ) 1 := h.2 (by decide)
  simp at hlt

end PartialAndStrictFlags

/-! ### Transitive $\mathrm{GL}_n(K)$-action and homogeneous Borel coset identification -/

section TransitiveBorel

variable (K : Type u) [Field K] (n : ℕ)

/-- **Homogeneous Borel coset theorem for complete flags**: the left action of $\mathrm{GL}_n(K)$
on `Module.CompleteFlag K n (Fin n → K)` is transitive, the stabilizer of
`Module.stdCompleteFlag K n` is `TauCeti.upperTriangularGroup (Fin n) K`, and
`Module.CompleteFlag.equivQuotientUpperTriangular` gives a $\mathrm{GL}_n(K)$-equivariant
bijection $\mathrm{GL}_n(K) / B_n(K) \simeq \mathrm{Fl}_n(K^n)$. -/
theorem glTransitive_stabilizer_borel :
    MulAction.IsPretransitive (Matrix.GeneralLinearGroup (Fin n) K)
        (Module.CompleteFlag K n (Fin n → K)) ∧
      MulAction.stabilizer (Matrix.GeneralLinearGroup (Fin n) K) (Module.stdCompleteFlag K n) =
        TauCeti.upperTriangularGroup (Fin n) K ∧
      (∀ (g : Matrix.GeneralLinearGroup (Fin n) K)
          (q : Matrix.GeneralLinearGroup (Fin n) K ⧸ TauCeti.upperTriangularGroup (Fin n) K),
        Module.CompleteFlag.equivQuotientUpperTriangular (g • q) =
          g • Module.CompleteFlag.equivQuotientUpperTriangular q) ∧
      (∀ g : Matrix.GeneralLinearGroup (Fin n) K,
        Module.CompleteFlag.equivQuotientUpperTriangular (QuotientGroup.mk g) =
          g • Module.stdCompleteFlag K n) :=
  ⟨Module.CompleteFlag.instIsPretransitiveGL,
    Module.CompleteFlag.stabilizer_stdCompleteFlag K n,
    Module.CompleteFlag.equivQuotientUpperTriangular_smul,
    Module.CompleteFlag.equivQuotientUpperTriangular_mk⟩

/-- The $\mathrm{GL}_n(K)$-orbit of `Module.stdCompleteFlag K n` equals all of
`Module.CompleteFlag K n (Fin n → K)`. -/
theorem gl_orbit_stdCompleteFlag_eq_univ :
    MulAction.orbit (Matrix.GeneralLinearGroup (Fin n) K) (Module.stdCompleteFlag K n) =
      Set.univ := by
  ext F
  simp only [MulAction.mem_orbit_iff, Set.mem_univ, iff_true]
  exact Module.CompleteFlag.exists_gl_smul_stdCompleteFlag F

end TransitiveBorel

/-! ### Bruhat cells, reduced-echelon matrices, and affine coordinates -/

section BruhatCells

variable {K : Type u} [Field K] {n : ℕ}

variable (K n) in
/-- The standard complete flag `Module.stdCompleteFlag K n` lies in the identity Bruhat cell
`Module.CompleteFlag.bruhatCell K 1`. -/
theorem stdCompleteFlag_mem_bruhatCell_one :
    Module.stdCompleteFlag K n ∈ Module.CompleteFlag.bruhatCell K (1 : Equiv.Perm (Fin n)) := by
  rw [Module.CompleteFlag.mem_bruhatCell_iff,
    Module.CompleteFlag.equivQuotientUpperTriangular_symm_stdCompleteFlag]
  refine TauCeti.mem_bruhatCell_iff.mpr ⟨1, one_mem _, ?_⟩
  simp

/-- **Reduced column-echelon pivot entries**: in the canonical Bruhat representative `u_c * P_w`,
column `k` has pivot `1` at row `w k`. -/
theorem reducedEchelon_pivot (w : Equiv.Perm (Fin n))
    (c : Finset.univ.inversions ⇑w.symm → K) (k : Fin n) :
    ((((TauCeti.unitriangularInversionGroupEquivFun K w).symm c :
        Matrix.GeneralLinearGroup (Fin n) K) * TauCeti.permutationGL (k := K) w :
          Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) (w k) k = 1 := by
  rw [TauCeti.coe_mul_permutationGL_apply,
    TauCeti.unitriangularInversionGroupEquivFun_symm_apply_self]

/-- **Reduced column-echelon entries below the pivot**: in `u_c * P_w`, every entry strictly below
row `w k` in column `k` vanishes. -/
theorem reducedEchelon_below_pivot (w : Equiv.Perm (Fin n))
    (c : Finset.univ.inversions ⇑w.symm → K) {i k : Fin n} (hik : w k < i) :
    ((((TauCeti.unitriangularInversionGroupEquivFun K w).symm c :
        Matrix.GeneralLinearGroup (Fin n) K) * TauCeti.permutationGL (k := K) w :
          Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) i k = 0 := by
  rw [TauCeti.coe_mul_permutationGL_apply]
  have hnot : (i, w k) ∉ Finset.univ.inversions ⇑w.symm := fun hmem ↦
    lt_asymm hik (Finset.mem_inversions.mp hmem).2.2.1
  exact TauCeti.unitriangularInversionGroupEquivFun_symm_apply_of_notMem_inversions w c
    hik.ne' hnot

/-- **Reduced column-echelon cleared rows**: in `u_c * P_w`, if row `i < w k` already had a pivot
in an earlier column `w.symm i < k`, then the `(i, k)` entry vanishes. -/
theorem reducedEchelon_above_pivot_zero (w : Equiv.Perm (Fin n))
    (c : Finset.univ.inversions ⇑w.symm → K) {i k : Fin n} (hik : i < w k)
    (hpivot : w.symm i < k) :
    ((((TauCeti.unitriangularInversionGroupEquivFun K w).symm c :
        Matrix.GeneralLinearGroup (Fin n) K) * TauCeti.permutationGL (k := K) w :
          Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) i k = 0 := by
  rw [TauCeti.coe_mul_permutationGL_apply]
  have hnot : (i, w k) ∉ Finset.univ.inversions ⇑w.symm := fun hmem ↦ by
    have hinv := (Finset.mem_inversions.mp hmem).2.2.2
    exact lt_asymm hpivot (by simpa using hinv)
  exact TauCeti.unitriangularInversionGroupEquivFun_symm_apply_of_notMem_inversions w c
    hik.ne hnot

/-- **Reduced column-echelon free coordinates**: at each inversion pair `(i, w k)` (`i < w k` and
`k < w.symm i`), the `(i, k)` entry of `u_c * P_w` equals `c ⟨(i, w k), _⟩`. -/
theorem reducedEchelon_inversion_entry (w : Equiv.Perm (Fin n))
    (c : Finset.univ.inversions ⇑w.symm → K) {i k : Fin n} (hik : i < w k)
    (hinv : k < w.symm i) :
    ((((TauCeti.unitriangularInversionGroupEquivFun K w).symm c :
        Matrix.GeneralLinearGroup (Fin n) K) * TauCeti.permutationGL (k := K) w :
          Matrix.GeneralLinearGroup (Fin n) K) : Matrix (Fin n) (Fin n) K) i k =
      c ⟨(i, w k), Finset.mem_inversions.mpr
        ⟨Finset.mem_univ _, Finset.mem_univ _, hik, by simpa using hinv⟩⟩ := by
  rw [TauCeti.coe_mul_permutationGL_apply]
  exact TauCeti.unitriangularInversionGroupEquivFun_symm_apply_of_mem_inversions w c _

/-- The number of inversions of $w^{-1}$ equals the Coxeter length $\ell(w)$. -/
theorem card_inversions_symm_eq_length (n : ℕ) (w : Equiv.Perm (Fin n)) :
    Fintype.card (Finset.univ.inversions ⇑w.symm) =
      (TauCeti.permCoxeterSystem n).length w := by
  rw [Fintype.card_coe, ← (TauCeti.permCoxeterSystem n).length_inv,
    TauCeti.permCoxeterSystem_length_eq_card_inversion, Finset.inversions_univ, Equiv.Perm.coe_inv]

/-- Canonical bijection between the inversion set of $w^{-1}$ and `Fin ℓ(w)`. -/
noncomputable def inversionsEquivFinLength {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Finset.univ.inversions ⇑w.symm ≃ Fin ((TauCeti.permCoxeterSystem n).length w) :=
  Fintype.equivFinOfCardEq (card_inversions_symm_eq_length n w)

variable (K) in
/-- **Explicit affine parameterization** $C_w \simeq K^{\ell(w)}$ of each Bruhat cell
`Module.CompleteFlag.bruhatCell K w` indexed by the Coxeter length / inversion count $\ell(w)$. -/
noncomputable def bruhatCellEquivAffine (w : Equiv.Perm (Fin n)) :
    Module.CompleteFlag.bruhatCell K w ≃ (Fin ((TauCeti.permCoxeterSystem n).length w) → K) :=
  (Module.CompleteFlag.bruhatCellEquivFun K w).trans
    (Equiv.arrowCongr (inversionsEquivFinLength w) (Equiv.refl K))

variable (K) in
/-- Definitional unfolding of `bruhatCellEquivAffine`. -/
theorem bruhatCellEquivAffine_def (w : Equiv.Perm (Fin n)) :
    bruhatCellEquivAffine K w =
      (Module.CompleteFlag.bruhatCellEquivFun K w).trans
        (Equiv.arrowCongr (inversionsEquivFinLength w) (Equiv.refl K)) := by rfl

variable (K) in
/-- Cardinality of a Bruhat cell in $\mathrm{Fl}_n(K^n)$ via `Nat.card`:
`|C_w| = |K| ^ ℓ(w)`. -/
theorem natCard_bruhatCell (w : Equiv.Perm (Fin n)) :
    Nat.card (Module.CompleteFlag.bruhatCell K w) =
      Nat.card K ^ (TauCeti.permCoxeterSystem n).length w := by
  rw [Nat.card_congr (bruhatCellEquivAffine K w), Nat.card_fun, Nat.card_fin]

/-- Over a finite field `F`, any `Fintype` on `Module.CompleteFlag.bruhatCell F w` has
cardinality `(Fintype.card F) ^ ℓ(w)`. -/
theorem card_bruhatCell {F : Type u} [Field F] [Fintype F] (w : Equiv.Perm (Fin n))
    [Fintype (Module.CompleteFlag.bruhatCell F w)] :
    Fintype.card (Module.CompleteFlag.bruhatCell F w) =
      Fintype.card F ^ (TauCeti.permCoxeterSystem n).length w := by
  rw [Fintype.card_congr (bruhatCellEquivAffine F w), Fintype.card_fun, Fintype.card_fin]

end BruhatCells

/-! ### Bruhat cellular partition of $\mathrm{Fl}_n(K^n)$ -/

section BruhatPartition

variable {K : Type u} [Field K] {n : ℕ}

/-- Every complete flag $F \in \mathrm{Fl}_n(K^n)$ belongs to a unique Bruhat cell
`Module.CompleteFlag.bruhatCell K w`. -/
theorem existsUnique_mem_bruhatCell (F : Module.CompleteFlag K n (Fin n → K)) :
    ∃! w : Equiv.Perm (Fin n), F ∈ Module.CompleteFlag.bruhatCell K w := by
  have hmem : F ∈ ⋃ w : Equiv.Perm (Fin n), Module.CompleteFlag.bruhatCell K w := by
    rw [Module.CompleteFlag.iUnion_bruhatCell_eq_univ K n]; exact Set.mem_univ F
  obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hmem
  refine ⟨w, hw, fun w' hw' ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (Module.CompleteFlag.disjoint_bruhatCell_iff.mpr hne) hw' hw

variable (K n) in
/-- **Bruhat cellular partition theorem**: $\mathrm{Fl}_n(K^n) = \bigsqcup_{w \in S_n} C_w$: the
Bruhat cells `Module.CompleteFlag.bruhatCell K` are pairwise disjoint, cover $\mathrm{Fl}_n(K^n)$,
and contain each complete flag uniquely. -/
theorem completeFlag_bruhatPartition :
    Pairwise (Function.onFun Disjoint (Module.CompleteFlag.bruhatCell K (n := n))) ∧
      (⋃ w : Equiv.Perm (Fin n), Module.CompleteFlag.bruhatCell K w) = Set.univ ∧
      ∀ F : Module.CompleteFlag K n (Fin n → K),
        ∃! w : Equiv.Perm (Fin n), F ∈ Module.CompleteFlag.bruhatCell K w :=
  ⟨Module.CompleteFlag.pairwise_disjoint_bruhatCell K n,
    Module.CompleteFlag.iUnion_bruhatCell_eq_univ K n,
    fun F ↦ existsUnique_mem_bruhatCell F⟩

variable (K n) in
/-- Canonical Sigma equivalence $\mathrm{Fl}_n(K^n) \simeq \bigsqcup_{w \in S_n} C_w$. -/
noncomputable def completeFlagEquivSigmaBruhatCell :
    Module.CompleteFlag K n (Fin n → K) ≃
      Σ w : Equiv.Perm (Fin n), Module.CompleteFlag.bruhatCell K w where
  toFun F :=
    ⟨Classical.choose (existsUnique_mem_bruhatCell F),
      ⟨F, (Classical.choose_spec (existsUnique_mem_bruhatCell F)).1⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨w, F, hF⟩
    obtain rfl := (Classical.choose_spec (existsUnique_mem_bruhatCell F)).2 w hF
    rfl

/-- Inverse evaluation of `completeFlagEquivSigmaBruhatCell`. -/
@[simp]
theorem completeFlagEquivSigmaBruhatCell_symm_apply
    (p : Σ w : Equiv.Perm (Fin n), Module.CompleteFlag.bruhatCell K w) :
    (completeFlagEquivSigmaBruhatCell K n).symm p = p.2.1 := by rfl

variable (K n) in
/-- Canonical affine cell decomposition equivalence
$\mathrm{Fl}_n(K^n) \simeq \bigsqcup_{w \in S_n} K^{\ell(w)}$. -/
noncomputable def completeFlagEquivSigmaAffine :
    Module.CompleteFlag K n (Fin n → K) ≃
      Σ w : Equiv.Perm (Fin n), (Fin ((TauCeti.permCoxeterSystem n).length w) → K) :=
  (completeFlagEquivSigmaBruhatCell K n).trans
    (Equiv.sigmaCongrRight fun w ↦ bruhatCellEquivAffine K w)

end BruhatPartition

/-! ### Schubert Poincaré polynomials and finite-field flag enumeration -/

section PoincareAndFiniteField

open scoped Polynomial

/-- The **Schubert Poincaré polynomial** of $\mathrm{Fl}_n$ over a commutative semiring `R`:
$P_n(X) \coloneqq \sum_{w \in S_n} X^{\ell(w)} \in R[X]$. -/
noncomputable def schubertPoincarePolynomial (R : Type u) [CommSemiring R] (n : ℕ) :
    Polynomial R :=
  ∑ w : Equiv.Perm (Fin n),
    (Polynomial.X : Polynomial R) ^ (TauCeti.permCoxeterSystem n).length w

/-- Definitional unfolding of `schubertPoincarePolynomial`. -/
theorem schubertPoincarePolynomial_def (R : Type u) [CommSemiring R] (n : ℕ) :
    schubertPoincarePolynomial R n =
      ∑ w : Equiv.Perm (Fin n),
        (Polynomial.X : Polynomial R) ^ (TauCeti.permCoxeterSystem n).length w := by rfl

/-- Product formula for the Schubert Poincaré polynomial:
$\sum_{w \in S_n} X^{\ell(w)} = \prod_{d = 1}^n (1 + X + \dots + X^{d - 1})$. -/
theorem schubertPoincarePolynomial_eq_prod_Icc (R : Type u) [CommSemiring R] (n : ℕ) :
    schubertPoincarePolynomial R n =
      ∏ d ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range d, (Polynomial.X : Polynomial R) ^ j := by
  rw [schubertPoincarePolynomial_def]
  exact TauCeti.sum_pow_permCoxeterSystem_length (Polynomial.X : Polynomial R) n

/-- Identification of `schubertPoincarePolynomial R n` with the universal polynomial
$q$-factorial `QAnalogue.polyQFactorial R n`. -/
theorem schubertPoincarePolynomial_eq_polyQFactorial (R : Type u) [CommSemiring R] (n : ℕ) :
    schubertPoincarePolynomial R n = QAnalogue.polyQFactorial R n := by
  rw [schubertPoincarePolynomial_eq_prod_Icc, QAnalogue.polyQFactorial_def,
    QAnalogue.qFactorial_eq_prod_Icc]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  rw [QAnalogue.qInt_def]

/-- Evaluating `schubertPoincarePolynomial R n` at $q \in R$ yields `QAnalogue.qFactorial q n`. -/
@[simp, grind =]
theorem eval_schubertPoincarePolynomial {R : Type u} [CommSemiring R] (q : R) (n : ℕ) :
    (schubertPoincarePolynomial R n).eval q = QAnalogue.qFactorial q n := by
  rw [schubertPoincarePolynomial_eq_polyQFactorial, QAnalogue.eval_polyQFactorial]

/-- Evaluating `schubertPoincarePolynomial R n` at $q \in R$ equals
$\sum_{w \in S_n} q^{\ell(w)}$. -/
theorem eval_schubertPoincarePolynomial_eq_sum {R : Type u} [CommSemiring R] (q : R) (n : ℕ) :
    (schubertPoincarePolynomial R n).eval q =
      ∑ w : Equiv.Perm (Fin n), q ^ (TauCeti.permCoxeterSystem n).length w := by
  rw [schubertPoincarePolynomial_def]
  change (Polynomial.evalRingHom q) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp

/-- Base value of `schubertPoincarePolynomial` at $n = 0$. -/
@[simp]
theorem schubertPoincarePolynomial_zero (R : Type u) [CommSemiring R] :
    schubertPoincarePolynomial R 0 = 1 := by
  rw [schubertPoincarePolynomial_eq_polyQFactorial, QAnalogue.polyQFactorial_zero]

/-- Base value of `schubertPoincarePolynomial` at $n = 1$. -/
@[simp]
theorem schubertPoincarePolynomial_one (R : Type u) [CommSemiring R] :
    schubertPoincarePolynomial R 1 = 1 := by
  rw [schubertPoincarePolynomial_eq_polyQFactorial, QAnalogue.polyQFactorial_one]

/-- Step recurrence for `schubertPoincarePolynomial` at $n + 1$. -/
theorem schubertPoincarePolynomial_succ (R : Type u) [CommSemiring R] (n : ℕ) :
    schubertPoincarePolynomial R (n + 1) =
      schubertPoincarePolynomial R n * QAnalogue.polyQInt R (n + 1) := by
  rw [schubertPoincarePolynomial_eq_polyQFactorial, schubertPoincarePolynomial_eq_polyQFactorial,
    QAnalogue.polyQFactorial_succ]

/-- Ring-homomorphism functoriality for `schubertPoincarePolynomial`. -/
@[simp]
theorem map_schubertPoincarePolynomial {R : Type u} {S : Type v} [CommSemiring R]
    [CommSemiring S] (f : R →+* S) (n : ℕ) :
    (schubertPoincarePolynomial R n).map f = schubertPoincarePolynomial S n := by
  rw [schubertPoincarePolynomial_eq_polyQFactorial, schubertPoincarePolynomial_eq_polyQFactorial,
    QAnalogue.map_polyQFactorial]

/-- Over a finite field `F`, the complete flag variety `Module.CompleteFlag F n (Fin n → F)` is
finite. -/
theorem finiteField_completeFlag_finite (F : Type u) [Field F] [Finite F] (n : ℕ) :
    Finite (Module.CompleteFlag F n (Fin n → F)) :=
  Finite.of_equiv _ (completeFlagEquivSigmaAffine F n).symm

/-- Canonical `Fintype` instance on `Module.CompleteFlag F n (Fin n → F)` over a finite field `F`,
scoped to `PaperLib.LinearAlgebra.Flag`. -/
noncomputable scoped instance instFintypeCompleteFlag (F : Type u) [Field F] [Fintype F]
    (n : ℕ) : Fintype (Module.CompleteFlag F n (Fin n → F)) :=
  Fintype.ofEquiv _ (completeFlagEquivSigmaAffine F n).symm

/-- Exact cardinality of $\mathrm{Fl}_n(\mathbb{F}_q^n)$ via `Nat.card`:
$\#\mathrm{Fl}_n(\mathbb{F}_q^n) = [n]_q! = \sum_{w \in S_n} q^{\ell(w)}$. -/
theorem finiteField_completeFlag_natCard_eq_qFactorial (F : Type u) [Field F] [Fintype F]
    (n : ℕ) :
    Nat.card (Module.CompleteFlag F n (Fin n → F)) = QAnalogue.qFactorial (Fintype.card F) n := by
  rw [Nat.card_congr (completeFlagEquivSigmaAffine F n), Nat.card_sigma]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
  rw [← eval_schubertPoincarePolynomial_eq_sum (R := ℕ) (Fintype.card F) n,
    eval_schubertPoincarePolynomial]

/-- Over a finite field `F`, summing the sizes of the affine cells gives
`Fintype.card (Module.CompleteFlag F n (Fin n → F)) = ∑ w : Equiv.Perm (Fin n), |F| ^ ℓ(w)`. -/
theorem finiteField_completeFlag_card_eq_sum_bruhat (F : Type u) [Field F] [Fintype F] (n : ℕ)
    [Fintype (Module.CompleteFlag F n (Fin n → F))] :
    Fintype.card (Module.CompleteFlag F n (Fin n → F)) =
      ∑ w : Equiv.Perm (Fin n), Fintype.card F ^ (TauCeti.permCoxeterSystem n).length w := by
  rw [Fintype.card_congr (completeFlagEquivSigmaAffine F n), Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin]

/-- **Finite-field complete flag enumeration theorem**: over a finite field `F` with
$q = |\mathrm{F}|$, the number of complete flags in `Module.CompleteFlag F n (Fin n → F)` equals
the $q$-factorial $[n]_q! = \sum_{w \in S_n} q^{\ell(w)}$. -/
theorem finiteField_completeFlag_card_qFactorial (F : Type u) [Field F] [Fintype F] (n : ℕ)
    [Fintype (Module.CompleteFlag F n (Fin n → F))] :
    Fintype.card (Module.CompleteFlag F n (Fin n → F)) =
      QAnalogue.qFactorial (Fintype.card F) n := by
  rw [finiteField_completeFlag_card_eq_sum_bruhat,
    ← eval_schubertPoincarePolynomial_eq_sum (R := ℕ) (Fintype.card F) n,
    eval_schubertPoincarePolynomial]

/-- Evaluation form in any commutative semiring `R`: casting $|\mathrm{Fl}_n(F^n)|$ into `R`
equals `(schubertPoincarePolynomial R n).eval (Fintype.card F : R)`. -/
theorem finiteField_completeFlag_card_cast {R : Type v} [CommSemiring R] (F : Type u) [Field F]
    [Fintype F] (n : ℕ) [Fintype (Module.CompleteFlag F n (Fin n → F))] :
    (Fintype.card (Module.CompleteFlag F n (Fin n → F)) : R) =
      (schubertPoincarePolynomial R n).eval (Fintype.card F : R) := by
  rw [finiteField_completeFlag_card_qFactorial, eval_schubertPoincarePolynomial]
  exact QAnalogue.map_qFactorial (Nat.castRingHom R) (Fintype.card F) n

end PoincareAndFiniteField

/-! ### Concrete non-degenerate witnesses over $\mathbb{Q}$ and $\mathbb{Z}/2\mathbb{Z}$ -/

section ConcreteWitnesses

/-- Concrete non-vacuity and Bruhat separation witness over $\mathbb{Q}$ for $n = 2$:
the identity cell $C_1$ and transposition cell $C_{(0\,1)}$ in $\mathrm{Fl}_2(\mathbb{Q}^2)$ are
nonempty, disjoint, and parametrized by $\mathbb{Q}^0$ and $\mathbb{Q}^1$. -/
private theorem witness_bruhat_fin_two_rat :
    ∃ F₁ F₂ : Module.CompleteFlag ℚ 2 (Fin 2 → ℚ),
      F₁ ∈ Module.CompleteFlag.bruhatCell ℚ (1 : Equiv.Perm (Fin 2)) ∧
      F₂ ∈ Module.CompleteFlag.bruhatCell ℚ (Equiv.swap (0 : Fin 2) 1) ∧
      F₁ ≠ F₂ ∧
      (TauCeti.permCoxeterSystem 2).length (Equiv.swap (0 : Fin 2) 1) = 1 := by
  obtain ⟨F₁, hF₁⟩ := Module.CompleteFlag.bruhatCell_nonempty ℚ (1 : Equiv.Perm (Fin 2))
  obtain ⟨F₂, hF₂⟩ := Module.CompleteFlag.bruhatCell_nonempty ℚ (Equiv.swap (0 : Fin 2) 1)
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hlen : (TauCeti.permCoxeterSystem 2).length (Equiv.swap (0 : Fin 2) 1) = 1 := by
    rw [TauCeti.permCoxeterSystem_length_eq_card_inversion]; decide
  exact ⟨F₁, F₂, hF₁, hF₂, fun h ↦
    Set.disjoint_left.mp (Module.CompleteFlag.disjoint_bruhatCell_iff.mpr hne)
      hF₁ (h ▸ hF₂), hlen⟩

/-- Concrete witness over $\mathbb{Q}$ for $n = 3$: the long element $(0\,2)$ has Coxeter length
$3$, its Bruhat cell in $\mathrm{Fl}_3(\mathbb{Q}^3)$ is nonempty, and its Schubert Poincaré
polynomial evaluates at $q = 2$ to $21$. -/
private theorem witness_bruhat_fin_three_rat :
    (TauCeti.permCoxeterSystem 3).length (Equiv.swap (0 : Fin 3) 2) = 3 ∧
      (Module.CompleteFlag.bruhatCell ℚ (Equiv.swap (0 : Fin 3) 2)).Nonempty ∧
      (schubertPoincarePolynomial ℚ 3).eval 2 = 21 := by
  have hlen : (TauCeti.permCoxeterSystem 3).length (Equiv.swap (0 : Fin 3) 2) = 3 := by
    rw [TauCeti.permCoxeterSystem_length_eq_card_inversion]; decide
  have heval : (schubertPoincarePolynomial ℚ 3).eval 2 = 21 := by
    rw [eval_schubertPoincarePolynomial, QAnalogue.qFactorial_eq_prod_Icc]
    norm_num [QAnalogue.qInt_def, Finset.prod_Icc_succ_top]
  exact ⟨hlen, Module.CompleteFlag.bruhatCell_nonempty ℚ (Equiv.swap (0 : Fin 3) 2), heval⟩

/-- Concrete finite-field enumeration witness over $\mathbb{F}_2 = \mathrm{ZMod}\,2$ for
$n = 2$: $|\mathrm{Fl}_2(\mathbb{F}_2^2)| = [2]_2! = 3$. -/
private theorem witness_completeFlag_fin_two_zmod_two :
    Fintype.card (Module.CompleteFlag (ZMod 2) 2 (Fin 2 → ZMod 2)) = 3 := by
  rw [finiteField_completeFlag_card_qFactorial, ZMod.card, QAnalogue.qFactorial_eq_prod_Icc]
  decide

/-- Concrete finite-field enumeration witness over $\mathbb{F}_2 = \mathrm{ZMod}\,2$ for
$n = 3$: $|\mathrm{Fl}_3(\mathbb{F}_2^3)| = [3]_2! = 21$. -/
private theorem witness_completeFlag_fin_three_zmod_two :
    Fintype.card (Module.CompleteFlag (ZMod 2) 3 (Fin 3 → ZMod 2)) = 21 := by
  rw [finiteField_completeFlag_card_qFactorial, ZMod.card, QAnalogue.qFactorial_eq_prod_Icc]
  decide

end ConcreteWitnesses

end PaperLib.LinearAlgebra.Flag
