module

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Subspace Codes and the Grassmann Subspace Metric

This module develops the foundational metric and coding-theoretic API for subspace codes over an
arbitrary field $F$ and vector space $V$ (typically finite-dimensional):

1. **Subspace metric (`SubspaceCode.subspaceDist`)**: for subspaces $U, W \le V$,
   $$d_S(U, W) := \dim_F(U + W) - \dim_F(U \cap W),$$
   together with its symmetric identity
   $d_S(U, W) = \dim_F U + \dim_F W - 2 \dim_F(U \cap W)$ (under `[FiniteDimensional F V]` or
   finite-dimensionality of $U, W$), nonnegativity, reflexivity, symmetry, identity of
   indiscernibles (for finite-dimensional subspaces), triangle inequality, invariance under linear
   equivalences, and maximum-distance characterization $d_S(U, W) = \dim_F U + \dim_F W \iff
   U \cap W = \bot$.
2. **Constant-dimension and constant-distance subspace codes**:
   `SubspaceCode.IsConstantDimCode` (every codeword $U \in C$ has vectorial dimension $t$),
   `SubspaceCode.IsConstantDistCode` (every distinct pair $U, W \in C$ satisfies $d_S(U, W) = d$),
   the constant-dimension distance formula $d_S(U, W) = 2(t - \dim_F(U \cap W))$, equivalence of
   constant-dimension-$t$ constant-distance-$2t$ codes with pairwise-disjoint families of
   $t$-subspaces, monotonicity under subsets, and transport along `LinearEquiv`.
3. **Concrete witnesses**: nontrivial positive and negative witnesses for `IsConstantDimCode` and
   `IsConstantDistCode` over any field $F$ on `Fin 2 → F`.

## Main declarations

* `SubspaceCode.subspaceDist`, `SubspaceCode.subspaceDist_def`,
  `SubspaceCode.subspaceDist_self`, `SubspaceCode.subspaceDist_comm`,
  `SubspaceCode.subspaceDist_eq_add_sub_two_mul`,
  `SubspaceCode.subspaceDist_eq_zero_iff`,
  `SubspaceCode.subspaceDist_triangle`,
  `SubspaceCode.subspaceDist_map`,
  `SubspaceCode.subspaceDist_eq_add_iff_disjoint`: Grassmann subspace distance and metric axioms.
* `SubspaceCode.IsConstantDimCode`, `SubspaceCode.isConstantDimCode_iff`,
  `SubspaceCode.IsConstantDistCode`, `SubspaceCode.isConstantDistCode_iff`: constant-dimension and
  constant-distance subspace codes.
* `SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq`,
  `SubspaceCode.isConstantDistCode_two_mul_iff_pairwise_disjoint`,
  `SubspaceCode.IsConstantDimCode.map`, `SubspaceCode.IsConstantDistCode.map`:
  constant-dimension distance reduction, spread-code equivalence, and linear-isomorphism transport.
* `SubspaceCode.exists_isConstantDimCode_and_isConstantDistCode_fin_two`,
  `SubspaceCode.exists_not_isConstantDimCode_fin_two`,
  `SubspaceCode.exists_not_isConstantDistCode_fin_two`: positive and negative witnesses over any
  field.
-/

@[expose] public section

namespace SubspaceCode

section SubspaceDistance

variable {F V W : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- The Grassmann subspace distance $d_S(U, U') = \dim_F(U + U') - \dim_F(U \cap U')$ between two
$F$-subspaces of $V$. -/
noncomputable def subspaceDist (U U' : Submodule F V) : ℕ :=
  Module.finrank F ↥(U ⊔ U') - Module.finrank F ↥(U ⊓ U')

/-- Definitional unfolding of `SubspaceCode.subspaceDist`. -/
lemma subspaceDist_def (U U' : Submodule F V) :
    subspaceDist U U' = Module.finrank F ↥(U ⊔ U') - Module.finrank F ↥(U ⊓ U') := rfl

/-- The subspace distance from a subspace to itself is zero. -/
@[simp, grind =] lemma subspaceDist_self (U : Submodule F V) : subspaceDist U U = 0 := by
  rw [subspaceDist_def, sup_idem, inf_idem, Nat.sub_self]

/-- The subspace distance is symmetric. -/
lemma subspaceDist_comm (U U' : Submodule F V) : subspaceDist U U' = subspaceDist U' U := by
  rw [subspaceDist_def, subspaceDist_def, sup_comm, inf_comm]

/-- Grassmann dimension formula for subspace distance:
$d_S(U, U') = \dim_F U + \dim_F U' - 2 \dim_F(U \cap U')$. -/
lemma subspaceDist_eq_add_sub_two_mul [FiniteDimensional F V] (U U' : Submodule F V) :
    subspaceDist U U' =
      Module.finrank F U + Module.finrank F U' - 2 * Module.finrank F ↥(U ⊓ U') := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U U'
  have hle : Module.finrank F ↥(U ⊓ U') ≤ Module.finrank F ↥(U ⊔ U') :=
    Submodule.finrank_mono inf_le_sup
  rw [subspaceDist_def]
  omega

/-- Equivalent additive form $d_S(U, U') + 2 \dim_F(U \cap U') = \dim_F U + \dim_F U'$. -/
lemma subspaceDist_add_two_mul_finrank_inf [FiniteDimensional F V] (U U' : Submodule F V) :
    subspaceDist U U' + 2 * Module.finrank F ↥(U ⊓ U') =
      Module.finrank F U + Module.finrank F U' := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U U'
  have hle : Module.finrank F ↥(U ⊓ U') ≤ Module.finrank F ↥(U ⊔ U') :=
    Submodule.finrank_mono inf_le_sup
  rw [subspaceDist_def]
  omega

/-- Subspace distance vanishes if and only if the two subspaces coincide. -/
@[simp] lemma subspaceDist_eq_zero_iff [FiniteDimensional F V] {U U' : Submodule F V} :
    subspaceDist U U' = 0 ↔ U = U' := by
  constructor
  · intro h0
    have hle : Module.finrank F ↥(U ⊓ U') ≤ Module.finrank F ↥(U ⊔ U') :=
      Submodule.finrank_mono inf_le_sup
    have heq : Module.finrank F ↥(U ⊓ U') = Module.finrank F ↥(U ⊔ U') := by
      rw [subspaceDist_def] at h0; omega
    have hinf_eq_sup : U ⊓ U' = U ⊔ U' :=
      Submodule.eq_of_le_of_finrank_eq inf_le_sup heq
    exact le_antisymm (le_sup_left.trans (hinf_eq_sup.symm.le.trans inf_le_right))
      (le_sup_right.trans (hinf_eq_sup.symm.le.trans inf_le_left))
  · rintro rfl; exact subspaceDist_self U

/-- Distance between a subspace and the trivial subspace $\bot$ equals its dimension. -/
@[simp, grind =] lemma subspaceDist_bot_right (U : Submodule F V) :
    subspaceDist U ⊥ = Module.finrank F U := by
  rw [subspaceDist_def, sup_bot_eq, inf_bot_eq, finrank_bot, Nat.sub_zero]

/-- Distance between $\bot$ and a subspace equals its dimension. -/
@[simp, grind =] lemma subspaceDist_bot_left (U : Submodule F V) :
    subspaceDist ⊥ U = Module.finrank F U := by
  rw [subspaceDist_def, bot_sup_eq, bot_inf_eq, finrank_bot, Nat.sub_zero]

/-- Upper bound $d_S(U, U') \le \dim_F U + \dim_F U'$. -/
lemma subspaceDist_le_add [FiniteDimensional F V] (U U' : Submodule F V) :
    subspaceDist U U' ≤ Module.finrank F U + Module.finrank F U' := by
  rw [subspaceDist_eq_add_sub_two_mul]; exact Nat.sub_le _ _

/-- Maximum distance $d_S(U, U') = \dim_F U + \dim_F U'$ holds if and only if $U$ and $U'$ are
disjoint ($U \cap U' = \bot$). -/
lemma subspaceDist_eq_add_iff_disjoint [FiniteDimensional F V] (U U' : Submodule F V) :
    subspaceDist U U' = Module.finrank F U + Module.finrank F U' ↔ Disjoint U U' := by
  have hadd := subspaceDist_add_two_mul_finrank_inf U U'
  constructor
  · intro heq
    have h0 : Module.finrank F ↥(U ⊓ U') = 0 := by omega
    rw [disjoint_iff]
    exact Submodule.finrank_eq_zero.mp h0
  · intro hdisj
    rw [disjoint_iff] at hdisj
    rw [hdisj, finrank_bot] at hadd
    omega

/-- Triangle inequality for the Grassmann subspace metric:
$d_S(U_1, U_3) \le d_S(U_1, U_2) + d_S(U_2, U_3)$. -/
theorem subspaceDist_triangle [FiniteDimensional F V] (U₁ U₂ U₃ : Submodule F V) :
    subspaceDist U₁ U₃ ≤ subspaceDist U₁ U₂ + subspaceDist U₂ U₃ := by
  have h12 := subspaceDist_add_two_mul_finrank_inf U₁ U₂
  have h23 := subspaceDist_add_two_mul_finrank_inf U₂ U₃
  have h13 := subspaceDist_add_two_mul_finrank_inf U₁ U₃
  have h123 : Module.finrank F ↥((U₁ ⊓ U₂) ⊔ (U₂ ⊓ U₃)) +
      Module.finrank F ↥((U₁ ⊓ U₂) ⊓ (U₂ ⊓ U₃)) =
      Module.finrank F ↥(U₁ ⊓ U₂) + Module.finrank F ↥(U₂ ⊓ U₃) :=
    Submodule.finrank_sup_add_finrank_inf_eq (U₁ ⊓ U₂) (U₂ ⊓ U₃)
  have hsup_le : Module.finrank F ↥((U₁ ⊓ U₂) ⊔ (U₂ ⊓ U₃)) ≤ Module.finrank F U₂ :=
    Submodule.finrank_mono (sup_le inf_le_right inf_le_left)
  have hinf_le : Module.finrank F ↥((U₁ ⊓ U₂) ⊓ (U₂ ⊓ U₃)) ≤ Module.finrank F ↥(U₁ ⊓ U₃) :=
    Submodule.finrank_mono
      (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right))
  omega

/-- Subspace distance is invariant under linear equivalences. -/
lemma subspaceDist_map (e : V ≃ₗ[F] W) (U U' : Submodule F V) :
    subspaceDist (U.map e.toLinearMap) (U'.map e.toLinearMap) = subspaceDist U U' := by
  have hsup : U.map e.toLinearMap ⊔ U'.map e.toLinearMap = (U ⊔ U').map e.toLinearMap :=
    (Submodule.map_sup U U' e.toLinearMap).symm
  have hinf : U.map e.toLinearMap ⊓ U'.map e.toLinearMap = (U ⊓ U').map e.toLinearMap :=
    (Submodule.map_inf e.toLinearMap e.injective).symm
  rw [subspaceDist_def, subspaceDist_def, hsup, hinf,
    LinearEquiv.finrank_map_eq e (U ⊔ U'), LinearEquiv.finrank_map_eq e (U ⊓ U')]

/-- Constant-dimension distance formula: if $\dim_F U = \dim_F U' = t$, then
$d_S(U, U') = 2(t - \dim_F(U \cap U'))$. -/
lemma subspaceDist_eq_two_mul_sub_of_finrank_eq [FiniteDimensional F V] {t : ℕ}
    {U U' : Submodule F V} (hU : Module.finrank F U = t) (hU' : Module.finrank F U' = t) :
    subspaceDist U U' = 2 * (t - Module.finrank F ↥(U ⊓ U')) := by
  have hle : Module.finrank F ↥(U ⊓ U') ≤ t := hU ▸ Submodule.finrank_mono inf_le_left
  rw [subspaceDist_eq_add_sub_two_mul, hU, hU']
  omega

end SubspaceDistance

section CodePredicates

variable {F V W : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- A set $C$ of $F$-subspaces of $V$ is a *constant-dimension $t$ subspace code* if every subspace
$U \in C$ has vectorial dimension $\dim_F U = t$. -/
def IsConstantDimCode (t : ℕ) (C : Set (Submodule F V)) : Prop :=
  ∀ U ∈ C, Module.finrank F U = t

/-- Unfolding characterization of `SubspaceCode.IsConstantDimCode`. -/
@[simp, grind =] lemma isConstantDimCode_iff {t : ℕ} {C : Set (Submodule F V)} :
    IsConstantDimCode t C ↔ ∀ U ∈ C, Module.finrank F U = t := Iff.rfl

/-- A set $C$ of $F$-subspaces of $V$ is a *constant-distance $d$ subspace code* if every two
distinct subspaces $U, U' \in C$ satisfy $d_S(U, U') = d$. -/
def IsConstantDistCode (d : ℕ) (C : Set (Submodule F V)) : Prop :=
  ∀ U ∈ C, ∀ U' ∈ C, U ≠ U' → subspaceDist U U' = d

/-- Unfolding characterization of `SubspaceCode.IsConstantDistCode`. -/
@[simp, grind =] lemma isConstantDistCode_iff {d : ℕ} {C : Set (Submodule F V)} :
    IsConstantDistCode d C ↔ ∀ U ∈ C, ∀ U' ∈ C, U ≠ U' → subspaceDist U U' = d := Iff.rfl

/-- Subsets inherit `IsConstantDimCode`. -/
lemma IsConstantDimCode.mono {t : ℕ} {C C' : Set (Submodule F V)}
    (hC : IsConstantDimCode t C) (hsub : C' ⊆ C) : IsConstantDimCode t C' :=
  fun U hU ↦ hC U (hsub hU)

/-- Subsets inherit `IsConstantDistCode`. -/
lemma IsConstantDistCode.mono {d : ℕ} {C C' : Set (Submodule F V)}
    (hC : IsConstantDistCode d C) (hsub : C' ⊆ C) : IsConstantDistCode d C' :=
  fun U hU U' hU' hne ↦ hC U (hsub hU) U' (hsub hU') hne

/-- The empty set is a constant-dimension $t$ code for every $t$. -/
lemma isConstantDimCode_empty (t : ℕ) :
    IsConstantDimCode t (∅ : Set (Submodule F V)) := by simp

/-- The empty set is a constant-distance $d$ code for every $d$. -/
lemma isConstantDistCode_empty (d : ℕ) :
    IsConstantDistCode d (∅ : Set (Submodule F V)) := by simp

/-- Transport of `IsConstantDimCode` along a linear equivalence. -/
lemma IsConstantDimCode.map {t : ℕ} {C : Set (Submodule F V)} (hC : IsConstantDimCode t C)
    (e : V ≃ₗ[F] W) : IsConstantDimCode t ((Submodule.map e.toLinearMap) '' C) := by
  rintro _ ⟨U, hU, rfl⟩
  rw [LinearEquiv.finrank_map_eq, hC U hU]

/-- Transport of `IsConstantDistCode` along a linear equivalence. -/
lemma IsConstantDistCode.map {d : ℕ} {C : Set (Submodule F V)} (hC : IsConstantDistCode d C)
    (e : V ≃ₗ[F] W) : IsConstantDistCode d ((Submodule.map e.toLinearMap) '' C) := by
  rintro _ ⟨U, hU, rfl⟩ _ ⟨U', hU', rfl⟩ hne
  rw [subspaceDist_map]
  exact hC U hU U' hU' fun h ↦ hne (congr_arg _ h)

/-- A constant-dimension $t$ subspace code has constant distance $2t$ if and only if its codewords
are pairwise disjoint ($U \cap U' = \bot$ for all distinct $U, U' \in C$). -/
theorem isConstantDistCode_two_mul_iff_pairwise_disjoint [FiniteDimensional F V] {t : ℕ}
    {C : Set (Submodule F V)} (hdim : IsConstantDimCode t C) :
    IsConstantDistCode (2 * t) C ↔ C.Pairwise Disjoint := by
  constructor
  · intro hdist U hU U' hU' hne
    rw [← subspaceDist_eq_add_iff_disjoint, hdim U hU, hdim U' hU', ← two_mul]
    exact hdist U hU U' hU' hne
  · intro hpair U hU U' hU' hne
    have hadd : 2 * t = Module.finrank F U + Module.finrank F U' := by
      rw [two_mul, hdim U hU, hdim U' hU']
    rw [hadd, subspaceDist_eq_add_iff_disjoint]
    exact hpair hU hU' hne

end CodePredicates

section ConcreteWitnesses

/-- Positive witness over any field $F$: the two coordinate lines in $F^2$ form a constant-dimension
`1`, constant-distance `2` subspace code of cardinality `2`. -/
theorem exists_isConstantDimCode_and_isConstantDistCode_fin_two (F : Type*) [Field F] :
    ∃ C : Set (Submodule F (Fin 2 → F)),
      IsConstantDimCode 1 C ∧ IsConstantDistCode 2 C ∧ C.ncard = 2 := by
  let e₀ : Fin 2 → F := Pi.single 0 1
  let e₁ : Fin 2 → F := Pi.single 1 1
  let L₀ : Submodule F (Fin 2 → F) := Submodule.span F {e₀}
  let L₁ : Submodule F (Fin 2 → F) := Submodule.span F {e₁}
  have h0 : e₀ ≠ 0 := by
    intro h
    have h00 := congr_fun h 0
    simp [e₀] at h00
  have h1 : e₁ ≠ 0 := by
    intro h
    have h11 := congr_fun h 1
    simp [e₁] at h11
  have hd0 : Module.finrank F L₀ = 1 := finrank_span_singleton h0
  have hd1 : Module.finrank F L₁ = 1 := finrank_span_singleton h1
  have hdisj : Disjoint L₀ L₁ := by
    rw [Submodule.disjoint_def]
    intro x hx0 hx1
    rw [Submodule.mem_span_singleton] at hx0 hx1
    obtain ⟨a, rfl⟩ := hx0
    obtain ⟨b, hb⟩ := hx1
    have h0eq : a = 0 := by
      have := congr_fun hb 0
      simpa [e₀, e₁] using this.symm
    simp [h0eq]
  have hne : L₀ ≠ L₁ := by
    intro heq
    have hmem : e₀ ∈ L₁ := heq ▸ Submodule.subset_span (Set.mem_singleton _)
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨b, hb⟩ := hmem
    have h00 := congr_fun hb 0
    simp [e₀, e₁] at h00
  refine ⟨{L₀, L₁}, ?_, ?_, Set.ncard_pair hne⟩
  · intro U hU
    rcases hU with rfl | rfl <;> assumption
  · have hdim : IsConstantDimCode 1 ({L₀, L₁} : Set (Submodule F (Fin 2 → F))) := fun U hU ↦ by
      rcases hU with rfl | rfl <;> assumption
    have h2 : IsConstantDistCode (2 * 1) ({L₀, L₁} : Set (Submodule F (Fin 2 → F))) := by
      rw [isConstantDistCode_two_mul_iff_pairwise_disjoint hdim]
      intro U hU U' hU' hUU'
      rcases hU with rfl | rfl <;> rcases hU' with rfl | rfl
      · exact (hUU' rfl).elim
      · exact hdisj
      · exact hdisj.symm
      · exact (hUU' rfl).elim
    exact h2

/-- Negative witness for `IsConstantDimCode`: `{⊥, ⊤}` in $F^2$ is not a constant-dimension `1`
code. -/
theorem exists_not_isConstantDimCode_fin_two (F : Type*) [Field F] :
    ¬ IsConstantDimCode 1 ({⊥, ⊤} : Set (Submodule F (Fin 2 → F))) := by
  intro h
  have h0 := h ⊥ (by simp)
  rw [finrank_bot] at h0
  omega

/-- Negative witness for `IsConstantDistCode`: `{⊥, span {e₀}, ⊤}` in $F^2$ has distances `1` and
`2`, so it is not a constant-distance `2` code. -/
theorem exists_not_isConstantDistCode_fin_two (F : Type*) [Field F] :
    ¬ IsConstantDistCode 2
      ({⊥, Submodule.span F {(Pi.single (0 : Fin 2) (1 : F) : Fin 2 → F)}, ⊤} :
        Set (Submodule F (Fin 2 → F))) := by
  intro h
  let e₀ : Fin 2 → F := Pi.single 0 1
  let L₀ : Submodule F (Fin 2 → F) := Submodule.span F {e₀}
  have h0 : e₀ ≠ 0 := by
    intro hz
    have h00 := congr_fun hz 0
    simp [e₀] at h00
  have hne : (⊥ : Submodule F (Fin 2 → F)) ≠ L₀ := by
    intro heq
    have hmem : e₀ ∈ (⊥ : Submodule F (Fin 2 → F)) :=
      heq ▸ Submodule.subset_span (Set.mem_singleton _)
    exact h0 (by simpa using hmem)
  have hd := h ⊥ (by simp) L₀ (by simp [L₀, e₀]) hne
  rw [subspaceDist_bot_left, finrank_span_singleton h0] at hd
  omega

end ConcreteWitnesses

end SubspaceCode
