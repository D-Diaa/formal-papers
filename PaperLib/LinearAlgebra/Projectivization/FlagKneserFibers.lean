/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SetFamily.SubspaceExtremal
public import PaperLib.LinearAlgebra.Projectivization.FlagKneser

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds
import PaperLib.LinearAlgebra.Projectivization.FlagKneserAvoidance
import PaperLib.LinearAlgebra.Projectivization.FlagKneserChromatic
import PaperLib.LinearAlgebra.Projectivization.FlagKneserColoring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.FieldTheory.Finiteness

/-!
# Projective Point–Line Flag Fiber and Slice Bounds

This module establishes local projective fiber bounds and upper-slice counts for
$(n, n + 1)$-subspace flags in a $(2n + 1)$-dimensional vector space $V$ over a finite field or
division ring $F$ of cardinality $q = \mathrm{Nat.card}\,F$:

1. **Hyperplane and external-line point–line fiber bounds (`PaperLib.ProjectiveFlag`)**:
   - `natCard_subspace_inter_point_le_hyperplane`: at most $q^{n^2 - n}$ subspaces $A \le H$ of
     dimension $n$ satisfy $A \sqcap S_0 = R$ for a fixed $(n + 2)$-subspace $S_0$, hyperplane $H$,
     and point $R \le S_0$.
   - `natCard_flag_inter_pointLine_hyperplane_le`: at most $q^{n^2 - n}$ flags $(A, B)$ with
     $B \le H$ satisfy $A \sqcap S_0 = R$ and $B \sqcap S_0 = M$.
   - `natCard_flag_inter_pointLine_case4_out_le`: at most $q^{n^2 - n}$ flags $(A, B)$ with
     $L \le B$ satisfy $A \sqcap S_0 = R$ and $B \sqcap S_0 = M$ for an external line
     $L \not\le S_0$ meeting $M$ at $P \ne R$ (when $n \ge 3$ and $q \ge 1000$).
2. **Upper $(n + 1)$-slice counts and point/type partitions**:
   - `natCard_upper_slices_pointHyperplane_le` and `natCard_upper_slices_line_le`: both
     $(P, H)$-interval slices and $L$-containing $(n + 1)$-slices have cardinality at most
     $\binom{2n - 1}{n}_q$.
   - `natCard_subspace_points_split` and `natCard_partition_three`: projective point partition
     inside an $(n + 2)$-subspace $S_0$ and three-way Bool partition identity.

## Main definitions

No new public structures or types are introduced; all results use `_root_.Submodule F V`,
`_root_.Submodule.SubspaceFlag F V`, and `qBinom`.

## Main results

- `PaperLib.ProjectiveFlag.natCard_partition_three`
- `PaperLib.ProjectiveFlag.natCard_subspace_points_split`
- `PaperLib.ProjectiveFlag.natCard_upper_slices_pointHyperplane_le`
- `PaperLib.ProjectiveFlag.natCard_upper_slices_line_le`
- `PaperLib.ProjectiveFlag.natCard_subspace_inter_point_le_hyperplane`
- `PaperLib.ProjectiveFlag.natCard_flag_inter_pointLine_hyperplane_le`
- `PaperLib.ProjectiveFlag.natCard_flag_inter_pointLine_case4_out_le`

## References

- J. D'haeseleer, K. Metsch, and D. Werner, *On the chromatic number of some generalized Kneser
  graphs*, J. Combin. Des. **31** (2023), doi:10.1002/jcd.21875.
- J. D'haeseleer, K. Metsch, and D. Werner, *On the chromatic number of two generalized Kneser
  graphs*, European J. Combin. **101** (2022), 103474, doi:10.1016/j.ejc.2021.103474.
-/

public section

namespace PaperLib.ProjectiveFlag

private lemma natCard_split_pred {α : Type*} [Finite α] (p : α → Prop) :
    Nat.card {a : α // p a} + Nat.card {a : α // ¬ p a} = Nat.card α := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl p)

/-- Three-way cardinality partition of a finite type by three mutually exclusive and exhaustive
Boolean predicates. -/
theorem natCard_partition_three {α : Type*} [Finite α] (p₁ p₂ p₃ : α → Bool)
    (hpart : ∀ a : α, (p₁ a ∧ ¬ p₂ a ∧ ¬ p₃ a) ∨ (¬ p₁ a ∧ p₂ a ∧ ¬ p₃ a) ∨
      (¬ p₁ a ∧ ¬ p₂ a ∧ p₃ a)) :
    Nat.card {a : α // p₁ a} + Nat.card {a : α // p₂ a} + Nat.card {a : α // p₃ a} =
      Nat.card α := by
  classical
  let e : α ≃ {a : α // p₁ a} ⊕ ({a : α // p₂ a} ⊕ {a : α // p₃ a}) :=
    { toFun := fun a ↦
        if h1 : p₁ a then Sum.inl ⟨a, h1⟩
        else if h2 : p₂ a then Sum.inr (Sum.inl ⟨a, h2⟩)
        else Sum.inr (Sum.inr ⟨a, by
          rcases hpart a with h | h | h
          · exact absurd h.1 h1
          · exact absurd h.2.1 h2
          · exact h.2.2⟩)
      invFun := fun s ↦ match s with
        | Sum.inl a => a.1
        | Sum.inr (Sum.inl a) => a.1
        | Sum.inr (Sum.inr a) => a.1
      left_inv := fun a ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with a | a | a
        · simp [a.2]
        · rcases hpart a.1 with h | h | h
          · exact absurd a.2 h.2.1
          · simp [h.1, h.2.1]
          · exact absurd a.2 h.2.1
        · rcases hpart a.1 with h | h | h
          · exact absurd a.2 h.2.2
          · exact absurd a.2 h.2.2
          · simp [h.1, h.2.1] }
  have hc := Nat.card_congr e
  rw [Nat.card_sum, Nat.card_sum] at hc
  omega

/-- Point-counting split inside an $(n + 2)$-dimensional subspace $S_0 \le V$: the points of $S_0$
inside and outside any point set $\mathcal{P}$ sum to $\binom{n + 2}{1}_q$. -/
theorem natCard_subspace_points_split {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n : ℕ}
    {S₀ : _root_.Submodule F V} (hS₀ : Module.finrank F S₀ = n + 2)
    (Pset : Set (_root_.Submodule F V)) (hPset : ∀ P ∈ Pset, Module.finrank F P = 1) :
    Nat.card {P : _root_.Submodule F V // P ∈ Pset ∧ P ≤ S₀} +
        Nat.card {R : _root_.Submodule F V // Module.finrank F R = 1 ∧ R ≤ S₀ ∧ R ∉ Pset} =
      qBinom (Nat.card F) (n + 2) 1 := by
  have : Finite V := Module.finite_of_finite F
  let Pts := {R : _root_.Submodule F V // Module.finrank F R = 1 ∧ R ≤ S₀}
  have hPts : Nat.card Pts = qBinom (Nat.card F) (n + 2) 1 := by
    have hc := _root_.Submodule.natCard_le_and_finrank_eq S₀ 1
    rw [hS₀] at hc
    rw [← hc]
    exact Nat.card_congr
      { toFun := fun R ↦ ⟨R.1, R.2.2, R.2.1⟩
        invFun := fun R ↦ ⟨R.1, R.2.2, R.2.1⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hsplit := natCard_split_pred (fun R : Pts ↦ R.1 ∈ Pset)
  have h1 : Nat.card {R : Pts // R.1 ∈ Pset} =
      Nat.card {P : _root_.Submodule F V // P ∈ Pset ∧ P ≤ S₀} :=
    Nat.card_congr
      { toFun := fun R ↦ ⟨R.1.1, R.2, R.1.2.2⟩
        invFun := fun P ↦ ⟨⟨P.1, hPset P.1 P.2.1, P.2.2⟩, P.2.1⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have h2 : Nat.card {R : Pts // R.1 ∉ Pset} =
      Nat.card {R : _root_.Submodule F V // Module.finrank F R = 1 ∧ R ≤ S₀ ∧ R ∉ Pset} :=
    Nat.card_congr
      { toFun := fun R ↦ ⟨R.1.1, R.1.2.1, R.1.2.2, R.2⟩
        invFun := fun R ↦ ⟨⟨R.1, R.2.1, R.2.2.1⟩, R.2.2.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [h1, h2, hPts] at hsplit
  exact hsplit

/-- Upper $(n + 1)$-slice count inside a $(P, H)$-interval: exactly $\binom{2n - 1}{n}_q$
subspaces $B$ of dimension $n + 1$ satisfy $P \le B \le H$ when $\dim_F P = 1$ and
$\dim_F H = 2n$. -/
theorem natCard_upper_slices_pointHyperplane_le {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n : ℕ}
    {P H : _root_.Submodule F V} (hP : Module.finrank F P = 1) (hH : Module.finrank F H = 2 * n)
    (hPH : P ≤ H) :
    Nat.card {B : _root_.Submodule F V // Module.finrank F B = n + 1 ∧ P ≤ B ∧ B ≤ H} =
      qBinom (Nat.card F) (2 * n - 1) n := by
  have : Finite V := Module.finite_of_finite F
  have hcnt := _root_.Submodule.natCard_le_and_le_and_finrank_eq hPH n
  rw [hH, hP] at hcnt
  rw [← hcnt]
  exact Nat.card_congr
    { toFun := fun B ↦ ⟨B.1, B.2.2.1, B.2.2.2, by rw [B.2.1, add_comm]⟩
      invFun := fun B ↦ ⟨B.1, by rw [B.2.2.2, add_comm], B.2.1, B.2.2.1⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Upper $(n + 1)$-slice count through a line $L$: exactly $\binom{2n - 1}{n}_q$ subspaces $B$
of dimension $n + 1$ contain a fixed $2$-subspace $L$ in a $(2n + 1)$-dimensional space $V$
for $n \ge 1$. -/
theorem natCard_upper_slices_line_le {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n : ℕ} (hn : 1 ≤ n)
    (hV : Module.finrank F V = 2 * n + 1) {L : _root_.Submodule F V}
    (hL : Module.finrank F L = 2) :
    Nat.card {B : _root_.Submodule F V // Module.finrank F B = n + 1 ∧ L ≤ B} =
      qBinom (Nat.card F) (2 * n - 1) n := by
  have : Finite V := Module.finite_of_finite F
  have hcnt := _root_.Submodule.natCard_le_and_le_and_finrank_eq (le_top : L ≤ ⊤) (n - 1)
  rw [finrank_top, hV, hL, show 2 * n + 1 - 2 = 2 * n - 1 by omega,
    ← qBinom_symm (Nat.card F) (by omega : n - 1 ≤ 2 * n - 1),
    show 2 * n - 1 - (n - 1) = n by omega] at hcnt
  rw [← hcnt]
  exact Nat.card_congr
    { toFun := fun B ↦ ⟨B.1, B.2.2, le_top, by rw [B.2.1]; omega⟩
      invFun := fun B ↦ ⟨B.1, by rw [B.2.2.2]; omega, B.2.1⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- Fiber count for $n$-subspaces inside a hyperplane $H$ meeting a fixed $(n + 2)$-subspace
$S_0$ at a fixed point $R \le S_0$: at most $q^{n^2 - n}$ such subspaces exist. -/
theorem natCard_subspace_inter_point_le_hyperplane {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n : ℕ} (hn : 1 ≤ n)
    (hV : Module.finrank F V = 2 * n + 1) {S₀ H R : _root_.Submodule F V}
    (hS₀ : Module.finrank F S₀ = n + 2) (hH : Module.finrank F H = 2 * n)
    (hR : Module.finrank F R = 1) (hRS₀ : R ≤ S₀) :
    Nat.card {A : _root_.Submodule F V // Module.finrank F A = n ∧ A ⊓ S₀ = R ∧ A ≤ H} ≤
      Nat.card F ^ (n ^ 2 - n) := by
  have : Finite V := Module.finite_of_finite F
  by_cases hRH : R ≤ H
  · by_cases hS₀H : S₀ ≤ H
    · have hempty : IsEmpty {A : _root_.Submodule F V //
          Module.finrank F A = n ∧ A ⊓ S₀ = R ∧ A ≤ H} := ⟨fun A ↦ by
        have hsup_le : Module.finrank F ↥(A.1 ⊔ S₀) ≤ Module.finrank F H :=
          _root_.Submodule.finrank_mono (sup_le A.2.2.2 hS₀H)
        have hgrass := _root_.Submodule.finrank_sup_add_finrank_inf_eq A.1 S₀
        rw [A.2.1, hS₀, A.2.2.1, hR] at hgrass
        omega⟩
      simp [Nat.card_of_isEmpty]
    · have htop : S₀ ⊔ H = ⊤ := by
        have hlt : H < S₀ ⊔ H := lt_of_le_of_ne le_sup_right fun heq ↦ hS₀H (heq ▸ le_sup_left)
        have hdim_gt : 2 * n < Module.finrank F ↥(S₀ ⊔ H) :=
          hH ▸ _root_.Submodule.finrank_lt_finrank_of_lt hlt
        have hdim_le : Module.finrank F ↥(S₀ ⊔ H) ≤ 2 * n + 1 :=
          hV ▸ _root_.Submodule.finrank_le (S₀ ⊔ H)
        exact _root_.Submodule.eq_top_of_finrank_eq (by rw [hV]; omega)
      have hS₀H_dim : Module.finrank F ↥(S₀ ⊓ H) = n + 1 := by
        have hgrass := _root_.Submodule.finrank_sup_add_finrank_inf_eq S₀ H
        rw [htop, finrank_top, hV, hS₀, hH] at hgrass
        omega
      let S₀' : _root_.Submodule F H := (S₀ ⊓ H).comap H.subtype
      let R' : _root_.Submodule F H := R.comap H.subtype
      have hS₀'_dim : Module.finrank F S₀' = n + 1 :=
        (_root_.Submodule.comapSubtypeEquivOfLe (inf_le_right : S₀ ⊓ H ≤ H)).finrank_eq.trans
          hS₀H_dim
      have hR'_dim : Module.finrank F R' = 1 :=
        (_root_.Submodule.comapSubtypeEquivOfLe hRH).finrank_eq.trans hR
      have hRS₀' : R' ≤ S₀' := _root_.Submodule.comap_mono (le_inf hRS₀ hRH)
      have hcnt := _root_.Submodule.natCard_finrank_eq_add_and_inf_eq S₀' R' hRS₀' (n - 1)
      have hexp : n * (n - 1) = n ^ 2 - n := by
        have hn2 : n ≤ n ^ 2 := by nlinarith
        zify [hn, hn2]; ring
      rw [hH, hS₀'_dim, hR'_dim, show 2 * n - (n + 1) = n - 1 by omega,
        show n + 1 - 1 = n by omega, qBinom_self, one_mul, hexp] at hcnt
      have hinf_eq : ∀ A' : _root_.Submodule F H, A' ⊓ S₀' = R' → A'.map H.subtype ⊓ S₀ = R := by
        intro A' hA'
        ext x
        constructor
        · rintro ⟨⟨y, hyA', rfl⟩, hxS₀⟩
          have hy_inf : y ∈ A' ⊓ S₀' := ⟨hyA', hxS₀, y.2⟩
          rw [hA'] at hy_inf
          exact hy_inf
        · intro hxR
          refine ⟨⟨⟨x, hRH hxR⟩, ?_, rfl⟩, hRS₀ hxR⟩
          have hxR' : (⟨x, hRH hxR⟩ : H) ∈ R' := hxR
          rw [← hA'] at hxR'
          exact hxR'.1
      refine le_of_eq (Eq.trans (Nat.card_congr ?_) hcnt)
      exact
        { toFun := fun A ↦
            ⟨A.1.comap H.subtype,
              by rw [(_root_.Submodule.comapSubtypeEquivOfLe A.2.2.2).finrank_eq, A.2.1]; omega,
              by ext ⟨x, hxH⟩; simp [S₀', R', ← A.2.2.1]⟩
          invFun := fun A' ↦
            ⟨A'.1.map H.subtype,
              (_root_.Submodule.equivMapOfInjective H.subtype H.injective_subtype
                A'.1).symm.finrank_eq.trans (by rw [A'.2.1]; omega),
              hinf_eq A'.1 A'.2.2,
              _root_.Submodule.map_subtype_le H A'.1⟩
          left_inv := fun A ↦ Subtype.ext
            (_root_.Submodule.map_comap_eq_of_le (by simpa using A.2.2.2))
          right_inv := fun A' ↦ Subtype.ext
            (_root_.Submodule.comap_map_eq_of_injective H.injective_subtype A'.1) }
  · have hempty : IsEmpty {A : _root_.Submodule F V //
        Module.finrank F A = n ∧ A ⊓ S₀ = R ∧ A ≤ H} := ⟨fun A ↦
      hRH (A.2.2.1 ▸ inf_le_left.trans A.2.2.2)⟩
    simp [Nat.card_of_isEmpty]

/-- Point–line flag fiber bound in a hyperplane $H$: at most $q^{n^2 - n}$ flags
$(A, B) \in \mathrm{SubspaceFlag}\,F\,V\,n\,(n+1)$ satisfy $A \sqcap S_0 = R$,
$B \sqcap S_0 = M$, and $B \le H$. -/
theorem natCard_flag_inter_pointLine_hyperplane_le {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n : ℕ} (hn : 1 ≤ n)
    (hV : Module.finrank F V = 2 * n + 1) {S₀ H R M : _root_.Submodule F V}
    (hS₀ : Module.finrank F S₀ = n + 2) (hH : Module.finrank F H = 2 * n)
    (hR : Module.finrank F R = 1) (hM : Module.finrank F M = 2)
    (hRM : R ≤ M) (hMS₀ : M ≤ S₀) :
    Nat.card {f : _root_.Submodule.SubspaceFlag F V n (n + 1) //
        f.lower ⊓ S₀ = R ∧ f.upper ⊓ S₀ = M ∧ f.upper ≤ H} ≤
      Nat.card F ^ (n ^ 2 - n) := by
  have : Finite V := Module.finite_of_finite F
  have hlow := natCard_subspace_inter_point_le_hyperplane hn hV hS₀ hH hR (hRM.trans hMS₀)
  refine (Nat.card_le_card_of_injective
    (fun f ↦ ⟨f.1.lower, f.1.finrank_lower, f.2.1, f.1.lower_le_upper.trans f.2.2.2⟩) ?_).trans
    hlow
  intro f₁ f₂ h
  have hlow_eq : f₁.1.lower = f₂.1.lower := Subtype.mk.inj h
  have hup_eq : ∀ f : {f : _root_.Submodule.SubspaceFlag F V n (n + 1) //
      f.lower ⊓ S₀ = R ∧ f.upper ⊓ S₀ = M ∧ f.upper ≤ H}, f.1.lower ⊔ M = f.1.upper := by
    intro f
    have hle : f.1.lower ⊔ M ≤ f.1.upper :=
      sup_le f.1.lower_le_upper (f.2.2.1.symm.le.trans inf_le_left)
    have hAM_inf : f.1.lower ⊓ M = R :=
      le_antisymm ((inf_le_inf_left f.1.lower hMS₀).trans_eq f.2.1)
        (le_inf (f.2.1.symm.le.trans inf_le_left) hRM)
    have hgrass := _root_.Submodule.finrank_sup_add_finrank_inf_eq f.1.lower M
    rw [f.1.finrank_lower, hM, hAM_inf, hR] at hgrass
    exact _root_.Submodule.eq_of_le_of_finrank_eq hle (by rw [f.1.finrank_upper]; omega)
  exact Subtype.ext (_root_.Submodule.SubspaceFlag.ext hlow_eq
    (by rw [← hup_eq f₁, ← hup_eq f₂, hlow_eq]))

/-- Point–line flag fiber bound for an external line $L \not\le S_0$ meeting $M$ at $P \ne R$:
for $n \ge 3$ and $q \ge 1000$, at most $q^{n^2 - n}$ flags $(A, B)$ satisfy $A \sqcap S_0 = R$,
$B \sqcap S_0 = M$, and $L \le B$. -/
theorem natCard_flag_inter_pointLine_case4_out_le {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {n : ℕ} (hn : 3 ≤ n)
    (hq : 1000 ≤ Nat.card F) (hV : Module.finrank F V = 2 * n + 1)
    {S₀ P L R M : _root_.Submodule F V}
    (hS₀ : Module.finrank F S₀ = n + 2) (hP : Module.finrank F P = 1) (hPS₀ : P ≤ S₀)
    (hL : Module.finrank F L = 2) (hPL : P ≤ L) (hLS₀ : ¬ L ≤ S₀)
    (hR : Module.finrank F R = 1) (hM : Module.finrank F M = 2)
    (hRM : R ≤ M) (hMS₀ : M ≤ S₀) (hPM : P ≤ M) (hPR : P ≠ R) :
    Nat.card {f : _root_.Submodule.SubspaceFlag F V n (n + 1) //
        f.lower ⊓ S₀ = R ∧ f.upper ⊓ S₀ = M ∧ L ≤ f.upper} ≤
      Nat.card F ^ (n ^ 2 - n) := by
  have : Finite V := Module.finite_of_finite F
  have hLS₀_eq : L ⊓ S₀ = P := by
    have hlt : L ⊓ S₀ < L := lt_of_le_of_ne inf_le_left fun heq ↦ hLS₀ (heq ▸ inf_le_right)
    have hdim_lt : Module.finrank F ↥(L ⊓ S₀) < 2 :=
      hL ▸ _root_.Submodule.finrank_lt_finrank_of_lt hlt
    have hPle : P ≤ L ⊓ S₀ := le_inf hPL hPS₀
    have hdim_ge : 1 ≤ Module.finrank F ↥(L ⊓ S₀) := hP ▸ _root_.Submodule.finrank_mono hPle
    exact (_root_.Submodule.eq_of_le_of_finrank_eq hPle (by omega)).symm
  have hLM_eq : L ⊓ M = P :=
    le_antisymm ((inf_le_inf_left L hMS₀).trans_eq hLS₀_eq) (le_inf hPL hPM)
  have hLM_dim : Module.finrank F ↥(L ⊔ M) = 3 := by
    have hgrass := _root_.Submodule.finrank_sup_add_finrank_inf_eq L M
    rw [hL, hM, hLM_eq, hP] at hgrass
    omega
  let Uppers := {B : _root_.Submodule F V // L ⊔ M ≤ B ∧ B ≤ ⊤ ∧ Module.finrank F B = 3 + (n - 2)}
  have hUppers : Nat.card Uppers = qBinom (Nat.card F) (2 * n - 2) (n - 2) := by
    have hc := _root_.Submodule.natCard_le_and_le_and_finrank_eq (le_top : L ⊔ M ≤ ⊤) (n - 2)
    rw [finrank_top, hV, hLM_dim, show 2 * n + 1 - 3 = 2 * n - 2 by omega] at hc
    exact hc
  let toB : {f : _root_.Submodule.SubspaceFlag F V n (n + 1) //
      f.lower ⊓ S₀ = R ∧ f.upper ⊓ S₀ = M ∧ L ≤ f.upper} → Uppers :=
    fun f ↦ ⟨f.1.upper, sup_le f.2.2.2 (f.2.2.1.symm.le.trans inf_le_left), le_top,
      by rw [f.1.finrank_upper]; omega⟩
  cases nonempty_fintype Uppers
  have hsum : Nat.card {f : _root_.Submodule.SubspaceFlag F V n (n + 1) //
      f.lower ⊓ S₀ = R ∧ f.upper ⊓ S₀ = M ∧ L ≤ f.upper} ≤
      Nat.card Uppers * Nat.card F ^ (n - 1) := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv toB), Nat.card_sigma,
      Nat.card_eq_fintype_card (α := Uppers), ← Finset.card_univ, ← smul_eq_mul,
      ← Finset.sum_const]
    refine Finset.sum_le_sum fun B _ ↦ ?_
    have hfib_le : Nat.card {f : {f : _root_.Submodule.SubspaceFlag F V n (n + 1) //
        f.lower ⊓ S₀ = R ∧ f.upper ⊓ S₀ = M ∧ L ≤ f.upper} // toB f = B} ≤
        Nat.card {A : _root_.Submodule F V //
          R ≤ A ∧ A ≤ B.1 ∧ Module.finrank F A = n ∧ ¬ P ≤ A} := by
      refine Nat.card_le_card_of_injective
        (fun f ↦ ⟨f.1.1.lower, f.1.2.1.symm.le.trans inf_le_left,
          f.1.1.lower_le_upper.trans_eq (congrArg Subtype.val f.2), f.1.1.finrank_lower,
          fun hPf ↦ hPR (_root_.Submodule.eq_of_le_of_finrank_eq
            (f.1.2.1 ▸ le_inf hPf hPS₀) (hP.trans hR.symm))⟩)
        (fun a b h ↦ by
          have hlow : a.1.1.lower = b.1.1.lower := Subtype.mk.inj h
          have hup : a.1.1.upper = b.1.1.upper :=
            (congrArg Subtype.val a.2).trans (congrArg Subtype.val b.2).symm
          exact Subtype.ext (Subtype.ext (_root_.Submodule.SubspaceFlag.ext hlow hup)))
    have hB_dim : Module.finrank F B.1 = n + 1 := by rw [B.2.2.2]; omega
    have hRB : R ≤ B.1 := (hRM.trans le_sup_right).trans B.2.1
    have hPB : P ≤ B.1 := (hPM.trans le_sup_right).trans B.2.1
    have hcnt : Nat.card {A : _root_.Submodule F V //
        R ≤ A ∧ A ≤ B.1 ∧ Module.finrank F A = n ∧ ¬ P ≤ A} = Nat.card F ^ (n - 1) := by
      let AllAR := {A : _root_.Submodule F V // R ≤ A ∧ A ≤ B.1 ∧ Module.finrank F A = n}
      have htot : Nat.card AllAR = qBinom (Nat.card F) n (n - 1) := by
        have hc := _root_.Submodule.natCard_le_and_le_and_finrank_eq hRB (n - 1)
        rw [hB_dim, hR, show n + 1 - 1 = n by omega, show 1 + (n - 1) = n by omega] at hc
        exact hc
      have hnotPR : ¬ P ≤ R := fun hle ↦
        hPR (_root_.Submodule.eq_of_le_of_finrank_eq hle (hP.trans hR.symm))
      have hRP_dim : Module.finrank F ↥(R ⊔ P) = 2 := by
        rw [_root_.Submodule.finrank_sup_of_finrank_eq_one hP hnotPR, hR]
      have hP_cnt : Nat.card {A : AllAR // P ≤ A.1} = qBinom (Nat.card F) (n - 1) (n - 2) := by
        have hc := _root_.Submodule.natCard_le_and_le_and_finrank_eq (sup_le hRB hPB) (n - 2)
        rw [hB_dim, hRP_dim, show n + 1 - 2 = n - 1 by omega, show 2 + (n - 2) = n by omega] at hc
        rw [← hc]
        exact Nat.card_congr
          { toFun := fun A ↦ ⟨A.1.1, sup_le A.1.2.1 A.2, A.1.2.2.1, A.1.2.2.2⟩
            invFun := fun A ↦
              ⟨⟨A.1, le_sup_left.trans A.2.1, A.2.2.1, A.2.2.2⟩, le_sup_right.trans A.2.1⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      have hsplit := natCard_split_pred (fun A : AllAR ↦ P ≤ A.1)
      have hnot_eq : Nat.card {A : AllAR // ¬ P ≤ A.1} =
          Nat.card {A : _root_.Submodule F V //
            R ≤ A ∧ A ≤ B.1 ∧ Module.finrank F A = n ∧ ¬ P ≤ A} :=
        Nat.card_congr
          { toFun := fun A ↦ ⟨A.1.1, A.1.2.1, A.1.2.2.1, A.1.2.2.2, A.2⟩
            invFun := fun A ↦ ⟨⟨A.1, A.2.1, A.2.2.1, A.2.2.2.1⟩, A.2.2.2.2⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      have hs1 : qBinom (Nat.card F) n (n - 1) = qBinom (Nat.card F) n 1 := by
        simpa [show n - (n - 1) = 1 by omega] using
          (qBinom_symm (Nat.card F) (by omega : n - 1 ≤ n)).symm
      have hs2 : qBinom (Nat.card F) (n - 1) (n - 2) = qBinom (Nat.card F) (n - 1) 1 := by
        simpa [show n - 1 - (n - 2) = 1 by omega] using
          (qBinom_symm (Nat.card F) (by omega : n - 2 ≤ n - 1)).symm
      have hsub := qBinom_one_right_sub (Nat.card F) (n - 1)
      rw [show n - 1 + 1 = n by omega] at hsub
      rw [htot, hP_cnt, hnot_eq, hs1, hs2] at hsplit
      omega
    exact hfib_le.trans_eq hcnt
  rw [hUppers] at hsum
  have hr : ((qBinom (Nat.card F) (2 * n - 2) (n - 2) * Nat.card F ^ (n - 1) : ℕ) : ℝ) ≤
      ((Nat.card F ^ (n ^ 2 - n) : ℕ) : ℝ) := by
    have hqb := natCast_qBinom_le_qBinomConst_mul_pow
      (q := Nat.card F) (n := 2 * n - 2) (r := n - 2) (by omega) (by omega)
    have hq_real : (1000 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast hq
    have hq1 : (1 : ℝ) < (Nat.card F : ℝ) := by linarith
    have hq_div : (Nat.card F : ℝ) / ((Nat.card F : ℝ) - 1) ^ 2 ≤ 1 := by
      rw [div_le_one (by nlinarith)]
      nlinarith
    have hq_exp : qBinomConst (Nat.card F : ℝ) ≤ (Nat.card F : ℝ) := by
      calc qBinomConst (Nat.card F : ℝ)
          ≤ Real.exp ((Nat.card F : ℝ) / ((Nat.card F : ℝ) - 1) ^ 2) :=
            qBinomConst_le_exp hq1
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr hq_div
        _ ≤ (Nat.card F : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hexp1 : (n - 2) * (2 * n - 2 - (n - 2)) + (n - 1) = n ^ 2 - n - 1 := by
      have hn2 : n ≤ n ^ 2 := by nlinarith
      have hn3 : 1 ≤ n ^ 2 - n := by zify [hn2]; nlinarith
      zify [hn, show 1 ≤ n by omega, show 2 ≤ n by omega, show 2 ≤ 2 * n by omega,
        show n - 2 ≤ 2 * n - 2 by omega, hn2, hn3]
      ring
    have hexp2 : (n ^ 2 - n - 1) + 1 = n ^ 2 - n := by
      have hn2 : n ≤ n ^ 2 := by nlinarith
      have hn3 : 1 ≤ n ^ 2 - n := by zify [hn2]; nlinarith
      omega
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
    calc ((qBinom (Nat.card F) (2 * n - 2) (n - 2) : ℕ) : ℝ) * (Nat.card F : ℝ) ^ (n - 1)
        ≤ (qBinomConst (Nat.card F : ℝ) *
            (Nat.card F : ℝ) ^ ((n - 2) * (2 * n - 2 - (n - 2)))) *
            (Nat.card F : ℝ) ^ (n - 1) := by gcongr
      _ = qBinomConst (Nat.card F : ℝ) * (Nat.card F : ℝ) ^ (n ^ 2 - n - 1) := by
          rw [mul_assoc, ← pow_add, hexp1]
      _ ≤ (Nat.card F : ℝ) * (Nat.card F : ℝ) ^ (n ^ 2 - n - 1) := by gcongr
      _ = (Nat.card F : ℝ) ^ (n ^ 2 - n) := by rw [← pow_succ', hexp2]
  exact hsum.trans (Nat.cast_le.mp hr)


end PaperLib.ProjectiveFlag

end
