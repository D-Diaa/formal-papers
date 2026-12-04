/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Projectivization.FlagKneserChromatic

import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds

/-!
# Point-Avoiding Subspaces, Line-Collapse Double Counting, and Dense Ambient Stability

Over a finite division ring $F$ of cardinality $q = \mathrm{Nat.card}\,F$ and a finite-dimensional
left $F$-vector space $V$, this module establishes avoidance, line-collapse, and subspace
concentration estimates for projective point families $S$ and their avoiding $k$-subspaces (with
$m = \dim_F V - k + 1$), together with subspace and $(n, n + 1)$-flag bounds relative to a dense
ambient $(n + 2)$-subspace in a $(2n + 1)$-dimensional space:

1. **Point–line double counting and quotient point-avoidance bounds**:
   - Exact point–subspace incidence double counting (`sum_natCard_avoiding_point_eq`).
   - Quotient-induced Bose–Burton lower bound through an outside point
     (`natCard_avoiding_point_ge_of_quot`).
   - Projective line-collapse double-counting identities (`sum_line_pair_eq`,
     `natCard_image_mkQ_add_sum_line_eq`, `sum_line_collapse_eq`).
2. **Dense ambient $m$-subspace stability**:
   - Upper bound on the weighted line-defect sum (`sum_line_defect_mul_pow_le`,
     `sum_line_defect_le_of_natCard_avoiding_le`).
   - Existence of an $m$-dimensional subspace capturing at least an $a / b$ fraction of its points
     in $S$ for large $q$ (`ambient_subspace_dense_points`,
     `exists_ambient_subspace_dense_points`).
3. **Avoiding-subspace and flag lower bounds relative to a dense ambient subspace**:
   - Exact avoiding-subspace counts (`natCard_avoiding_subspace_inter_eq_point`,
     `natCard_avoiding_subspace_inter_point_and_mem`).
   - Avoiding-subspace and flag lower bounds (`natCard_avoiding_points_ge_of_dense_ambient`,
     `natCard_flag_inter_subspace_line_eq`, `natCard_flag_inter_subspace_line_ge`).

## Main definitions

No new public structures or types are introduced; all results use `Submodule F V`,
`Submodule.SubspaceFlag F V`, and `qBinom`.

## Main results

- `PaperLib.ProjectiveFlag.sum_natCard_avoiding_point_eq`
- `PaperLib.ProjectiveFlag.natCard_avoiding_point_ge_of_quot`
- `PaperLib.ProjectiveFlag.sum_line_pair_eq`
- `PaperLib.ProjectiveFlag.natCard_image_mkQ_add_sum_line_eq`
- `PaperLib.ProjectiveFlag.sum_line_collapse_eq`
- `PaperLib.ProjectiveFlag.sum_line_defect_mul_pow_le`
- `PaperLib.ProjectiveFlag.sum_line_defect_le_of_natCard_avoiding_le`
- `PaperLib.ProjectiveFlag.ambient_subspace_dense_points`
- `PaperLib.ProjectiveFlag.exists_ambient_subspace_dense_points`
- `PaperLib.ProjectiveFlag.natCard_avoiding_subspace_inter_eq_point`
- `PaperLib.ProjectiveFlag.natCard_avoiding_subspace_inter_point_and_mem`
- `PaperLib.ProjectiveFlag.natCard_avoiding_points_ge_of_dense_ambient`
- `PaperLib.ProjectiveFlag.natCard_flag_inter_subspace_line_eq`
- `PaperLib.ProjectiveFlag.natCard_flag_inter_subspace_line_ge`

## References

- R. C. Bose and R. C. Burton, *A characterization of flat spaces in a finite geometry and the
  uniqueness of the Hamming and the MacDonald codes*, J. Combinatorial Theory **1** (1966), 96–104.
- A. Beutelspacher, *Blocking sets and partial spreads in finite projective spaces*, Geom. Dedicata
  **9** (1980), 425–449.
- K. Metsch, *On blocking sets in projective spaces*, Geom. Dedicata **76** (1999), 331–342.
- K. Metsch and D. Werner, *Maximal cocliques in the Kneser graph on plane-solid flags in PG(6,q)*,
  Innov. Incidence Geom. **18** (2020), 39–55, doi:10.2140/iig.2020.18.39.
- J. D'haeseleer, K. Metsch, and D. Werner, *On the chromatic number of two generalized Kneser
  graphs*, European J. Combin. **101** (2022), 103474, doi:10.1016/j.ejc.2021.103474.
- J. D'haeseleer, K. Metsch, and D. Werner, *On the chromatic number of some generalized Kneser
  graphs*, J. Combin. Des. **31** (2023), doi:10.1002/jcd.21875.
-/

public section

namespace PaperLib.ProjectiveFlag

section Helpers

private lemma finsum_natCard_comm {α β : Type*} [Finite α] [Finite β] (r : α → β → Prop) :
    (∑ᶠ a : α, Nat.card {b : β // r a b}) = ∑ᶠ b : β, Nat.card {a : α // r a b} := by
  cases nonempty_fintype α
  cases nonempty_fintype β
  classical
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  have h1 : ∀ a : α, Nat.card {b : β // r a b} = ∑ b : β, if r a b then 1 else 0 := fun a ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  have h2 : ∀ b : β, Nat.card {a : α // r a b} = ∑ a : α, if r a b then 1 else 0 := fun b ↦ by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp_rw [h1, h2]
  exact Finset.sum_comm

private lemma natCard_pair_ne (α : Type*) [Finite α] :
    Nat.card {p : α × α // p.1 ≠ p.2} = Nat.card α * (Nat.card α - 1) := by
  cases nonempty_fintype α
  classical
  have hc : Nat.card {p : α × α // p.1 ≠ p.2} = (Finset.univ (α := α)).offDiag.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1; ext p; simp [Finset.mem_offDiag]
  rw [hc, Finset.offDiag_card, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.mul_sub_one]

private lemma natCard_split {α : Type*} [Finite α] (p : α → Prop) :
    Nat.card {x : α // p x} + Nat.card {x : α // ¬ p x} = Nat.card α := by
  classical
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl p)

private lemma natCard_ne_add_one {α : Type*} [Finite α] (x₀ : α) :
    Nat.card {x : α // x ≠ x₀} + 1 = Nat.card α := by
  have h := natCard_split (fun x : α ↦ x = x₀)
  change Nat.card {x : α // x = x₀} + Nat.card {x : α // x ≠ x₀} = Nat.card α at h
  have : Unique {x : α // x = x₀} := ⟨⟨x₀, rfl⟩, fun ⟨_, heq⟩ ↦ Subtype.ext heq⟩
  rw [Nat.card_unique] at h
  omega

private lemma natCard_subtype_subtype {α : Type*} (p q : α → Prop) :
    Nat.card {x : {x : α // p x} // q x.1} = Nat.card {x : α // p x ∧ q x} :=
  Nat.card_congr
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma natCard_subset_subspace_le {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {U : Submodule F V} {d : ℕ}
    (hU : Module.finrank F U = d) (S : Set (Submodule F V))
    (hS : ∀ P ∈ S, Module.finrank F P = 1) :
    Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ U} ≤ qBinom (Nat.card F) d 1 := by
  have : Finite V := Module.finite_of_finite F
  let PtsU := {P : Submodule F V // P ≤ U ∧ Module.finrank F P = 1}
  rw [← hU, ← Submodule.natCard_le_and_finrank_eq U 1]
  exact Nat.card_le_card_of_injective (fun P ↦ (⟨P.1, P.2.2, hS P.1 P.2.1⟩ : PtsU))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun x : PtsU ↦ x.1) h))

private lemma map_mkQ_sup_self {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (Q P : Submodule R M) : (Q ⊔ P).map Q.mkQ = P.map Q.mkQ := by
  refine le_antisymm ?_ (Submodule.map_mono le_sup_right)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨u, huQ, w, hwP, rfl⟩ := Submodule.mem_sup.mp hx
  have hu0 : Q.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero Q).mpr huQ
  rw [map_add, hu0, zero_add]
  exact Submodule.mem_map_of_mem hwP

private lemma finrank_sup_eq_two {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {P₁ P₂ : Submodule F V}
    (hP₁ : Module.finrank F P₁ = 1) (hP₂ : Module.finrank F P₂ = 1) (hne : P₁ ≠ P₂) :
    Module.finrank F ↥(P₁ ⊔ P₂) = 2 := by
  have hnot : ¬ P₂ ≤ P₁ :=
    fun hle ↦ hne (Submodule.eq_of_le_of_finrank_eq hle (hP₂.trans hP₁.symm)).symm
  rw [Submodule.finrank_sup_of_finrank_eq_one hP₂ hnot, hP₁]

private lemma finrank_map_mkQ_eq_one_of_ne {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {Q P : Submodule F V}
    (hQ : Module.finrank F Q = 1) (hP : Module.finrank F P = 1) (hQP : P ≠ Q) :
    Module.finrank F ↥(P.map Q.mkQ) = 1 := by
  rw [← map_mkQ_sup_self Q P, Submodule.finrank_map_mkQ_eq le_sup_left,
    finrank_sup_eq_two hQ hP hQP.symm, hQ]

private lemma finrank_comap_mkQ_eq {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {Q : Submodule F V} (hQ : Module.finrank F Q = 1)
    (W : Submodule F (V ⧸ Q)) :
    Module.finrank F ↥(W.comap Q.mkQ) = Module.finrank F W + 1 := by
  have h1 := Submodule.finrank_map_mkQ_eq (Submodule.le_comap_mkQ Q W)
  rw [Submodule.map_comap_eq_self ((Submodule.range_mkQ Q).symm ▸ le_top), hQ] at h1
  have h2 := Submodule.finrank_mono (Submodule.le_comap_mkQ Q W)
  omega

private lemma eq_sup_of_finrank_two {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {P₁ P₂ M : Submodule F V} (hP₁ : Module.finrank F P₁ = 1)
    (hP₂ : Module.finrank F P₂ = 1) (hne : P₁ ≠ P₂) (hM : Module.finrank F M = 2)
    (h₁ : P₁ ≤ M) (h₂ : P₂ ≤ M) : P₁ ⊔ P₂ = M :=
  Submodule.eq_of_le_of_finrank_eq (sup_le h₁ h₂) ((finrank_sup_eq_two hP₁ hP₂ hne).trans hM.symm)

private lemma sup_inf_eq_of_finrank_one {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {Q R L : Submodule F V} (hQ : Module.finrank F Q = 1) (hQL : ¬ Q ≤ L)
    (hRL : R ≤ L) : (R ⊔ Q) ⊓ L = R := by
  refine le_antisymm (fun x ⟨hxRQ, hxL⟩ ↦ ?_) (le_inf le_sup_left hRL)
  obtain ⟨r, hr, q, hq, rfl⟩ := Submodule.mem_sup.mp hxRQ
  have hqL : q ∈ L := by simpa using L.sub_mem hxL (hRL hr)
  have hq0 : q = 0 := (Submodule.disjoint_of_finrank_eq_one_of_not_le hQ hQL).le_bot ⟨hqL, hq⟩
  simpa [hq0] using hr

private lemma inf_sup_eq_sup_iff_of_finrank_one {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] {P R A S₀ : Submodule F V} (hP : Module.finrank F P = 1) (hPS₀ : ¬ P ≤ S₀)
    (hPA : P ≤ A) (hRS₀ : R ≤ S₀) :
    A ⊓ (S₀ ⊔ P) = R ⊔ P ↔ A ⊓ S₀ = R := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 : (A ⊓ (S₀ ⊔ P)) ⊓ S₀ = A ⊓ S₀ := by
      rw [inf_assoc]
      exact congrArg (A ⊓ ·) (inf_eq_right.mpr le_sup_left)
    rw [← h1, h]
    exact sup_inf_eq_of_finrank_one hP hPS₀ hRS₀
  · refine le_antisymm ?_ (le_inf (sup_le (h ▸ inf_le_left) hPA)
      (sup_le (hRS₀.trans le_sup_left) le_sup_right))
    intro x ⟨hxA, hxSP⟩
    obtain ⟨s, hsS₀, p, hpP, rfl⟩ := Submodule.mem_sup.mp hxSP
    have hsA : s ∈ A := by simpa using A.sub_mem hxA (hPA hpP)
    exact Submodule.add_mem_sup (h ▸ ⟨hsA, hsS₀⟩) hpP

private lemma finrank_sup_eq_of_inf_eq {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] {A M : Submodule F V} {n : ℕ}
    (hA : Module.finrank F A = n) (hM : Module.finrank F M = 2)
    (hAM : Module.finrank F ↥(A ⊓ M) = 1) : Module.finrank F ↥(A ⊔ M) = n + 1 := by
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq A M
  rw [hA, hM, hAM] at hgrass
  omega

end Helpers

/-! ### 1. Point–Line Double Counting for Point-Avoiding Families -/

section PointLineDoubleCounting

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Double counting incidences $(Q, A)$ between points $Q \notin S$ and $n$-dimensional
$S$-avoiding subspaces $A \le V$. -/
theorem sum_natCard_avoiding_point_eq (n : ℕ) (S : Set (Submodule F V)) :
    (∑ᶠ Q : {Q : Submodule F V // Module.finrank F Q = 1 ∧ Q ∉ S},
      Nat.card {A : Submodule F V //
        (Module.finrank F A = n ∧ ∀ P ∈ S, ¬ P ≤ A) ∧ Q.1 ≤ A}) =
      qBinom (Nat.card F) n 1 *
        Nat.card {A : Submodule F V // Module.finrank F A = n ∧ ∀ P ∈ S, ¬ P ≤ A} := by
  have : Finite V := Module.finite_of_finite F
  let PtsOut := {Q : Submodule F V // Module.finrank F Q = 1 ∧ Q ∉ S}
  let Good := {A : Submodule F V // Module.finrank F A = n ∧ ∀ P ∈ S, ¬ P ≤ A}
  have hcomm := finsum_natCard_comm (fun (Q : PtsOut) (A : Good) ↦ Q.1 ≤ A.1)
  have hfibQ : ∀ Q : PtsOut, Nat.card {A : Good // Q.1 ≤ A.1} =
      Nat.card {A : Submodule F V // (Module.finrank F A = n ∧ ∀ P ∈ S, ¬ P ≤ A) ∧ Q.1 ≤ A} :=
    fun Q ↦ natCard_subtype_subtype _ (fun A ↦ Q.1 ≤ A)
  have hfibA : ∀ A : Good, Nat.card {Q : PtsOut // Q.1 ≤ A.1} = qBinom (Nat.card F) n 1 := by
    intro A
    have hc := Submodule.natCard_le_and_finrank_eq A.1 1
    rw [A.2.1] at hc
    rw [← hc]
    exact Nat.card_congr
      { toFun := fun ⟨Q, hQA⟩ ↦ ⟨Q.1, hQA, Q.2.1⟩
        invFun := fun ⟨Q, hQA, hQ1⟩ ↦ ⟨⟨Q, hQ1, fun hQP ↦ A.2.2 Q hQP hQA⟩, hQA⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  simp_rw [← hfibQ]
  rw [hcomm]
  simp_rw [hfibA]
  cases nonempty_fintype Good
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    smul_eq_mul, mul_comm]

/-- Quotient-induced Bose–Burton lower bound on $k$-dimensional $S$-avoiding subspaces containing
an outside point $Q \notin S$ in a finite-dimensional space $V$, with $m = \dim_F V - k + 1$. -/
theorem natCard_avoiding_point_ge_of_quot {k : ℕ} (hk : 2 ≤ k)
    (hkV : k ≤ Module.finrank F V) {S : Set (Submodule F V)}
    (hS : ∀ P ∈ S, Module.finrank F P = 1) {Q : Submodule F V}
    (hQ : Module.finrank F Q = 1) (hQS : Q ∉ S)
    (hcard : Nat.card ((fun P : Submodule F V ↦ P.map Q.mkQ) '' S) <
      qBinom (Nat.card F) (Module.finrank F V - k + 1) 1) :
    (qBinom (Nat.card F) (Module.finrank F V - k + 1) 1 -
        Nat.card ((fun P : Submodule F V ↦ P.map Q.mkQ) '' S)) *
      (Nat.card F) ^ ((Module.finrank F V - k + 1) * (k - 2)) ≤
      (Nat.card F + 1) ^ (k - 2) *
        Nat.card {A : Submodule F V //
          (Module.finrank F A = k ∧ ∀ P ∈ S, ¬ P ≤ A) ∧ Q ≤ A} := by
  let SQ : Set (Submodule F (V ⧸ Q)) := (fun P : Submodule F V ↦ P.map Q.mkQ) '' S
  have hdimQ : Module.finrank F (V ⧸ Q) = Module.finrank F V - 1 :=
    Submodule.finrank_quot_eq_of_finrank_one hQ
  have hmQ : Module.finrank F (V ⧸ Q) - (k - 1) + 1 = Module.finrank F V - k + 1 := by
    rw [hdimQ]; omega
  have hSQ_dim : ∀ P' ∈ SQ, Module.finrank F P' = 1 := by
    rintro _ ⟨P, hP, rfl⟩
    exact finrank_map_mkQ_eq_one_of_ne hQ (hS P hP) (fun heq ↦ hQS (heq ▸ hP))
  have hbound := Submodule.pow_add_one_mul_natCard_disjoint_ge (V := V ⧸ Q) (k := k - 1)
    (S := SQ) (by omega) (by rw [hdimQ]; omega) hSQ_dim (by rw [hmQ]; exact hcard)
  have hcongr :
      Nat.card {W : Submodule F (V ⧸ Q) // Module.finrank F W = k - 1 ∧ ∀ P' ∈ SQ, ¬ P' ≤ W} =
        Nat.card {A : Submodule F V //
          (Module.finrank F A = k ∧ ∀ P ∈ S, ¬ P ≤ A) ∧ Q ≤ A} :=
    Nat.card_congr
      { toFun := fun W ↦
          ⟨W.1.comap Q.mkQ,
            ⟨by have := finrank_comap_mkQ_eq hQ W.1; rw [W.2.1] at this; omega,
             fun P hP hle ↦ W.2.2 (P.map Q.mkQ) ⟨P, hP,
               rfl⟩ (Submodule.map_le_iff_le_comap.mpr hle)⟩,
            Submodule.le_comap_mkQ Q W.1⟩
        invFun := fun A ↦
          ⟨A.1.map Q.mkQ,
            by rw [Submodule.finrank_map_mkQ_eq A.2.2, A.2.1.1, hQ],
            by rintro _ ⟨P, hP, rfl⟩ hle
               rw [Submodule.map_le_iff_le_comap, Submodule.comap_map_mkQ,
                 sup_eq_right.mpr A.2.2] at hle
               exact A.2.1.2 P hP hle⟩
        left_inv := fun W ↦ Subtype.ext <|
          Submodule.map_comap_eq_self ((Submodule.range_mkQ Q).symm ▸ le_top)
        right_inv := fun A ↦ Subtype.ext <| by
          simpa [Submodule.comap_map_mkQ Q] using sup_eq_right.mpr A.2.2 }
  rw [hmQ, (by omega : k - 1 - 1 = k - 2), hcongr] at hbound
  exact hbound

/-- Double counting ordered pairs of distinct points in $S$ by the unique projective line they
span. -/
theorem sum_line_pair_eq (S : Set (Submodule F V))
    (hS : ∀ P ∈ S, Module.finrank F P = 1) :
    (∑ᶠ M : {M : Submodule F V // Module.finrank F M = 2},
      Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ M.1} *
        (Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ M.1} - 1)) =
      Nat.card S * (Nat.card S - 1) := by
  have : Finite V := Module.finite_of_finite F
  let Pairs := {p : Submodule F V × Submodule F V // p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2}
  let Lines := {M : Submodule F V // Module.finrank F M = 2}
  let spanLine : Pairs → Lines := fun p ↦
    ⟨p.1.1 ⊔ p.1.2, finrank_sup_eq_two (hS p.1.1 p.2.1) (hS p.1.2 p.2.2.1) p.2.2.2⟩
  have hPairs_eq : Nat.card Pairs = Nat.card S * (Nat.card S - 1) := by
    rw [← natCard_pair_ne S]
    exact Nat.card_congr
      { toFun := fun p ↦ ⟨(⟨p.1.1, p.2.1⟩, ⟨p.1.2, p.2.2.1⟩),
          fun h ↦ p.2.2.2 (congrArg (fun x : S ↦ x.1) h)⟩
        invFun := fun p ↦ ⟨(p.1.1.1, p.1.2.1), p.1.1.2, p.1.2.2, fun h ↦ p.2 (Subtype.ext h)⟩
        left_inv := fun ⟨(_, _), _, _, _⟩ ↦ rfl
        right_inv := fun ⟨(⟨_, _⟩, ⟨_, _⟩), _⟩ ↦ rfl }
  cases nonempty_fintype Lines
  rw [← hPairs_eq, ← Nat.card_congr (Equiv.sigmaFiberEquiv spanLine), Nat.card_sigma,
    finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  let SM := {P : Submodule F V // P ∈ S ∧ P ≤ M.1}
  rw [← natCard_pair_ne SM]
  exact Nat.card_congr
    { toFun := fun p ↦
        have hne' : p.1.1.1 ≠ p.1.2.1 := fun h ↦ p.2 (Subtype.ext h)
        have hsup := eq_sup_of_finrank_two (hS p.1.1.1 p.1.1.2.1) (hS p.1.2.1 p.1.2.2.1)
          hne' M.2 p.1.1.2.2 p.1.2.2.2
        ⟨⟨(p.1.1.1, p.1.2.1), p.1.1.2.1, p.1.2.2.1, hne'⟩, Subtype.ext hsup⟩
      invFun := fun p ↦
        have hMval : p.1.1.1 ⊔ p.1.1.2 = M.1 := congr_arg Subtype.val p.2
        ⟨(⟨p.1.1.1, p.1.2.1, hMval ▸ le_sup_left⟩, ⟨p.1.1.2, p.1.2.2.1, hMval ▸ le_sup_right⟩),
          fun h ↦ p.1.2.2.2 (congr_arg (fun x : SM ↦ x.1) h)⟩
      left_inv := fun ⟨(⟨_, _, _⟩, ⟨_, _, _⟩), _⟩ ↦ rfl
      right_inv := fun ⟨⟨(_, _), _, _, _⟩, _⟩ ↦ rfl }

/-- For an outside point $Q \notin S$, partitioning $S$ along the projective lines through $Q$
relates the size of the collapsed image $S_Q$ in $V / Q$ to the excess counts $r(M) - 1$ over
lines $M \ni Q$. -/
theorem natCard_image_mkQ_add_sum_line_eq (S : Set (Submodule F V))
    (hS : ∀ P ∈ S, Module.finrank F P = 1) {Q : Submodule F V}
    (hQ : Module.finrank F Q = 1) (hQS : Q ∉ S) :
    Nat.card ((fun P : Submodule F V ↦ P.map Q.mkQ) '' S) +
      (∑ᶠ M : {M : Submodule F V // Module.finrank F M = 2 ∧ Q ≤ M ∧ ∃ P ∈ S, P ≤ M},
        (Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ M.1} - 1)) =
      Nat.card S := by
  have : Finite V := Module.finite_of_finite F
  let LinesQS := {M : Submodule F V // Module.finrank F M = 2 ∧ Q ≤ M ∧ ∃ P ∈ S, P ≤ M}
  let joinQ : S → LinesQS := fun P ↦
    ⟨Q ⊔ P.1, finrank_sup_eq_two hQ (hS P.1 P.2) (fun h ↦ hQS (h ▸ P.2)), le_sup_left,
      P.1, P.2, le_sup_right⟩
  cases nonempty_fintype LinesQS
  have hS_eq : Nat.card S = ∑ M : LinesQS, Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ M.1} := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv joinQ), Nat.card_sigma]
    refine Finset.sum_congr rfl fun M _ ↦ Nat.card_congr
      { toFun := fun ⟨P, hPM⟩ ↦ ⟨P.1, P.2, (congr_arg Subtype.val hPM) ▸ le_sup_right⟩
        invFun := fun ⟨P, hPS, hPM⟩ ↦
          ⟨⟨P, hPS⟩, Subtype.ext (eq_sup_of_finrank_two hQ (hS P hPS)
            (fun h ↦ hQS (h.symm ▸ hPS)) M.2.1 M.2.2.1 hPM)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have himg_eq : Nat.card ((fun P : Submodule F V ↦ P.map Q.mkQ) '' S) = Nat.card LinesQS :=
    Nat.card_congr
      { toFun := fun ⟨W, hW⟩ ↦
          ⟨W.comap Q.mkQ,
            by rcases hW with ⟨P, hPS, rfl⟩
               rw [Submodule.comap_map_mkQ Q]; exact (joinQ ⟨P, hPS⟩).2.1,
            Submodule.le_comap_mkQ Q W,
            by rcases hW with ⟨P, hPS, rfl⟩
               exact ⟨P, hPS, (Submodule.comap_map_mkQ Q P).symm ▸ le_sup_right⟩⟩
        invFun := fun M ↦
          ⟨M.1.map Q.mkQ,
            by rcases M.2.2.2 with ⟨P, hPS, hPM⟩
               refine ⟨P, hPS, ?_⟩
               rw [← eq_sup_of_finrank_two hQ (hS P hPS) (fun h ↦ hQS (h.symm ▸ hPS))
                 M.2.1 M.2.2.1 hPM, map_mkQ_sup_self]⟩
        left_inv := fun ⟨W, _⟩ ↦ Subtype.ext <|
          Submodule.map_comap_eq_self ((Submodule.range_mkQ Q).symm ▸ le_top)
        right_inv := fun M ↦ Subtype.ext <| by
          simpa [Submodule.comap_map_mkQ Q] using sup_eq_right.mpr M.2.2.1 }
  have h1 : Nat.card LinesQS = ∑ _M : LinesQS, 1 := by simp [Nat.card_eq_fintype_card]
  rw [himg_eq, h1, hS_eq, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rcases M.2.2.2 with ⟨P, hPS, hPM⟩
  have : Nonempty {P : Submodule F V // P ∈ S ∧ P ≤ M.1} := ⟨⟨P, hPS, hPM⟩⟩
  have hpos : 0 < Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ M.1} := Nat.card_pos
  omega

/-- Summing the line-collapse deficits $|S| - |S_Q|$ over all outside points $Q \notin S$ equals
the weighted line-defect sum $\sum_{M : r(M) \ge 1} (q + 1 - r(M))(r(M) - 1)$. -/
theorem sum_line_collapse_eq (S : Set (Submodule F V))
    (hS : ∀ P ∈ S, Module.finrank F P = 1) :
    (∑ᶠ Q : {Q : Submodule F V // Module.finrank F Q = 1 ∧ Q ∉ S},
      (Nat.card S - Nat.card ((fun P : Submodule F V ↦ P.map Q.1.mkQ) '' S))) =
      ∑ᶠ M : {M : Submodule F V // Module.finrank F M = 2 ∧ ∃ P ∈ S, P ≤ M},
        (Nat.card F + 1 - Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ M.1}) *
          (Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ M.1} - 1) := by
  have : Finite V := Module.finite_of_finite F
  let PtsOut := {Q : Submodule F V // Module.finrank F Q = 1 ∧ Q ∉ S}
  let Lines := {M : Submodule F V // Module.finrank F M = 2 ∧ ∃ P ∈ S, P ≤ M}
  cases nonempty_fintype PtsOut
  cases nonempty_fintype Lines
  classical
  have hQ_eq : ∀ Q : PtsOut,
      Nat.card S - Nat.card ((fun P : Submodule F V ↦ P.map Q.1.mkQ) '' S) =
        ∑ M : Lines, if Q.1 ≤ M.1 then
          Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ M.1} - 1 else 0 := by
    intro Q
    have hadd := natCard_image_mkQ_add_sum_line_eq S hS Q.2.1 Q.2.2
    let LinesQ := {M : Submodule F V // Module.finrank F M = 2 ∧ Q.1 ≤ M ∧ ∃ P ∈ S, P ≤ M}
    cases nonempty_fintype LinesQ
    have hsplit : (∑ᶠ M : LinesQ, (Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ M.1} - 1)) =
        ∑ M : Lines, if Q.1 ≤ M.1 then
          Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ M.1} - 1 else 0 := by
      rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter (p := fun M : Lines ↦ Q.1 ≤ M.1)]
      refine Finset.sum_bij (fun M _ ↦ (⟨M.1, M.2.1, M.2.2.2⟩ : Lines))
        (fun M _ ↦ by simp [M.2.2.1])
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : Lines ↦ x.1) h))
        (fun M hM ↦ ⟨⟨M.1, M.2.1, (Finset.mem_filter.mp hM).2, M.2.2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsplit] at hadd
    omega
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp_rw [hQ_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  let PtsM := {P : Submodule F V // P ≤ M.1 ∧ Module.finrank F P = 1}
  have hPtsM : Nat.card PtsM = Nat.card F + 1 := by
    rw [Submodule.natCard_le_and_finrank_eq M.1 1, M.2.1, qBinom_two_one]
  have hsum := natCard_split (fun P : PtsM ↦ P.1 ∈ S)
  have hin : Nat.card {P : PtsM // P.1 ∈ S} = Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ M.1} :=
    (natCard_subtype_subtype (fun P ↦ P ≤ M.1 ∧ Module.finrank F P = 1) (· ∈ S)).trans <|
      Nat.card_congr
        { toFun := fun P ↦ ⟨P.1, P.2.2, P.2.1.1⟩
          invFun := fun P ↦ ⟨P.1, ⟨P.2.2, hS P.1 P.2.1⟩, P.2.1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
  have hout : Nat.card {P : PtsM // P.1 ∉ S} =
      (Finset.univ.filter (fun Q : PtsOut ↦ Q.1 ≤ M.1)).card := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun P ↦ ⟨⟨P.1.1, P.1.2.2, P.2⟩, P.1.2.1⟩
        invFun := fun Q ↦ ⟨⟨Q.1.1, Q.2, Q.1.2.1⟩, Q.1.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hin, hout, hPtsM] at hsum
  exact Nat.eq_sub_of_add_eq' hsum

end PointLineDoubleCounting

/-! ### 2. Subspace Concentration for Dense Near-Blocking Sets -/

section DenseNearBlockingConcentration

private lemma add_one_pow_le_four_thirds {k q : ℕ} (hkq : 4 * k ≤ q) :
    3 * (q + 1) ^ k ≤ 4 * q ^ k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · have hq4 : 4 ≤ q := by omega
    have hq1pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hdiv_le : (1 : ℝ) / ((q : ℝ) + 1) ≤ 1 := by rw [div_le_one hq1pos]; linarith
    have hx_ge : (-2 : ℝ) ≤ -((1 : ℝ) / ((q : ℝ) + 1)) := by linarith
    have hbern := one_add_mul_le_pow hx_ge k
    have hfrac : (3 : ℝ) / 4 ≤ 1 + (k : ℝ) * -((1 : ℝ) / ((q : ℝ) + 1)) := by
      have h4k : (4 : ℝ) * k ≤ q := by exact_mod_cast hkq
      have hle : (k : ℝ) / ((q : ℝ) + 1) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ hq1pos (by norm_num)]; linarith
      have hneg : (k : ℝ) * -((1 : ℝ) / ((q : ℝ) + 1)) = -((k : ℝ) / ((q : ℝ) + 1)) := by ring
      linarith
    have h1 : (1 : ℝ) + -((1 : ℝ) / ((q : ℝ) + 1)) = (q : ℝ) / ((q : ℝ) + 1) := by
      field_simp [hq1pos.ne']; ring
    have hpow : (3 : ℝ) / 4 ≤ ((q : ℝ) / ((q : ℝ) + 1)) ^ k := h1 ▸ hfrac.trans hbern
    rw [div_pow, le_div_iff₀ (pow_pos hq1pos k)] at hpow
    exact_mod_cast (by linarith : (3 : ℝ) * ((q : ℝ) + 1) ^ k ≤ 4 * (q : ℝ) ^ k)

private lemma eleven_mul_qBinom_le_twelve_mul_pow {q n : ℕ} (hn : 1 ≤ n) (hq : 12 ≤ q) :
    11 * qBinom q n 1 ≤ 12 * q ^ (n - 1) := by
  have htel := qBinom_one_right_mul_sub_one q n
  have hpow : 12 * q ^ (n - 1) ≤ q ^ n := by
    conv_rhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
    exact Nat.mul_le_mul_right _ hq
  have hmul : 11 * qBinom q n 1 * (q - 1) ≤ 12 * q ^ (n - 1) * (q - 1) := by
    calc 11 * qBinom q n 1 * (q - 1) = 11 * (qBinom q n 1 * (q - 1)) := by ring
      _ = 11 * (q ^ n - 1) := by rw [htel]
      _ ≤ 11 * q ^ n := Nat.mul_le_mul_left 11 (Nat.sub_le _ _)
      _ ≤ 12 * q ^ n - 12 * q ^ (n - 1) := by omega
      _ = 12 * q ^ (n - 1) * (q - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, mul_assoc 12 (q ^ (n - 1)) q, ← pow_succ,
          show n - 1 + 1 = n by omega]
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

private lemma qBinom_one_right_le_two_mul_pow {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    qBinom q k 1 ≤ 2 * q ^ (k - 1) := by
  have hpow : q ^ k ≤ 2 * (q - 1) * q ^ (k - 1) := by
    conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
    exact Nat.mul_le_mul_right _ (by omega)
  have hmul : qBinom q k 1 * (q - 1) ≤ 2 * q ^ (k - 1) * (q - 1) := by
    calc qBinom q k 1 * (q - 1) = q ^ k - 1 := qBinom_one_right_mul_sub_one q k
      _ ≤ q ^ k := Nat.sub_le _ _
      _ ≤ 2 * (q - 1) * q ^ (k - 1) := hpow
      _ = 2 * q ^ (k - 1) * (q - 1) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (by omega)

private lemma qBinom_one_right_mono {q a b : ℕ} (hab : a ≤ b) :
    qBinom q a 1 ≤ qBinom q b 1 := by
  rw [qBinom_one_right, qBinom_one_right]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

section DefectBounds

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Fraction-free upper bound on the weighted line-defect sum in terms of avoiding $k$-subspaces
via quotient Bose–Burton bounds and line-collapse double counting, with $m = \dim_F V - k + 1$. -/
theorem sum_line_defect_mul_pow_le {k : ℕ} (hk : 2 ≤ k) (hkV : k ≤ Module.finrank F V)
    (S : Set (Submodule F V)) (hS : ∀ P ∈ S, Module.finrank F P = 1)
    (hS_lt : Nat.card S < qBinom (Nat.card F) (Module.finrank F V - k + 1) 1) :
    (∑ᶠ M : {M : Submodule F V // Module.finrank F M = 2 ∧ ∃ P ∈ S, P ≤ M},
        (Nat.card F + 1 - Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ M.1}) *
          (Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ M.1} - 1)) *
      (Nat.card F) ^ ((Module.finrank F V - k + 1) * (k - 2)) ≤
      (Nat.card F + 1) ^ (k - 2) *
        (qBinom (Nat.card F) k 1 *
          Nat.card {A : Submodule F V // Module.finrank F A = k ∧ ∀ P ∈ S, ¬ P ≤ A}) := by
  have : Finite V := Module.finite_of_finite F
  let PtsOut := {Q : Submodule F V // Module.finrank F Q = 1 ∧ Q ∉ S}
  cases nonempty_fintype PtsOut
  rw [← sum_line_collapse_eq S hS, ← sum_natCard_avoiding_point_eq k S,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun Q _ ↦ ?_
  let SQ := (fun P : Submodule F V ↦ P.map Q.1.mkQ) '' S
  have hSQ_le : Nat.card SQ ≤ Nat.card S :=
    Nat.card_le_card_of_surjective (fun x : S ↦ ⟨x.1.map Q.1.mkQ, x.1, x.2, rfl⟩)
      (fun ⟨_, P, hP, rfl⟩ ↦ ⟨⟨P, hP⟩, rfl⟩)
  have hquot := natCard_avoiding_point_ge_of_quot hk hkV hS Q.2.1 Q.2.2 (hSQ_le.trans_lt hS_lt)
  exact (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hS_lt.le _)).trans hquot

/-- Line-defect concentration bound for point families $S$ with few avoiding $k$-subspaces when
$q \ge \max(12, 4(k - 2))$ and $2 \le k \le \dim_F V$, with $m = \dim_F V - k + 1$:
$11 \sum_{M : r(M) \ge 1} (q + 1 - r(M))(r(M) - 1) \le
16 C q^{\max(0,\, 2k - 3 + e - m(k - 2))}$. -/
theorem sum_line_defect_le_of_natCard_avoiding_le {k C e : ℕ}
    (hk : 2 ≤ k) (hkV : k ≤ Module.finrank F V)
    (hq4 : 4 * (k - 2) ≤ Nat.card F) (hq12 : 12 ≤ Nat.card F)
    (S : Set (Submodule F V)) (hS : ∀ P ∈ S, Module.finrank F P = 1)
    (hS_lt : Nat.card S < qBinom (Nat.card F) (Module.finrank F V - k + 1) 1)
    (hA : Nat.card {A : Submodule F V // Module.finrank F A = k ∧ ∀ P ∈ S, ¬ P ≤ A} ≤
      C * (Nat.card F) ^ e) :
    11 * (∑ᶠ M : {M : Submodule F V // Module.finrank F M = 2 ∧ ∃ P ∈ S, P ≤ M},
        (Nat.card F + 1 - Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ M.1}) *
          (Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ M.1} - 1)) ≤
      16 * C * (Nat.card F) ^ (2 * k - 3 + e - (Module.finrank F V - k + 1) * (k - 2)) := by
  set q := Nat.card F
  set m := Module.finrank F V - k + 1
  set L := ∑ᶠ M : {M : Submodule F V // Module.finrank F M = 2 ∧ ∃ P ∈ S, P ≤ M},
    (q + 1 - Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ M.1}) *
      (Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ M.1} - 1)
  have hq1 : 1 ≤ q := by omega
  have hpow_pos : 0 < q ^ (m * (k - 2)) := Nat.pow_pos hq1
  have hbase := sum_line_defect_mul_pow_le hk hkV S hS hS_lt
  have h1 : 3 * (q + 1) ^ (k - 2) ≤ 4 * q ^ (k - 2) := add_one_pow_le_four_thirds hq4
  have h2 : 11 * qBinom q k 1 ≤ 12 * q ^ (k - 1) :=
    eleven_mul_qBinom_le_twelve_mul_pow (by omega) hq12
  have hmul : 3 * (11 * L) * q ^ (m * (k - 2)) ≤
      3 * (16 * C * q ^ (2 * k - 3 + e - m * (k - 2))) * q ^ (m * (k - 2)) := by
    calc 3 * (11 * L) * q ^ (m * (k - 2))
        = 33 * (L * q ^ (m * (k - 2))) := by ring
      _ ≤ 33 * ((q + 1) ^ (k - 2) * (qBinom q k 1 *
            Nat.card {A : Submodule F V // Module.finrank F A = k ∧ ∀ P ∈ S, ¬ P ≤ A})) :=
          Nat.mul_le_mul_left 33 hbase
      _ = (3 * (q + 1) ^ (k - 2)) * (11 * qBinom q k 1) *
            Nat.card {A : Submodule F V // Module.finrank F A = k ∧ ∀ P ∈ S, ¬ P ≤ A} := by ring
      _ ≤ (4 * q ^ (k - 2)) * (12 * q ^ (k - 1)) * (C * q ^ e) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hA
      _ = 48 * C * q ^ ((k - 2) + (k - 1) + e) := by rw [pow_add, pow_add]; ring
      _ ≤ 48 * C * q ^ ((2 * k - 3 + e - m * (k - 2)) + m * (k - 2)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq1 (by omega))
      _ = 3 * (16 * C * q ^ (2 * k - 3 + e - m * (k - 2))) * q ^ (m * (k - 2)) := by
          rw [pow_add]; ring
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_mul_le_mul_right hmul hpow_pos) (by decide)

end DefectBounds

section AmbientCoreHelpers

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

private lemma natCard_nonRich_pairs_le (S : Set (Submodule F V))
    (hS : ∀ P ∈ S, Module.finrank F P = 1) (K : ℕ) :
    Nat.card {p : Submodule F V × Submodule F V // p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧
        Nat.card F + 1 ≤ K * (Nat.card F + 1 -
          Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ p.1 ⊔ p.2})} ≤
      K * (∑ᶠ M : {M : Submodule F V // Module.finrank F M = 2 ∧ ∃ P ∈ S, P ≤ M},
        (Nat.card F + 1 - Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ M.1}) *
          (Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ M.1} - 1)) := by
  have : Finite V := Module.finite_of_finite F
  let Bad := {p : Submodule F V × Submodule F V // p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧
    Nat.card F + 1 ≤ K * (Nat.card F + 1 -
      Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ p.1 ⊔ p.2})}
  let Lines := {M : Submodule F V // Module.finrank F M = 2 ∧ ∃ P ∈ S, P ≤ M}
  let spanLine : Bad → Lines := fun p ↦
    ⟨p.1.1 ⊔ p.1.2, finrank_sup_eq_two (hS p.1.1 p.2.1) (hS p.1.2 p.2.2.1) p.2.2.2.1,
      p.1.1, p.2.1, le_sup_left⟩
  cases nonempty_fintype Lines
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv spanLine), Nat.card_sigma,
    finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_le_sum fun M _ ↦ ?_
  set rM := Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ M.1}
  by_cases hbad : Nat.card F + 1 ≤ K * (Nat.card F + 1 - rM)
  · let SM := {P : Submodule F V // P ∈ S ∧ P ≤ M.1}
    have hfib_le : Nat.card {p : Bad // spanLine p = M} ≤ rM * (rM - 1) := by
      rw [← natCard_pair_ne SM]
      refine Nat.card_le_card_of_injective
        (fun (p : {p : Bad // spanLine p = M}) ↦
          have hMv : p.1.1.1 ⊔ p.1.1.2 = M.1 := congrArg Subtype.val p.2
          (⟨(⟨p.1.1.1, p.1.2.1, hMv ▸ le_sup_left⟩, ⟨p.1.1.2, p.1.2.2.1, hMv ▸ le_sup_right⟩),
            fun h ↦ p.1.2.2.2.1 (congrArg (fun x : SM ↦ x.1) h)⟩ : {p : SM × SM // p.1 ≠ p.2}))
        (fun _ _ h ↦ Subtype.ext (Subtype.ext (Prod.ext
          (congrArg (fun x : {p : SM × SM // p.1 ≠ p.2} ↦ x.1.1.1) h)
          (congrArg (fun x : {p : SM × SM // p.1 ≠ p.2} ↦ x.1.2.1) h))))
    have hrM_le : rM ≤ Nat.card F + 1 :=
      qBinom_two_one (Nat.card F) ▸ natCard_subset_subspace_le M.2.1 S hS
    calc Nat.card {p : Bad // spanLine p = M} ≤ rM * (rM - 1) := hfib_le
      _ ≤ (Nat.card F + 1) * (rM - 1) := Nat.mul_le_mul_right _ hrM_le
      _ ≤ (K * (Nat.card F + 1 - rM)) * (rM - 1) := Nat.mul_le_mul_right _ hbad
      _ = K * ((Nat.card F + 1 - rM) * (rM - 1)) := by ring
  · have : IsEmpty {p : Bad // spanLine p = M} := ⟨fun ⟨p, hp⟩ ↦ by
      have hp' := p.2.2.2.2
      have hMv : p.1.1 ⊔ p.1.2 = M.1 := congrArg Subtype.val hp
      rw [hMv] at hp'
      exact hbad hp'⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

private lemma natCard_core_compl_le (S : Set (Submodule F V)) (K L M₀ : ℕ)
    (hM₀ : Nat.card S ≤ L * (M₀ + 1)) :
    Nat.card {P : Submodule F V // P ∈ S ∧
        M₀ < Nat.card {Q : Submodule F V // Q ∈ S ∧ Q ≠ P ∧
          Nat.card F + 1 ≤ K * (Nat.card F + 1 -
            Nat.card {R : Submodule F V // R ∈ S ∧ R ≤ P ⊔ Q})}} * Nat.card S ≤
      L * Nat.card {p : Submodule F V × Submodule F V // p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧
        Nat.card F + 1 ≤ K * (Nat.card F + 1 -
          Nat.card {R : Submodule F V // R ∈ S ∧ R ≤ p.1 ⊔ p.2})} := by
  have : Finite V := Module.finite_of_finite F
  let Bad := {p : Submodule F V × Submodule F V // p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧
    Nat.card F + 1 ≤ K * (Nat.card F + 1 -
      Nat.card {R : Submodule F V // R ∈ S ∧ R ≤ p.1 ⊔ p.2})}
  let badDeg : S → ℕ := fun P ↦ Nat.card {Q : Submodule F V // Q ∈ S ∧ Q ≠ P.1 ∧
    Nat.card F + 1 ≤ K * (Nat.card F + 1 -
      Nat.card {R : Submodule F V // R ∈ S ∧ R ≤ P.1 ⊔ Q})}
  cases nonempty_fintype S
  classical
  have hsum : Nat.card Bad = ∑ᶠ P : S, badDeg P := by
    let fstP : Bad → S := fun p ↦ ⟨p.1.1, p.2.1⟩
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv fstP), Nat.card_sigma, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun P _ ↦ Nat.card_congr
      { toFun := fun ⟨p, hp⟩ ↦
          have hpval : p.1.1 = P.1 := congrArg Subtype.val hp
          ⟨p.1.2, p.2.2.1, fun heq ↦ p.2.2.2.1 (hpval ▸ heq.symm), hpval ▸ p.2.2.2.2⟩
        invFun := fun Q ↦ ⟨⟨(P.1, Q.1), P.2, Q.2.1, Q.2.2.1.symm, Q.2.2.2⟩, rfl⟩
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, hp⟩ ↦
          Subtype.ext (Subtype.ext (Prod.ext (congrArg Subtype.val hp).symm rfl))
        right_inv := fun _ ↦ rfl }
  rw [← natCard_subtype_subtype (· ∈ S) (fun P ↦ M₀ < Nat.card {Q : Submodule F V // Q ∈ S ∧
    Q ≠ P ∧ Nat.card F + 1 ≤ K * (Nat.card F + 1 -
      Nat.card {R : Submodule F V // R ∈ S ∧ R ≤ P ⊔ Q})}),
    hsum, finsum_eq_sum_of_fintype, Finset.mul_sum,
    Nat.card_eq_fintype_card (α := {P : S // M₀ < badDeg P}), Fintype.card_subtype]
  calc (Finset.univ.filter (fun P : S ↦ M₀ < badDeg P)).card * Nat.card S
      = ∑ _P ∈ Finset.univ.filter (fun P : S ↦ M₀ < badDeg P), Nat.card S := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ P ∈ Finset.univ.filter (fun P : S ↦ M₀ < badDeg P), L * badDeg P :=
        Finset.sum_le_sum fun P hP ↦ hM₀.trans (Nat.mul_le_mul_left L (Finset.mem_filter.mp hP).2)
    _ ≤ ∑ P : S, L * badDeg P := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private lemma natCard_core_bad_pair_at_le (S S' : Set (Submodule F V)) (hS'S : S' ⊆ S)
    (hS : ∀ P ∈ S, Module.finrank F P = 1) (A D M₀ : ℕ) (hAD : A = 2 * D)
    {Y : Submodule F V} (hYS' : Y ∈ S')
    (hY_rich : Nat.card {Z : Submodule F V // Z ∈ S ∧ Z ≠ Y ∧
        Nat.card F + 1 ≤ A * (Nat.card F + 1 -
          Nat.card {R : Submodule F V // R ∈ S ∧ R ≤ Y ⊔ Z})} ≤ M₀) :
    Nat.card {Z : Submodule F V // Z ∈ S' ∧ Z ≠ Y ∧
        D * Nat.card {R : Submodule F V // R ∈ S' ∧ R ≤ Y ⊔ Z} < (D - 1) * Nat.card F} ≤
      M₀ + A * Nat.card {P : Submodule F V // P ∈ S ∧ P ∉ S'} := by
  have : Finite V := Module.finite_of_finite F
  let q := Nat.card F
  let Target := {Z : Submodule F V // Z ∈ S' ∧ Z ≠ Y ∧
    D * Nat.card {R : Submodule F V // R ∈ S' ∧ R ≤ Y ⊔ Z} < (D - 1) * q}
  let Part1 := {Z : Submodule F V // Z ∈ S ∧ Z ≠ Y ∧
    q + 1 ≤ A * (q + 1 - Nat.card {R : Submodule F V // R ∈ S ∧ R ≤ Y ⊔ Z})}
  let Part2 := {Z : Submodule F V // Z ∈ S' ∧ Z ≠ Y ∧
    A * (q + 1 - Nat.card {R : Submodule F V // R ∈ S ∧ R ≤ Y ⊔ Z}) < q + 1 ∧
    D * Nat.card {R : Submodule F V // R ∈ S' ∧ R ≤ Y ⊔ Z} < (D - 1) * q}
  let isRich : Target → Prop :=
    fun Z ↦ q + 1 ≤ A * (q + 1 - Nat.card {R : Submodule F V // R ∈ S ∧ R ≤ Y ⊔ Z.1})
  have hsplit_t := natCard_split isRich
  have hP1 : Nat.card {Z : Target // isRich Z} ≤ Nat.card Part1 :=
    Nat.card_le_card_of_injective
      (fun (Z : {Z : Target // isRich Z}) ↦ (⟨Z.1.1, hS'S Z.1.2.1, Z.1.2.2.1, Z.2⟩ : Part1))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : Part1 ↦ x.1) h)))
  have hP2 : Nat.card {Z : Target // ¬ isRich Z} ≤ Nat.card Part2 :=
    Nat.card_le_card_of_injective
      (fun (Z : {Z : Target // ¬ isRich Z}) ↦
        (⟨Z.1.1, Z.1.2.1, Z.1.2.2.1, Nat.lt_of_not_ge Z.2, Z.1.2.2.2⟩ : Part2))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : Part2 ↦ x.1) h)))
  let BadLines := {M : Submodule F V // Module.finrank F M = 2 ∧ Y ≤ M ∧
    A * (q + 1 - Nat.card {R : Submodule F V // R ∈ S ∧ R ≤ M}) < q + 1 ∧
    D * Nat.card {R : Submodule F V // R ∈ S' ∧ R ≤ M} < (D - 1) * q}
  let joinY : Part2 → BadLines := fun Z ↦
    ⟨Y ⊔ Z.1, finrank_sup_eq_two (hS Y (hS'S hYS')) (hS Z.1 (hS'S Z.2.1)) Z.2.2.1.symm,
      le_sup_left, Z.2.2.2⟩
  cases nonempty_fintype BadLines
  have hPart2_le : Nat.card Part2 ≤ Nat.card BadLines * q := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv joinY), Nat.card_sigma,
      Nat.card_eq_fintype_card (α := BadLines), ← Finset.card_univ, ← smul_eq_mul,
      ← Finset.sum_const]
    refine Finset.sum_le_sum fun M _ ↦ ?_
    let PtsM := {P : Submodule F V // P ≤ M.1 ∧ Module.finrank F P = 1}
    have hPtsM : Nat.card PtsM = q + 1 := by
      rw [Submodule.natCard_le_and_finrank_eq M.1 1, M.2.1, qBinom_two_one]
    let Y₀ : PtsM := ⟨Y, M.2.2.1, hS Y (hS'S hYS')⟩
    have hsum := natCard_ne_add_one Y₀
    have hfib_le : Nat.card {Z : Part2 // joinY Z = M} ≤ Nat.card {P : PtsM // P ≠ Y₀} :=
      Nat.card_le_card_of_injective
        (fun (Z : {Z : Part2 // joinY Z = M}) ↦
          (⟨⟨Z.1.1, (congrArg Subtype.val Z.2) ▸ le_sup_right, hS Z.1.1 (hS'S Z.1.2.1)⟩,
            fun h ↦ Z.1.2.2.1 (congrArg (fun x : PtsM ↦ x.1) h)⟩ : {P : PtsM // P ≠ Y₀}))
        (fun _ _ h ↦ Subtype.ext (Subtype.ext
          (congrArg (fun x : {P : PtsM // P ≠ Y₀} ↦ x.1.1) h)))
    omega
  let SOut := {P : Submodule F V // P ∈ S ∧ P ∉ S'}
  cases nonempty_fintype SOut
  classical
  have hBadLines_le : Nat.card BadLines * q ≤ A * Nat.card SOut := by
    have hline_gap : ∀ M : BadLines, q ≤ A * Nat.card {P : SOut // P.1 ≤ M.1} := by
      intro M
      let SM := {R : Submodule F V // R ∈ S ∧ R ≤ M.1}
      have hpart := natCard_split (fun R : SM ↦ R.1 ∈ S')
      have hin : Nat.card {R : SM // R.1 ∈ S'} =
          Nat.card {R : Submodule F V // R ∈ S' ∧ R ≤ M.1} :=
        (natCard_subtype_subtype _ _).trans <| Nat.card_congr
          { toFun := fun R ↦ ⟨R.1, R.2.2, R.2.1.2⟩
            invFun := fun R ↦ ⟨R.1, ⟨hS'S R.2.1, R.2.2⟩, R.2.1⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      have hout : Nat.card {R : SM // R.1 ∉ S'} = Nat.card {P : SOut // P.1 ≤ M.1} :=
        Nat.card_congr
          { toFun := fun R ↦ ⟨⟨R.1.1, R.1.2.1, R.2⟩, R.1.2.2⟩
            invFun := fun P ↦ ⟨⟨P.1.1, P.1.2.1, P.2⟩, P.1.2.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      rw [hin, hout] at hpart
      have hSM_le : Nat.card SM ≤ q + 1 :=
        qBinom_two_one q ▸ natCard_subset_subspace_le M.2.1 S hS
      have hrich : A * (q + 1 - Nat.card SM) ≤ q := Nat.lt_succ_iff.mp M.2.2.2.1
      have hnot := M.2.2.2.2
      have hD1 : 1 ≤ D := by
        have hpos : 0 < (D - 1) * q := (Nat.zero_le _).trans_lt hnot
        by_contra h0
        have : D - 1 = 0 := by omega
        rw [this, zero_mul] at hpos
        exact (lt_irrefl 0) hpos
      zify [hSM_le, hD1] at hrich hnot hpart hAD
      exact_mod_cast (by nlinarith : (q : ℤ) ≤ (A : ℤ) * ↑(Nat.card {P : SOut // P.1 ≤ M.1}))
    have hsum_lines : ∑ M : BadLines, Nat.card {P : SOut // P.1 ≤ M.1} ≤ Nat.card SOut := by
      have hcomm := finsum_natCard_comm (fun (M : BadLines) (P : SOut) ↦ P.1 ≤ M.1)
      rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at hcomm
      have hle : ∑ P : SOut, Nat.card {M : BadLines // P.1 ≤ M.1} ≤ ∑ _P : SOut, 1 := by
        refine Finset.sum_le_sum fun P _ ↦ ?_
        have hsub : Subsingleton {M : BadLines // P.1 ≤ M.1} := ⟨fun M₁ M₂ ↦ by
          apply Subtype.ext; apply Subtype.ext
          have hne : Y ≠ P.1 := fun heq ↦ P.2.2 (heq ▸ hYS')
          exact (eq_sup_of_finrank_two (hS Y (hS'S hYS')) (hS P.1 P.2.1) hne
            M₁.1.2.1 M₁.1.2.2.1 M₁.2).symm.trans
            (eq_sup_of_finrank_two (hS Y (hS'S hYS')) (hS P.1 P.2.1) hne
              M₂.1.2.1 M₂.1.2.2.1 M₂.2)⟩
        exact (Nat.card_le_card_of_injective (fun _ ↦ ())
          fun _ _ _ ↦ Subsingleton.elim _ _).trans_eq (Nat.card_unique : Nat.card Unit = 1)
      have hrhs : (∑ _P : SOut, (1 : ℕ)) = Nat.card SOut := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ← Nat.card_eq_fintype_card]
      exact hcomm ▸ hle.trans_eq hrhs
    calc Nat.card BadLines * q
        = ∑ _M : BadLines, q := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
      _ ≤ ∑ M : BadLines, A * Nat.card {P : SOut // P.1 ≤ M.1} :=
          Finset.sum_le_sum fun M _ ↦ hline_gap M
      _ = A * ∑ M : BadLines, Nat.card {P : SOut // P.1 ≤ M.1} := (Finset.mul_sum _ _ _).symm
      _ ≤ A * Nat.card SOut := Nat.mul_le_mul_left A hsum_lines
  have hPart1_le : Nat.card Part1 ≤ M₀ := hY_rich
  change Nat.card Target ≤ M₀ + A * Nat.card SOut
  omega

private lemma natCard_sup_point_core_ge (U : Submodule F V) (S' : Set (Submodule F V))
    (hS' : ∀ P ∈ S', Module.finrank F P = 1) {Z : Submodule F V} (hZS' : Z ∈ S')
    (hZU : ¬ Z ≤ U) :
    1 + ∑ᶠ Y : {Y : Submodule F V // Y ∈ S' ∧ Y ≤ U},
        (Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ Y.1 ⊔ Z} - 1) ≤
      Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ U ⊔ Z} := by
  have : Finite V := Module.finite_of_finite F
  let SU := {Y : Submodule F V // Y ∈ S' ∧ Y ≤ U}
  let Good := {P : Submodule F V // P ∈ S' ∧ P ≤ U ⊔ Z ∧ P ≠ Z}
  let Pairs := Σ Y : SU, {P : Submodule F V // P ∈ S' ∧ P ≤ Y.1 ⊔ Z ∧ P ≠ Z}
  cases nonempty_fintype SU
  have hinj : Function.Injective (fun p : Pairs ↦
      (⟨p.2.1, p.2.2.1, p.2.2.2.1.trans (sup_le_sup_right p.1.2.2 Z), p.2.2.2.2⟩ : Good)) := by
    rintro ⟨Y₁, ⟨P₁, hP₁S, hP₁Y, hP₁Z⟩⟩ ⟨Y₂, ⟨P₂, hP₂S, hP₂Y, hP₂Z⟩⟩ h
    obtain rfl : P₁ = P₂ := congrArg (fun g : Good ↦ g.1) h
    have hL₁ := eq_sup_of_finrank_two (hS' Z hZS') (hS' P₁ hP₁S) hP₁Z.symm
      (finrank_sup_eq_two (hS' Y₁.1 Y₁.2.1) (hS' Z hZS') (fun hle ↦ hZU (hle.symm ▸ Y₁.2.2)))
      le_sup_right hP₁Y
    have hL₂ := eq_sup_of_finrank_two (hS' Z hZS') (hS' P₁ hP₁S) hP₁Z.symm
      (finrank_sup_eq_two (hS' Y₂.1 Y₂.2.1) (hS' Z hZS') (fun hle ↦ hZU (hle.symm ▸ Y₂.2.2)))
      le_sup_right hP₂Y
    have hYeq : Y₁.1 = Y₂.1 := by
      rw [← sup_inf_eq_of_finrank_one (hS' Z hZS') hZU Y₁.2.2,
        ← sup_inf_eq_of_finrank_one (hS' Z hZS') hZU Y₂.2.2, ← hL₁, ← hL₂]
    obtain rfl : Y₁ = Y₂ := Subtype.ext hYeq
    rfl
  have hPairs_le : Nat.card Pairs ≤ Nat.card Good := Nat.card_le_card_of_injective _ hinj
  have hfib_eq : ∀ Y : SU, Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ Y.1 ⊔ Z ∧ P ≠ Z} =
      Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ Y.1 ⊔ Z} - 1 := fun Y ↦ by
    let SY := {P : Submodule F V // P ∈ S' ∧ P ≤ Y.1 ⊔ Z}
    have hsum := natCard_ne_add_one (⟨Z, hZS', le_sup_right⟩ : SY)
    have hcongr : Nat.card {P : SY // P ≠ ⟨Z, hZS', le_sup_right⟩} =
        Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ Y.1 ⊔ Z ∧ P ≠ Z} :=
      Nat.card_congr
        { toFun := fun P ↦ ⟨P.1.1, P.1.2.1, P.1.2.2, fun h ↦ P.2 (Subtype.ext h)⟩
          invFun := fun P ↦ ⟨⟨P.1, P.2.1, P.2.2.1⟩, fun h ↦ P.2.2.2 (congrArg Subtype.val h)⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcongr] at hsum
    change Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ Y.1 ⊔ Z ∧ P ≠ Z} + 1 =
      Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ Y.1 ⊔ Z} at hsum
    omega
  rw [Nat.card_sigma] at hPairs_le
  simp_rw [hfib_eq] at hPairs_le
  rw [finsum_eq_sum_of_fintype]
  let SUZ := {P : Submodule F V // P ∈ S' ∧ P ≤ U ⊔ Z}
  have htot := natCard_ne_add_one (⟨Z, hZS', le_sup_right⟩ : SUZ)
  have hGood_congr : Nat.card {P : SUZ // P ≠ ⟨Z, hZS', le_sup_right⟩} = Nat.card Good :=
    Nat.card_congr
      { toFun := fun P ↦ ⟨P.1.1, P.1.2.1, P.1.2.2, fun h ↦ P.2 (Subtype.ext h)⟩
        invFun := fun P ↦ ⟨⟨P.1, P.2.1, P.2.2.1⟩, fun h ↦ P.2.2.2 (congrArg Subtype.val h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hGood_congr] at htot
  change Nat.card Good + 1 = Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ U ⊔ Z} at htot
  change 1 + ∑ Y : SU, (Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ Y.1 ⊔ Z} - 1) ≤
    Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ U ⊔ Z}
  rw [← htot, add_comm]
  exact Nat.add_le_add_right hPairs_le 1

private lemma exists_dense_core_step {M d : ℕ} (hd : 1 ≤ d) (hMd : 3 * d ≤ M)
    (hq : M ≤ Nat.card F) (S S' : Set (Submodule F V))
    (hS : ∀ P ∈ S, Module.finrank F P = 1) (hS'S : S' ⊆ S) {U : Submodule F V}
    (hU : Module.finrank F U = d) (B : ℕ)
    (hbad_at : ∀ Y ∈ S', Nat.card {Z : Submodule F V // Z ∈ S' ∧ Z ≠ Y ∧
        M * Nat.card {R : Submodule F V // R ∈ S' ∧ R ≤ Y ⊔ Z} < (M - 1) * Nat.card F} ≤ B)
    (hS'Out_pos : 0 < Nat.card {Z : Submodule F V // Z ∈ S' ∧ ¬ Z ≤ U})
    (hbad_small : M * B ≤ Nat.card {Z : Submodule F V // Z ∈ S' ∧ ¬ Z ≤ U})
    (hU_dense : (M - 3 * (d - 1)) * (Nat.card F) ^ (d - 1) ≤
      M * Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ U}) :
    ∃ Z ∈ S', ¬ Z ≤ U ∧ Module.finrank F ↥(U ⊔ Z) = d + 1 ∧
      (M - 3 * d) * (Nat.card F) ^ d ≤
        M * Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ U ⊔ Z} := by
  have : Finite V := Module.finite_of_finite F
  set q := Nat.card F
  have hM3 : 3 ≤ M := by omega
  let SU := {Y : Submodule F V // Y ∈ S' ∧ Y ≤ U}
  let S'Out := {Z : Submodule F V // Z ∈ S' ∧ ¬ Z ≤ U}
  let GoodPair : SU → S'Out → Prop := fun Y Z ↦
    (M - 1) * q ≤ M * Nat.card {R : Submodule F V // R ∈ S' ∧ R ≤ Y.1 ⊔ Z.1}
  cases nonempty_fintype SU
  cases nonempty_fintype S'Out
  classical
  have hY_good : ∀ Y : SU, Nat.card S'Out - B ≤ Nat.card {Z : S'Out // GoodPair Y Z} := by
    intro Y
    have hsum := natCard_split (fun Z : S'Out ↦ GoodPair Y Z)
    let BadZ := {Z : Submodule F V // Z ∈ S' ∧ Z ≠ Y.1 ∧
      M * Nat.card {R : Submodule F V // R ∈ S' ∧ R ≤ Y.1 ⊔ Z} < (M - 1) * q}
    have hbad_le : Nat.card {Z : S'Out // ¬ GoodPair Y Z} ≤ Nat.card BadZ :=
      Nat.card_le_card_of_injective
        (fun (Z : {Z : S'Out // ¬ GoodPair Y Z}) ↦
          (⟨Z.1.1, Z.1.2.1, fun hZY ↦ Z.1.2.2 (hZY ▸ Y.2.2), Nat.lt_of_not_ge Z.2⟩ : BadZ))
        (fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : BadZ ↦ x.1) h)))
    have hbad_B := hbad_le.trans (hbad_at Y.1 Y.2.1)
    omega
  have hdouble : (M - 1) * Nat.card SU * Nat.card S'Out ≤
      ∑ Z : S'Out, M * Nat.card {Y : SU // GoodPair Y Z} := by
    have hcomm := finsum_natCard_comm GoodPair
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at hcomm
    have hm_le : (M - 1) * Nat.card S'Out ≤ M * Nat.card S'Out - M * B := by
      rw [Nat.sub_mul, one_mul]; exact Nat.sub_le_sub_left hbad_small _
    calc (M - 1) * Nat.card SU * Nat.card S'Out
        = Nat.card SU * ((M - 1) * Nat.card S'Out) := by ring
      _ ≤ Nat.card SU * (M * (Nat.card S'Out - B)) := by
          rw [Nat.mul_sub_left_distrib]; exact Nat.mul_le_mul_left _ hm_le
      _ = ∑ _Y : SU, M * (Nat.card S'Out - B) := by
          rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul]
      _ ≤ ∑ Y : SU, M * Nat.card {Z : S'Out // GoodPair Y Z} :=
          Finset.sum_le_sum fun Y _ ↦ Nat.mul_le_mul_left _ (hY_good Y)
      _ = ∑ Z : S'Out, M * Nat.card {Y : SU // GoodPair Y Z} := by
          rw [← Finset.mul_sum, hcomm, Finset.mul_sum]
  have hZ_ex : ∃ Z : S'Out, (M - 1) * Nat.card SU ≤ M * Nat.card {Y : SU // GoodPair Y Z} := by
    by_contra hnone; push Not at hnone
    have hlt : ∑ Z : S'Out, M * Nat.card {Y : SU // GoodPair Y Z} <
        (M - 1) * Nat.card SU * Nat.card S'Out := by
      calc ∑ Z : S'Out, M * Nat.card {Y : SU // GoodPair Y Z}
          < ∑ _Z : S'Out, (M - 1) * Nat.card SU :=
            Finset.sum_lt_sum_of_nonempty
              (by rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff, ← Nat.card_eq_fintype_card]
                  exact hS'Out_pos) (fun Z _ ↦ hnone Z)
        _ = (M - 1) * Nat.card SU * Nat.card S'Out := by
            rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul,
              mul_comm]
    omega
  obtain ⟨Z, hZ_good⟩ := hZ_ex
  refine ⟨Z.1, Z.2.1, Z.2.2,
    by rw [Submodule.finrank_sup_of_finrank_eq_one (hS Z.1 (hS'S Z.2.1)) Z.2.2, hU], ?_⟩
  have hdisj : 1 + ∑ Y : SU, (Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ Y.1 ⊔ Z.1} - 1) ≤
      Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ U ⊔ Z.1} := by
    have h := natCard_sup_point_core_ge U S' (fun P hP ↦ hS P (hS'S hP)) Z.2.1 Z.2.2
    rwa [finsum_eq_sum_of_fintype] at h
  have hline_ge : ∀ Y : SU, GoodPair Y Z →
      (M - 2) * q ≤ M * (Nat.card {R : Submodule F V // R ∈ S' ∧ R ≤ Y.1 ⊔ Z.1} - 1) := by
    intro Y hYZ
    have hYZ' : (M - 1) * q ≤ M * Nat.card {R : Submodule F V // R ∈ S' ∧ R ≤ Y.1 ⊔ Z.1} := hYZ
    have hr_pos : 1 ≤ Nat.card {R : Submodule F V // R ∈ S' ∧ R ≤ Y.1 ⊔ Z.1} := by
      by_contra h0
      have heq0 : Nat.card {R : Submodule F V // R ∈ S' ∧ R ≤ Y.1 ⊔ Z.1} = 0 := by omega
      rw [heq0, mul_zero] at hYZ'
      have : 0 < (M - 1) * q := Nat.mul_pos (by omega) (by omega)
      omega
    rw [Nat.mul_sub_left_distrib, mul_one]
    have hmul_ge := Nat.mul_le_mul_left M hr_pos
    rw [mul_one] at hmul_ge
    zify [hmul_ge, show 2 ≤ M by omega, show 1 ≤ M by omega] at hYZ' ⊢
    nlinarith
  have hsum_step : Nat.card {Y : SU // GoodPair Y Z} * ((M - 2) * q) ≤
      M * Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ U ⊔ Z.1} := by
    calc Nat.card {Y : SU // GoodPair Y Z} * ((M - 2) * q)
        = ∑ _Y ∈ Finset.univ.filter (fun Y : SU ↦ GoodPair Y Z), (M - 2) * q := by
          rw [Finset.sum_const, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, smul_eq_mul]
      _ ≤ ∑ Y ∈ Finset.univ.filter (fun Y : SU ↦ GoodPair Y Z),
            M * (Nat.card {R : Submodule F V // R ∈ S' ∧ R ≤ Y.1 ⊔ Z.1} - 1) :=
          Finset.sum_le_sum fun Y hY ↦ hline_ge Y (Finset.mem_filter.mp hY).2
      _ ≤ ∑ Y : SU, M * (Nat.card {R : Submodule F V // R ∈ S' ∧ R ≤ Y.1 ⊔ Z.1} - 1) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ M * Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ U ⊔ Z.1} := by
          rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ (by omega)
  have hpoly : M ^ 2 * (M - 3 * d) ≤ (M - 1) * (M - 2) * (M - 3 * (d - 1)) := by
    zify [hMd, show 3 * (d - 1) ≤ M by omega, show 1 ≤ M by omega, show 2 ≤ M by omega, hd]
    have hdiff : ((M : ℤ) - 1) * (M - 2) * (M - 3 * (d - 1)) - M ^ 2 * (M - 3 * d) =
        (9 * (M : ℤ) - 6) * (d - 1) + 2 * M := by ring
    have hM3' : (3 : ℤ) ≤ M := by exact_mod_cast hM3
    have hd1 : (1 : ℤ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hpow_d : q ^ d = q ^ (d - 1) * q := by rw [← pow_succ, show d - 1 + 1 = d by omega]
  have hmul3 : M ^ 2 * ((M - 3 * d) * q ^ d) ≤
      M ^ 2 * (M * Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ U ⊔ Z.1}) := by
    calc M ^ 2 * ((M - 3 * d) * q ^ d)
        = (M ^ 2 * (M - 3 * d)) * q ^ d := by ring
      _ ≤ ((M - 1) * (M - 2) * (M - 3 * (d - 1))) * (q ^ (d - 1) * q) := by
          rw [← hpow_d]; exact Nat.mul_le_mul_right _ hpoly
      _ = (M - 1) * (M - 2) * ((M - 3 * (d - 1)) * q ^ (d - 1)) * q := by ring
      _ ≤ (M - 1) * (M - 2) * (M * Nat.card SU) * q :=
          Nat.mul_le_mul_right q (Nat.mul_le_mul_left _ hU_dense)
      _ = M * ((M - 1) * Nat.card SU) * ((M - 2) * q) := by ring
      _ ≤ M * (M * Nat.card {Y : SU // GoodPair Y Z}) * ((M - 2) * q) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hZ_good)
      _ = M ^ 2 * (Nat.card {Y : SU // GoodPair Y Z} * ((M - 2) * q)) := by ring
      _ ≤ M ^ 2 * (M * Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ U ⊔ Z.1}) :=
          Nat.mul_le_mul_left _ hsum_step
  exact Nat.le_of_mul_le_mul_left hmul3 (Nat.pow_pos (by omega))

end AmbientCoreHelpers

section AmbientSubspaceTheorem

/-- Explicit-threshold existence of a $(d - k + 1)$-dimensional ambient subspace $S_0 \le V$
capturing at least an $a / b$ fraction of its projective points inside a point family $S$
satisfying $q^{d - k} \le c_{\mathrm{lo}} |S|$, $|S| < \binom{d - k + 1}{1}_q$, and
$|\mathcal{A}| \le C q^e$ with $e + 2k \le (d - k + 1)k$, where $d = \dim_F V$, $m = d - k + 1$,
and $q \ge \max(8bm,\, 4(k - 2),\, 16 c_{\mathrm{lo}},\, 524288 b^4 m^4 c_{\mathrm{lo}}^2 C)$. -/
theorem ambient_subspace_dense_points {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k C c_lo e a b : ℕ} (hk : 2 ≤ k) (hkV : k < Module.finrank F V)
    (hc_lo : 1 ≤ c_lo) (he : e + 2 * k ≤ (Module.finrank F V - k + 1) * k)
    (hab : a < b)
    (hq : max (max (8 * b * (Module.finrank F V - k + 1)) (4 * (k - 2)))
      (max (16 * c_lo)
        (524288 * b ^ 4 * (Module.finrank F V - k + 1) ^ 4 * c_lo ^ 2 * C)) ≤ Nat.card F)
    (S : Set (Submodule F V)) (hS : ∀ P ∈ S, Module.finrank F P = 1)
    (hS_lo : (Nat.card F) ^ (Module.finrank F V - k) ≤ c_lo * Nat.card S)
    (hS_lt : Nat.card S < qBinom (Nat.card F) (Module.finrank F V - k + 1) 1)
    (hA : Nat.card {A : Submodule F V // Module.finrank F A = k ∧ ∀ P ∈ S, ¬ P ≤ A} ≤
      C * (Nat.card F) ^ e) :
    ∃ S₀ : Submodule F V, Module.finrank F S₀ = Module.finrank F V - k + 1 ∧
      a * qBinom (Nat.card F) (Module.finrank F V - k + 1) 1 ≤
        b * Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ S₀} := by
  have : Finite V := Module.finite_of_finite F
  classical
  set q := Nat.card F
  set m := Module.finrank F V - k + 1
  set M := 8 * b * m
  set K := 2 * M
  set Lsplit := 2 * K
  set M₀ := Nat.card S / Lsplit
  have hm2 : 2 ≤ m := by omega
  have hb1 : 1 ≤ b := by omega
  have hqM : M ≤ q := (le_max_left _ _).trans ((le_max_left _ _).trans hq)
  have hq4 : 4 * (k - 2) ≤ q := (le_max_right _ _).trans ((le_max_left _ _).trans hq)
  have hqc : 16 * c_lo ≤ q := (le_max_left _ _).trans ((le_max_right _ _).trans hq)
  have hqC : 524288 * b ^ 4 * m ^ 4 * c_lo ^ 2 * C ≤ q :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hq)
  have hq16 : 16 ≤ q := hqM.trans' <|
    (by decide : 16 ≤ 8 * 1 * 2).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 8 hb1) hm2)
  have hq2 : 2 ≤ q := by omega
  have hq_4b : 4 * b ≤ q := hqM.trans' <| by
    rw [show M = 4 * b * (2 * m) by dsimp only [M]; ring]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hq_pow_lo : q ^ (m - 1) ≤ c_lo * Nat.card S := by
    simpa [show m - 1 = Module.finrank F V - k by omega] using hS_lo
  have le_cardS_of : ∀ x y : ℕ, x ≤ y * q ^ (m - 2) → c_lo * y ≤ q → x ≤ Nat.card S := by
    intro x y hxy hyq
    have hmul : c_lo * x ≤ c_lo * Nat.card S := calc
      c_lo * x ≤ c_lo * (y * q ^ (m - 2)) := Nat.mul_le_mul_left c_lo hxy
      _ = (c_lo * y) * q ^ (m - 2) := by ring
      _ ≤ q * q ^ (m - 2) := Nat.mul_le_mul_right _ hyq
      _ = q ^ (m - 1) := by rw [show m - 1 = (m - 2) + 1 by omega, ← pow_succ']
      _ ≤ c_lo * Nat.card S := hq_pow_lo
    exact Nat.le_of_mul_le_mul_left hmul hc_lo
  set L := ∑ᶠ M' : {M' : Submodule F V // Module.finrank F M' = 2 ∧ ∃ P ∈ S, P ≤ M'},
    (q + 1 - Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ M'.1}) *
      (Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ M'.1} - 1)
  have hdefect : L ≤ 2 * C * q ^ (2 * m - 3) := by
    have hraw : 11 * L ≤ 16 * C * q ^ (2 * k - 3 + e - m * (k - 2)) :=
      sum_line_defect_le_of_natCard_avoiding_le hk hkV.le hq4 (by omega : 12 ≤ q) S hS hS_lt hA
    have hmk : m * (k - 2) + 2 * m = m * k := by zify [hk]; ring
    have h11 : 11 * L ≤ 11 * (2 * C * q ^ (2 * m - 3)) := calc
      11 * L ≤ 16 * C * q ^ (2 * k - 3 + e - m * (k - 2)) := hraw
      _ ≤ 16 * C * q ^ (2 * m - 3) :=
          Nat.mul_le_mul_left (16 * C) (Nat.pow_le_pow_right (by omega) (by omega))
      _ = 16 * (C * q ^ (2 * m - 3)) := by ring
      _ ≤ 22 * (C * q ^ (2 * m - 3)) := Nat.mul_le_mul_right _ (by decide)
      _ = 11 * (2 * C * q ^ (2 * m - 3)) := by ring
    exact Nat.le_of_mul_le_mul_left h11 (by decide)
  let badDeg : Submodule F V → ℕ := fun P ↦ Nat.card {Q : Submodule F V // Q ∈ S ∧ Q ≠ P ∧
    q + 1 ≤ K * (q + 1 - Nat.card {R : Submodule F V // R ∈ S ∧ R ≤ P ⊔ Q})}
  let S' : Set (Submodule F V) := {P ∈ S | badDeg P ≤ M₀}
  have hS'S : S' ⊆ S := fun _ hP ↦ hP.1
  have hS'_sub_le : ∀ W : Submodule F V, Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ W} ≤
      Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ W} := fun W ↦
    Nat.card_le_card_of_injective
      (fun P ↦ (⟨P.1, hS'S P.2.1, P.2.2⟩ : {P : Submodule F V // P ∈ S ∧ P ≤ W}))
      (fun _ _ h ↦ Subtype.ext (congrArg (fun x : {P : Submodule F V // P ∈ S ∧ P ≤ W} ↦ x.1) h))
  have hBadPairs := (natCard_nonRich_pairs_le S hS K).trans (Nat.mul_le_mul_left K hdefect)
  have hM₀_le : Nat.card S ≤ Lsplit * (M₀ + 1) := (Nat.lt_mul_div_succ (Nat.card S) (by
    rw [show Lsplit = 32 * b * m by dsimp only [Lsplit, K, M]; ring]
    exact Nat.mul_pos (Nat.mul_pos (by decide) hb1) (by omega))).le
  have hS'_compl_mul : Nat.card {P : Submodule F V // P ∈ S ∧ P ∉ S'} * Nat.card S ≤
      Lsplit * (K * (2 * C * q ^ (2 * m - 3))) := by
    have hcongr : Nat.card {P : Submodule F V // P ∈ S ∧ P ∉ S'} =
        Nat.card {P : Submodule F V // P ∈ S ∧ M₀ < badDeg P} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
        ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Nat.lt_of_not_ge fun hle ↦ h2 ⟨h1, hle⟩⟩,
         fun ⟨h1, h2⟩ ↦ ⟨h1, fun h ↦ Nat.not_le_of_lt h2 h.2⟩⟩)
    rw [hcongr]
    exact (natCard_core_compl_le S K Lsplit M₀ hM₀_le).trans (Nat.mul_le_mul_left Lsplit hBadPairs)
  have hS'_compl_le : Nat.card {P : Submodule F V // P ∈ S ∧ P ∉ S'} ≤
      1024 * b ^ 2 * m ^ 2 * c_lo * C * q ^ (m - 2) := by
    refine Nat.le_of_mul_le_mul_right (c := q ^ (m - 1)) ?_ (Nat.pow_pos (by omega))
    calc Nat.card {P : Submodule F V // P ∈ S ∧ P ∉ S'} * q ^ (m - 1)
        ≤ Nat.card {P : Submodule F V // P ∈ S ∧ P ∉ S'} * (c_lo * Nat.card S) :=
          Nat.mul_le_mul_left _ hq_pow_lo
      _ = c_lo * (Nat.card {P : Submodule F V // P ∈ S ∧ P ∉ S'} * Nat.card S) := by ring
      _ ≤ c_lo * (Lsplit * (K * (2 * C * q ^ (2 * m - 3)))) :=
          Nat.mul_le_mul_left c_lo hS'_compl_mul
      _ = (1024 * b ^ 2 * m ^ 2 * c_lo * C * q ^ (m - 2)) * q ^ (m - 1) := by
          rw [show 2 * m - 3 = (m - 2) + (m - 1) by omega, pow_add]; dsimp only [Lsplit, K, M]; ring
  have hS'_out8 : 8 * Nat.card {P : Submodule F V // P ∈ S ∧ P ∉ S'} ≤ Nat.card S :=
    le_cardS_of _ (8192 * b ^ 2 * m ^ 2 * c_lo * C)
      ((Nat.mul_le_mul_left 8 hS'_compl_le).trans_eq (by ring)) <| hqC.trans' <| by
        have hb24 : b ^ 2 ≤ b ^ 4 := Nat.pow_le_pow_right hb1 (by decide : 2 ≤ 4)
        have hm24 : m ^ 2 ≤ m ^ 4 := Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 4)
        calc c_lo * (8192 * b ^ 2 * m ^ 2 * c_lo * C)
            = 8192 * (b ^ 2 * m ^ 2) * (c_lo ^ 2 * C) := by ring
          _ ≤ 524288 * (b ^ 4 * m ^ 4) * (c_lo ^ 2 * C) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.mul_le_mul hb24 hm24))
          _ = 524288 * b ^ 4 * m ^ 4 * c_lo ^ 2 * C := by ring
  set B := M₀ + K * Nat.card {P : Submodule F V // P ∈ S ∧ P ∉ S'}
  have hbad_at : ∀ Y ∈ S', Nat.card {Z : Submodule F V // Z ∈ S' ∧ Z ≠ Y ∧
      M * Nat.card {R : Submodule F V // R ∈ S' ∧ R ≤ Y ⊔ Z} < (M - 1) * q} ≤ B :=
    fun Y hY ↦ natCard_core_bad_pair_at_le S S' hS'S hS K M M₀ rfl hY hY.2
  have hB_S : Lsplit * B ≤ 2 * Nat.card S := by
    have hM₀_mul : Lsplit * M₀ ≤ Nat.card S := Nat.mul_div_le (Nat.card S) Lsplit
    have hcompl_mul : Lsplit * (K * Nat.card {P : Submodule F V // P ∈ S ∧ P ∉ S'}) ≤
        Nat.card S := le_cardS_of _ (524288 * b ^ 4 * m ^ 4 * c_lo * C)
      ((Nat.mul_le_mul_left Lsplit (Nat.mul_le_mul_left K hS'_compl_le)).trans_eq
        (by dsimp only [Lsplit, K, M]; ring)) (hqC.trans' (by ring_nf; rfl))
    rw [mul_add, two_mul]; exact Nat.add_le_add hM₀_mul hcompl_mul
  have hS_16 : 16 ≤ Nat.card S :=
    le_cardS_of 16 16 (Nat.le_mul_of_pos_right 16 (Nat.pow_pos (by omega))) (by omega)
  have hS_split : Nat.card S' + Nat.card {P : Submodule F V // P ∈ S ∧ P ∉ S'} = Nat.card S := by
    have h := natCard_split (fun P : S ↦ P.1 ∈ S')
    have hin : Nat.card {P : S // P.1 ∈ S'} = Nat.card S' :=
      (natCard_subtype_subtype (· ∈ S) (· ∈ S')).trans <| Nat.card_congr
        { toFun := fun P ↦ ⟨P.1, P.2.2⟩, invFun := fun P ↦ ⟨P.1, hS'S P.2, P.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rwa [hin, natCard_subtype_subtype (· ∈ S) (· ∉ S')] at h
  have hS'_nonempty : S'.Nonempty := by
    have : Finite S' := Set.Finite.to_subtype (Set.toFinite S')
    obtain ⟨⟨Y₀, hY₀⟩⟩ := (Nat.card_pos_iff.mp (by omega : 0 < Nat.card S')).1
    exact ⟨Y₀, hY₀⟩
  have hchain : ∀ d : ℕ, 1 ≤ d → d ≤ m →
      ∃ U : Submodule F V, Module.finrank F U = d ∧
        (M - 3 * (d - 1)) * q ^ (d - 1) ≤
          M * Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ U} := by
    intro d
    induction d with
    | zero => intro h0; omega
    | succ d ih =>
      intro _ hd_le
      rcases eq_or_ne d 0 with rfl | hd0
      · obtain ⟨Y₀, hY₀⟩ := hS'_nonempty
        refine ⟨Y₀, hS Y₀ (hS'S hY₀), ?_⟩
        simp only [Nat.sub_self, mul_zero, Nat.sub_zero, pow_zero, mul_one]
        have : Finite {P : Submodule F V // P ∈ S' ∧ P ≤ Y₀} := Subtype.finite
        have : Nonempty {P : Submodule F V // P ∈ S' ∧ P ≤ Y₀} := ⟨⟨Y₀, hY₀, le_rfl⟩⟩
        exact Nat.le_mul_of_pos_right _ Nat.card_pos
      · obtain ⟨U, hU, hU_dense⟩ := ih (by omega) (by omega)
        have hU_pts8 : 8 * Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ U} ≤ Nat.card S := by
          have hqb_le : qBinom q d 1 ≤ 2 * q ^ (m - 2) :=
            (qBinom_one_right_mono (by omega : d ≤ m - 1)).trans
              (by simpa [show m - 1 - 1 = m - 2 by omega] using
                qBinom_one_right_le_two_mul_pow hq2 (by omega : 1 ≤ m - 1))
          exact le_cardS_of _ 16
            ((Nat.mul_le_mul_left 8 ((natCard_subset_subspace_le hU S hS).trans hqb_le)).trans_eq
              (by ring)) (by omega)
        have hS'_splitU : Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ U} +
            Nat.card {Z : Submodule F V // Z ∈ S' ∧ ¬ Z ≤ U} = Nat.card S' := by
          have : Finite S' := Set.Finite.to_subtype (Set.toFinite S')
          have h := natCard_split (fun Z : S' ↦ Z.1 ≤ U)
          rwa [natCard_subtype_subtype (· ∈ S') (· ≤ U),
            natCard_subtype_subtype (· ∈ S') (fun Z ↦ ¬ Z ≤ U)] at h
        have hS'_U_le := hS'_sub_le U
        have hS'Out_ge : 3 * Nat.card S ≤
            4 * Nat.card {Z : Submodule F V // Z ∈ S' ∧ ¬ Z ≤ U} := by omega
        have hbad_small : M * B ≤ Nat.card {Z : Submodule F V // Z ∈ S' ∧ ¬ Z ≤ U} := by
          have h4M : Lsplit * B = 4 * (M * B) := by dsimp only [Lsplit, K]; ring
          omega
        have hMd : 3 * d ≤ M := (Nat.mul_le_mul_left 3 (by omega : d ≤ m)).trans
          (Nat.mul_le_mul_right m (by omega : 3 ≤ 8 * b))
        obtain ⟨Z, _, _, hUZ_dim, hUZ_dense⟩ := exists_dense_core_step (by omega : 1 ≤ d)
          hMd hqM S S' hS hS'S hU B hbad_at (by omega) hbad_small hU_dense
        exact ⟨U ⊔ Z, hUZ_dim, by simpa using hUZ_dense⟩
  obtain ⟨S₀, hS₀, hS₀_dense⟩ := hchain m (by omega) le_rfl
  refine ⟨S₀, hS₀, ?_⟩
  have hS'₀_lo : (8 * b - 3) * q ^ (m - 1) ≤
      8 * b * Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ S₀} := by
    refine Nat.le_of_mul_le_mul_left (c := m) ?_ (by omega)
    calc m * ((8 * b - 3) * q ^ (m - 1))
        = (8 * b * m - 3 * m) * q ^ (m - 1) := by
          rw [← mul_assoc, Nat.mul_sub_left_distrib]; ring_nf
      _ ≤ (M - 3 * (m - 1)) * q ^ (m - 1) := Nat.mul_le_mul_right _ (by dsimp only [M]; omega)
      _ ≤ M * Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ S₀} := hS₀_dense
      _ = m * (8 * b * Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ S₀}) := by dsimp only [M]; ring
  have hqb_up : 4 * b * qBinom q m 1 ≤ (4 * b + 2) * q ^ (m - 1) := by
    have h2 : qBinom q (m - 1) 1 ≤ 2 * q ^ (m - 2) := by
      simpa [show m - 1 - 1 = m - 2 by omega] using
        qBinom_one_right_le_two_mul_pow hq2 (show 1 ≤ m - 1 by omega)
    calc 4 * b * qBinom q m 1
        = 4 * b * q ^ (m - 1) + 4 * b * qBinom q (m - 1) 1 := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, qBinom_one_right_succ, mul_add]
      _ ≤ 4 * b * q ^ (m - 1) + 2 * (4 * b * q ^ (m - 2)) :=
          Nat.add_le_add_left ((Nat.mul_le_mul_left (4 * b) h2).trans_eq (by ring)) _
      _ ≤ 4 * b * q ^ (m - 1) + 2 * (q * q ^ (m - 2)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hq_4b)) _
      _ = (4 * b + 2) * q ^ (m - 1) := by
          rw [show m - 1 = (m - 2) + 1 by omega, ← pow_succ']; ring
  have hcoeff : 2 * a * (4 * b + 2) ≤ b * (8 * b - 3) := by
    zify [show 3 ≤ 8 * b by omega]; nlinarith only [hab, hb1]
  have h8b : 8 * b * (a * qBinom q m 1) ≤
      8 * b * (b * Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ S₀}) := calc
    8 * b * (a * qBinom q m 1) = 2 * a * (4 * b * qBinom q m 1) := by ring
    _ ≤ (2 * a * (4 * b + 2)) * q ^ (m - 1) :=
        (Nat.mul_le_mul_left (2 * a) hqb_up).trans_eq (by ring)
    _ ≤ (b * (8 * b - 3)) * q ^ (m - 1) := Nat.mul_le_mul_right _ hcoeff
    _ ≤ b * (8 * b * Nat.card {P : Submodule F V // P ∈ S' ∧ P ≤ S₀}) :=
        (Nat.mul_le_mul_left b hS'₀_lo).trans_eq' (by ring)
    _ ≤ 8 * b * (b * Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ S₀}) := by
        rw [show 8 * b * (b * Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ S₀}) =
          b * (8 * b * Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ S₀}) by ring]
        exact Nat.mul_le_mul_left b (Nat.mul_le_mul_left (8 * b) (hS'_sub_le S₀))
  exact Nat.le_of_mul_le_mul_left h8b (by omega)

universe u v in
/-- For all $d, k, C, c_{\mathrm{lo}}, e, a, b \in \mathbb{N}$ with $2 \le k < d$,
$1 \le c_{\mathrm{lo}}$, $e + 2k \le (d - k + 1)k$, and $a < b$, there exists a field-order
threshold $q_1$ such that whenever $q = \mathrm{Nat.card}\,F \ge q_1$ and $\dim_F V = d$, every
point family $S$ satisfying $q^{d - k} \le c_{\mathrm{lo}} |S|$,
$|S| < \binom{d - k + 1}{1}_q$, and having at most $C q^e$ avoiding $k$-subspaces concentrates at
least an $a / b$ fraction of the points of some $(d - k + 1)$-dimensional subspace $S_0 \le V$. -/
theorem exists_ambient_subspace_dense_points {d k C c_lo e a b : ℕ}
    (hk : 2 ≤ k) (hkd : k < d) (hc_lo : 1 ≤ c_lo)
    (he : e + 2 * k ≤ (d - k + 1) * k) (hab : a < b) :
    ∃ q₁ : ℕ, ∀ {F : Type u} {V : Type v} [DivisionRing F] [Finite F]
      [AddCommGroup V] [Module F V] [FiniteDimensional F V],
      q₁ ≤ Nat.card F → Module.finrank F V = d →
      ∀ S : Set (Submodule F V), (∀ P ∈ S, Module.finrank F P = 1) →
      (Nat.card F) ^ (d - k) ≤ c_lo * Nat.card S →
      Nat.card S < qBinom (Nat.card F) (d - k + 1) 1 →
      Nat.card {A : Submodule F V // Module.finrank F A = k ∧ ∀ P ∈ S, ¬ P ≤ A} ≤
        C * (Nat.card F) ^ e →
      ∃ S₀ : Submodule F V, Module.finrank F S₀ = d - k + 1 ∧
        a * qBinom (Nat.card F) (d - k + 1) 1 ≤
          b * Nat.card {P : Submodule F V // P ∈ S ∧ P ≤ S₀} :=
  ⟨max (max (8 * b * (d - k + 1)) (4 * (k - 2)))
      (max (16 * c_lo) (524288 * b ^ 4 * (d - k + 1) ^ 4 * c_lo ^ 2 * C)),
    fun hq hV S hS hS_lo hS_lt hA ↦ by
      subst hV
      exact ambient_subspace_dense_points hk hkd hc_lo he hab hq S hS hS_lo hS_lt hA⟩

end AmbientSubspaceTheorem

end DenseNearBlockingConcentration

/-! ### 3. Avoiding-Subspace and Flag Lower Bounds Relative to Dense Ambient Subspaces -/

section AvoidingRelativeToAmbient

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Exact count of $n$-dimensional subspaces $A \le V$ meeting an $(n+2)$-dimensional subspace
$S_0 \le V$ in a prescribed $1$-dimensional point $R \le S_0$: $q^{n^2 - 1}$. -/
theorem natCard_avoiding_subspace_inter_eq_point {n : ℕ} (hV : Module.finrank F V = 2 * n + 1)
    (hn : 2 ≤ n) {S₀ R : Submodule F V} (hS₀ : Module.finrank F S₀ = n + 2)
    (hRS₀ : R ≤ S₀) (hR : Module.finrank F R = 1) :
    Nat.card {A : Submodule F V // Module.finrank F A = n ∧ A ⊓ S₀ = R} =
      (Nat.card F) ^ (n ^ 2 - 1) := by
  have hcnt := Submodule.natCard_finrank_eq_add_and_inf_eq S₀ R hRS₀ (n - 1)
  have hexp : (n + 1) * (n - 1) = n ^ 2 - 1 := by
    zify [show 1 ≤ n by omega, show 1 ≤ n ^ 2 by nlinarith]; ring
  rw [show Module.finrank F R + (n - 1) = n by omega,
    show Module.finrank F V - Module.finrank F S₀ = n - 1 by omega,
    show Module.finrank F S₀ - Module.finrank F R = n + 1 by omega,
    qBinom_self, one_mul, hexp] at hcnt
  exact hcnt

/-- Exact count of $n$-dimensional subspaces $A \le V$ meeting an $(n+2)$-dimensional subspace
$S_0 \le V$ in $R \le S_0$ ($\dim R = 1$) and containing a given point $P \not\le S_0$:
$q^{n^2 - n - 2}$. -/
theorem natCard_avoiding_subspace_inter_point_and_mem {n : ℕ}
    (hV : Module.finrank F V = 2 * n + 1) (hn : 2 ≤ n) {S₀ R P : Submodule F V}
    (hS₀ : Module.finrank F S₀ = n + 2) (hRS₀ : R ≤ S₀) (hR : Module.finrank F R = 1)
    (hP : Module.finrank F P = 1) (hPS₀ : ¬ P ≤ S₀) :
    Nat.card {A : Submodule F V // Module.finrank F A = n ∧ A ⊓ S₀ = R ∧ P ≤ A} =
      (Nat.card F) ^ (n ^ 2 - n - 2) := by
  let S₀' : Submodule F (V ⧸ P) := (S₀ ⊔ P).map P.mkQ
  let R' : Submodule F (V ⧸ P) := (R ⊔ P).map P.mkQ
  have hRS₀' : R' ≤ S₀' := Submodule.map_mono (sup_le_sup_right hRS₀ P)
  have hR' : Module.finrank F R' = 1 := by
    change Module.finrank F ↥((R ⊔ P).map P.mkQ) = 1
    rw [sup_comm, map_mkQ_sup_self]
    exact finrank_map_mkQ_eq_one_of_ne hP hR (fun heq ↦ hPS₀ (heq ▸ hRS₀))
  have hS₀'_dim : Module.finrank F S₀' = n + 2 := by
    rw [Submodule.finrank_map_mkQ_eq le_sup_right,
      Submodule.finrank_sup_of_finrank_eq_one hP hPS₀, hS₀, hP, Nat.add_sub_cancel]
  have hVQ : Module.finrank F (V ⧸ P) = 2 * n := by
    rw [Submodule.finrank_quot_eq_of_finrank_one hP, hV, Nat.add_sub_cancel]
  have hcnt := Submodule.natCard_finrank_eq_add_and_inf_eq S₀' R' hRS₀' (n - 2)
  have hexp : (n + 1) * (n - 2) = n ^ 2 - n - 2 := by
    have hn1 : n ≤ n ^ 2 := by nlinarith
    have hn2 : 2 ≤ n ^ 2 - n := by zify [hn1]; nlinarith
    zify [show 2 ≤ n by omega, hn1, hn2]; ring
  rw [show Module.finrank F (V ⧸ P) - Module.finrank F S₀' = n - 2 by omega,
    show Module.finrank F S₀' - Module.finrank F R' = n + 1 by omega,
    hR', qBinom_self, one_mul, hexp] at hcnt
  rw [← hcnt]
  refine Nat.card_congr
    { toFun := fun A ↦
        ⟨A.1.map P.mkQ,
          by rw [Submodule.finrank_map_mkQ_eq A.2.2.2, A.2.1, hP]; omega,
          by have h1 := (inf_sup_eq_sup_iff_of_finrank_one hP hPS₀ A.2.2.2 hRS₀).mpr A.2.2.1
             have h2 := congrArg (Submodule.quotPointEquiv P) (Subtype.ext h1 :
               (⟨A.1, A.2.2.2⟩ : {U // P ≤ U}) ⊓ ⟨S₀ ⊔ P, le_sup_right⟩ = ⟨R ⊔ P, le_sup_right⟩)
             rw [map_inf] at h2; exact h2⟩
      invFun := fun W ↦
        ⟨W.1.comap P.mkQ,
          by have := finrank_comap_mkQ_eq hP W.1; rw [W.2.1] at this; omega,
          by have hW_inf : (W.1.comap P.mkQ) ⊓ (S₀ ⊔ P) = R ⊔ P := by
               have h2 : (⟨W.1.comap P.mkQ, Submodule.le_comap_mkQ P W.1⟩ : {U // P ≤ U}) ⊓
                   ⟨S₀ ⊔ P, le_sup_right⟩ = ⟨R ⊔ P, le_sup_right⟩ := by
                 apply (Submodule.quotPointEquiv P).injective
                 rw [map_inf]
                 simpa [Submodule.quotPointEquiv_apply, S₀', R',
                   Submodule.map_comap_eq_self ((Submodule.range_mkQ P).symm ▸ le_top)] using W.2.2
               exact congrArg Subtype.val h2
             exact (inf_sup_eq_sup_iff_of_finrank_one hP hPS₀
               (Submodule.le_comap_mkQ P W.1) hRS₀).mp hW_inf,
          Submodule.le_comap_mkQ P W.1⟩
      left_inv := fun A ↦ Subtype.ext <| by
        simpa [Submodule.comap_map_mkQ P] using sup_eq_right.mpr A.2.2.2
      right_inv := fun W ↦ Subtype.ext <|
        Submodule.map_comap_eq_self ((Submodule.range_mkQ P).symm ▸ le_top) }

private lemma natCard_avoiding_inter_point_ge {n : ℕ}
    (hV : Module.finrank F V = 2 * n + 1) (hn : 2 ≤ n) (S : Set (Submodule F V))
    (hS : ∀ P ∈ S, Module.finrank F P = 1) {S₀ R : Submodule F V}
    (hS₀ : Module.finrank F S₀ = n + 2) (hRS₀ : R ≤ S₀) (hR : Module.finrank F R = 1)
    (hRS : R ∉ S) :
    (Nat.card F) ^ (n ^ 2 - 1) -
        Nat.card {P : Submodule F V // P ∈ S ∧ ¬ P ≤ S₀} *
          (Nat.card F) ^ (n ^ 2 - n - 2) ≤
      Nat.card {A : Submodule F V //
        (Module.finrank F A = n ∧ ∀ P ∈ S, ¬ P ≤ A) ∧ A ⊓ S₀ = R} := by
  have : Finite V := Module.finite_of_finite F
  let AllR := {A : Submodule F V // Module.finrank F A = n ∧ A ⊓ S₀ = R}
  let POut := {P : Submodule F V // P ∈ S ∧ ¬ P ≤ S₀}
  cases nonempty_fintype AllR
  cases nonempty_fintype POut
  classical
  have hAllR := natCard_avoiding_subspace_inter_eq_point hV hn hS₀ hRS₀ hR
  have hcompl := natCard_split (fun A : AllR ↦ ∀ P ∈ S, ¬ P ≤ A.1)
  have hbad_le : Nat.card {A : AllR // ¬ ∀ P ∈ S, ¬ P ≤ A.1} ≤
      Nat.card POut * (Nat.card F) ^ (n ^ 2 - n - 2) := by
    let badSet : POut → Finset AllR := fun P ↦ Finset.univ.filter (fun A : AllR ↦ P.1 ≤ A.1)
    have hsub : Finset.univ.filter (fun A : AllR ↦ ¬ ∀ P ∈ S, ¬ P ≤ A.1) ⊆
        Finset.univ.biUnion badSet := by
      intro A hA
      have hEx := (Finset.mem_filter.mp hA).2
      push Not at hEx
      obtain ⟨P, hPS, hPA⟩ := hEx
      have hnotS₀ : ¬ P ≤ S₀ := fun hPS₀ ↦
        hRS (Submodule.eq_of_le_of_finrank_eq (A.2.2 ▸ le_inf hPA hPS₀) ((hS P hPS).trans hR.symm) ▸
          hPS)
      exact Finset.mem_biUnion.mpr ⟨⟨P, hPS, hnotS₀⟩, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPA⟩⟩
    rw [Nat.card_eq_fintype_card (α := {A : AllR // ¬ ∀ P ∈ S, ¬ P ≤ A.1}), Fintype.card_subtype,
      Nat.card_eq_fintype_card (α := POut)]
    calc (Finset.univ.filter (fun A : AllR ↦ ¬ ∀ P ∈ S, ¬ P ≤ A.1)).card
        ≤ (Finset.univ.biUnion badSet).card := Finset.card_le_card hsub
      _ ≤ ∑ P : POut, (badSet P).card := Finset.card_biUnion_le
      _ = ∑ _ : POut, (Nat.card F) ^ (n ^ 2 - n - 2) := by
          refine Finset.sum_congr rfl fun P _ ↦ ?_
          have hPcard : (badSet P).card =
              Nat.card {A : Submodule F V // Module.finrank F A = n ∧ A ⊓ S₀ = R ∧ P.1 ≤ A} := by
            rw [← Fintype.card_coe (badSet P), ← Nat.card_eq_fintype_card]
            exact Nat.card_congr
              { toFun := fun A ↦ ⟨A.1.1, A.1.2.1, A.1.2.2, (Finset.mem_filter.mp A.2).2⟩
                invFun := fun A ↦ ⟨⟨A.1, A.2.1, A.2.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  A.2.2.2⟩⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
          rw [hPcard]
          exact natCard_avoiding_subspace_inter_point_and_mem hV hn hS₀ hRS₀ hR
            (hS P.1 P.2.1) P.2.2
      _ = Fintype.card POut * (Nat.card F) ^ (n ^ 2 - n - 2) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hgood_eq : Nat.card {A : Submodule F V //
      (Module.finrank F A = n ∧ ∀ P ∈ S, ¬ P ≤ A) ∧ A ⊓ S₀ = R} =
      Nat.card {A : AllR // ∀ P ∈ S, ¬ P ≤ A.1} :=
    Nat.card_congr
      { toFun := fun ⟨A, ⟨hAn, hAS⟩, hAR⟩ ↦ ⟨⟨A, hAn, hAR⟩, hAS⟩
        invFun := fun ⟨⟨A, hAn, hAR⟩, hAS⟩ ↦ ⟨A, ⟨hAn, hAS⟩, hAR⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  change Nat.card AllR = (Nat.card F) ^ (n ^ 2 - 1) at hAllR
  change Nat.card {A : AllR // ¬ ∀ P ∈ S, ¬ P ≤ A.1} ≤
    Nat.card {P : Submodule F V // P ∈ S ∧ ¬ P ≤ S₀} * (Nat.card F) ^ (n ^ 2 - n - 2) at hbad_le
  rw [hgood_eq, ← hAllR]
  omega

/-- Lower bound on the number of $S$-avoiding $n$-dimensional subspaces $A \le V$ meeting an
$(n+2)$-dimensional subspace $S_0 \le V$ in a point $R \le S_0$ outside $S$. -/
theorem natCard_avoiding_points_ge_of_dense_ambient {n : ℕ}
    (hV : Module.finrank F V = 2 * n + 1) (hn : 2 ≤ n) (S : Set (Submodule F V))
    (hS : ∀ P ∈ S, Module.finrank F P = 1) (S₀ : Submodule F V)
    (hS₀ : Module.finrank F S₀ = n + 2) :
    Nat.card {R : Submodule F V // Module.finrank F R = 1 ∧ R ≤ S₀ ∧ R ∉ S} *
        ((Nat.card F) ^ (n ^ 2 - 1) -
          Nat.card {P : Submodule F V // P ∈ S ∧ ¬ P ≤ S₀} *
            (Nat.card F) ^ (n ^ 2 - n - 2)) ≤
      Nat.card {A : Submodule F V //
        (Module.finrank F A = n ∧ ∀ P ∈ S, ¬ P ≤ A) ∧
          ∃ R : Submodule F V,
            (Module.finrank F R = 1 ∧ R ≤ S₀ ∧ R ∉ S) ∧ A ⊓ S₀ = R} ∧
      Nat.card {A : Submodule F V //
        (Module.finrank F A = n ∧ ∀ P ∈ S, ¬ P ≤ A) ∧
          ∃ R : Submodule F V,
            (Module.finrank F R = 1 ∧ R ≤ S₀ ∧ R ∉ S) ∧ A ⊓ S₀ = R} ≤
        Nat.card {A : Submodule F V // Module.finrank F A = n ∧ ∀ P ∈ S, ¬ P ≤ A} := by
  have : Finite V := Module.finite_of_finite F
  let T := {R : Submodule F V // Module.finrank F R = 1 ∧ R ≤ S₀ ∧ R ∉ S}
  let GoodT := {A : Submodule F V //
    (Module.finrank F A = n ∧ ∀ P ∈ S, ¬ P ≤ A) ∧
      ∃ R : Submodule F V, (Module.finrank F R = 1 ∧ R ≤ S₀ ∧ R ∉ S) ∧ A ⊓ S₀ = R}
  refine ⟨?_, ?_⟩
  · let toR : GoodT → T := fun A ↦
      ⟨A.1 ⊓ S₀, A.2.2.choose_spec.2.symm ▸ A.2.2.choose_spec.1.1, inf_le_right,
        A.2.2.choose_spec.2.symm ▸ A.2.2.choose_spec.1.2.2⟩
    cases nonempty_fintype T
    change Nat.card T * _ ≤ Nat.card GoodT
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv toR), Nat.card_sigma,
      Nat.card_eq_fintype_card (α := T), ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun R _ ↦ ?_
    have hfib : Nat.card {A : GoodT // toR A = R} =
        Nat.card {A : Submodule F V //
          (Module.finrank F A = n ∧ ∀ P ∈ S, ¬ P ≤ A) ∧ A ⊓ S₀ = R.1} :=
      Nat.card_congr
        { toFun := fun ⟨A, hAR⟩ ↦ ⟨A.1, A.2.1, congr_arg Subtype.val hAR⟩
          invFun := fun ⟨A, hA, hAR⟩ ↦ ⟨⟨A, hA, ⟨R.1, R.2, hAR⟩⟩, Subtype.ext hAR⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hfib]
    exact natCard_avoiding_inter_point_ge hV hn S hS hS₀ R.2.2.1 R.2.1 R.2.2.2
  · exact Nat.card_le_card_of_injective
      (fun (A : GoodT) ↦
        (⟨A.1, A.2.1⟩ : {A : Submodule F V // Module.finrank F A = n ∧ ∀ P ∈ S, ¬ P ≤ A}))
      (fun _ _ h ↦ Subtype.ext (congrArg (fun x : {A : Submodule F V //
        Module.finrank F A = n ∧ ∀ P ∈ S, ¬ P ≤ A} ↦ x.1) h))

/-- Exact bijection `(A, B) ↦ A` (and cardinality equality) identifying $(n, n+1)$-subspace
flags `(A, B)` whose lower component avoids $S$ and meets $S_0$ in $R$ and whose upper component
meets $S_0$ in a line $M \ge R$, with $S$-avoiding $n$-subspaces $A$ meeting $S_0$ in $R$. -/
theorem natCard_flag_inter_subspace_line_eq {n : ℕ} (S : Set (Submodule F V))
    {S₀ R M : Submodule F V} (hRM : R ≤ M) (hMS₀ : M ≤ S₀)
    (hR : Module.finrank F R = 1) (hM : Module.finrank F M = 2) :
    Function.Bijective
        (fun f : {f : Submodule.SubspaceFlag F V n (n + 1) //
            (∀ P ∈ S, ¬ P ≤ f.lower) ∧ f.lower ⊓ S₀ = R ∧ f.upper ⊓ S₀ = M} ↦
          (⟨f.1.lower, ⟨f.1.finrank_lower, f.2.1⟩, f.2.2.1⟩ :
            {A : Submodule F V //
              (Module.finrank F A = n ∧ ∀ P ∈ S, ¬ P ≤ A) ∧ A ⊓ S₀ = R})) ∧
      Nat.card {f : Submodule.SubspaceFlag F V n (n + 1) //
          (∀ P ∈ S, ¬ P ≤ f.lower) ∧ f.lower ⊓ S₀ = R ∧ f.upper ⊓ S₀ = M} =
        Nat.card {A : Submodule F V //
          (Module.finrank F A = n ∧ ∀ P ∈ S, ¬ P ≤ A) ∧ A ⊓ S₀ = R} := by
  have : Finite V := Module.finite_of_finite F
  let L := {f : Submodule.SubspaceFlag F V n (n + 1) //
    (∀ P ∈ S, ¬ P ≤ f.lower) ∧ f.lower ⊓ S₀ = R ∧ f.upper ⊓ S₀ = M}
  let Rhs := {A : Submodule F V //
    (Module.finrank F A = n ∧ ∀ P ∈ S, ¬ P ≤ A) ∧ A ⊓ S₀ = R}
  let e : L ≃ Rhs :=
    { toFun := fun f ↦ ⟨f.1.lower, ⟨f.1.finrank_lower, f.2.1⟩, f.2.2.1⟩
      invFun := fun A ↦
        have hAM_inf : A.1 ⊓ M = R :=
          le_antisymm ((inf_le_inf_left A.1 hMS₀).trans_eq A.2.2)
            (le_inf (A.2.2.symm.le.trans inf_le_left) hRM)
        ⟨{ lower := A.1
           upper := A.1 ⊔ M
           finrank_lower := A.2.1.1
           finrank_upper := finrank_sup_eq_of_inf_eq A.2.1.1 hM (by rw [hAM_inf, hR])
           lower_le_upper := le_sup_left },
          A.2.1.2, A.2.2,
          by dsimp only; rw [sup_comm, sup_inf_assoc_of_le A.1 hMS₀, A.2.2, sup_eq_left.mpr hRM]⟩
      left_inv := fun f ↦ Subtype.ext <| Submodule.SubspaceFlag.ext rfl <| by
        have hle : f.1.lower ⊔ M ≤ f.1.upper :=
          sup_le f.1.lower_le_upper (f.2.2.2.symm.le.trans inf_le_left)
        have hAM_inf : f.1.lower ⊓ M = R :=
          le_antisymm ((inf_le_inf_left f.1.lower hMS₀).trans_eq f.2.2.1)
            (le_inf (f.2.2.1.symm.le.trans inf_le_left) hRM)
        have hdim := finrank_sup_eq_of_inf_eq f.1.finrank_lower hM (by rw [hAM_inf, hR])
        exact Submodule.eq_of_le_of_finrank_eq hle (hdim.trans f.1.finrank_upper.symm)
      right_inv := fun _ ↦ rfl }
  cases nonempty_fintype L
  cases nonempty_fintype Rhs
  exact ⟨e.bijective, by rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_congr e]⟩

/-- Lower bound on $(n, n+1)$-subspace flags `(A, B)` whose lower component avoids $S$ and meets
$S_0$ in $R \notin S$ and whose upper component meets $S_0$ in a prescribed line $M \ge R$. -/
theorem natCard_flag_inter_subspace_line_ge {n : ℕ} (hV : Module.finrank F V = 2 * n + 1)
    (hn : 2 ≤ n) (S : Set (Submodule F V)) (hS : ∀ P ∈ S, Module.finrank F P = 1)
    {S₀ R M : Submodule F V} (hS₀ : Module.finrank F S₀ = n + 2)
    (hRM : R ≤ M) (hMS₀ : M ≤ S₀) (hR : Module.finrank F R = 1) (hM : Module.finrank F M = 2)
    (hRS : R ∉ S) :
    (Nat.card F) ^ (n ^ 2 - 1) -
        Nat.card {P : Submodule F V // P ∈ S ∧ ¬ P ≤ S₀} *
          (Nat.card F) ^ (n ^ 2 - n - 2) ≤
      Nat.card {f : Submodule.SubspaceFlag F V n (n + 1) //
        (∀ P ∈ S, ¬ P ≤ f.lower) ∧ f.lower ⊓ S₀ = R ∧ f.upper ⊓ S₀ = M} := by
  rw [(natCard_flag_inter_subspace_line_eq S hRM hMS₀ hR hM).2]
  exact natCard_avoiding_inter_point_ge hV hn S hS hS₀ (hRM.trans hMS₀) hR hRS

end AvoidingRelativeToAmbient

end PaperLib.ProjectiveFlag

end
