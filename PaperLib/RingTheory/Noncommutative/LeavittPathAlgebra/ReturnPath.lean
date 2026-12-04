module

public import PaperLib.RingTheory.Noncommutative.LeavittPathAlgebra.LocalUnits
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.TFAE

/-!
# Return Paths, Unique Closed-Path Factorization, and Condition (L) Equivalences

This module develops the combinatorial and Cuntz–Krieger contraction structure of closed paths and
closed simple paths (`Quiver.Path.IsReturnPath`, denoted $CSP(v)$ in the Leavitt path algebra
literature) over arbitrary quivers and non-unital Cuntz–Krieger families:

1. **Non-unital Cuntz–Krieger path contraction calculus (`namespace PaperLib.Quiver`)**:
   functoriality (`nuRealPath_comp`, `nuGhostPath_comp`), prefix contractions
   (`nuRealPath_comp_mul_nuGhostPath`, `nuRealPath_mul_nuGhostPath_comp`), and vanishing of
   incomparable prefix pairs (`nuRealPath_mul_nuGhostPath_eq_zero_of_not_isPrefix`), together with
   their specializations to `PaperLib.Quiver.NonUnitalLeavittPathAlgebra`.
2. **Prefix-freeness and orthogonality of return paths (`namespace PaperLib.Quiver`)**:
   distinct return paths at `v` are mutually prefix-incomparable (`eq_of_isReturnPath_of_isPrefix`),
   yielding the return-path orthogonality identity
   `nuRealPath p s μ * nuGhostPath p t ν = if μ = ν then p v else 0`
   (`nuRealPath_mul_nuGhostPath_of_isReturnPath`, `realPath_mul_ghostPath_of_isReturnPath`).
3. **Unique factorization into return paths and return degree
   (`namespace PaperLib.Quiver.Path`)**:
   `concatList`, existence and uniqueness of the factorization of any closed path `p : Path v v`
   into a list of return paths (`existsUnique_isReturnPath_concatList`), `returnFactors`, and
   `returnDegree` (`returnDegree_nil`, `returnDegree_pos_iff`, `returnDegree_eq_one_iff`,
   `returnDegree_comp`, `returnDegree_le_length`), together with concrete witnesses on
   `CompleteTwoQuiver` separating `IsCycle`, `IsReturnPath`, and positive-length closed paths.
4. **Four-way equivalence of Condition (L) and exitless cycle rigidity
   (`namespace PaperLib.Quiver`)**:
   embedded cycle extraction (`exists_subpath_isCycle_of_length_pos`), comparability of paths along
   an exitless path (`isPrefix_or_isPrefix_of_not_hasExit`), the four-way equivalence of
   `EveryCycleHasExit V` (`everyCycleHasExit_tfae` and explicit pairwise biconditionals), and
   structural rigidity of exitless cycles (`eq_of_isReturnPath_of_isCycle_not_hasExit`,
   `eq_loopPow_of_isCycle_not_hasExit`, `ghostPath_mul_realPath_eq_vertex_of_not_hasExit`).
   All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.Quiver.IsNonUnitalCuntzKriegerFamily.nuRealPath_comp_mul_nuGhostPath`,
  `PaperLib.Quiver.IsNonUnitalCuntzKriegerFamily.nuRealPath_mul_nuGhostPath_comp`,
  `IsNonUnitalCuntzKriegerFamily.nuRealPath_mul_nuGhostPath_eq_zero_of_not_isPrefix`,
  and `PaperLib.Quiver.IsNonUnitalCuntzKriegerFamily.nuRealPath_mul_nuGhostPath_of_isReturnPath`.
* `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.realPath_mul_ghostPath_of_isReturnPath`.
* `PaperLib.Quiver.Path.eq_of_isReturnPath_of_isPrefix`, `PaperLib.Quiver.Path.concatList`,
  `PaperLib.Quiver.Path.existsUnique_isReturnPath_concatList`,
  `PaperLib.Quiver.Path.returnFactors`, `PaperLib.Quiver.Path.returnDegree`,
  `PaperLib.Quiver.Path.returnDegree_comp`, `PaperLib.Quiver.exists_isReturnPath_and_not_isCycle`,
  `PaperLib.Quiver.exists_closedPath_pos_and_not_isReturnPath`.
* `PaperLib.Quiver.Path.exists_subpath_isCycle_of_length_pos`,
  `PaperLib.Quiver.Path.isPrefix_or_isPrefix_of_not_hasExit`,
  `PaperLib.Quiver.everyCycleHasExit_iff_forall_closedPath_hasExit`,
  `PaperLib.Quiver.everyCycleHasExit_iff_forall_isReturnPath_hasExit`,
  `PaperLib.Quiver.everyCycleHasExit_iff_forall_nonempty_isReturnPath_exists_hasExit`,
  `PaperLib.Quiver.everyCycleHasExit_tfae`,
  `PaperLib.Quiver.Path.eq_loopPow_of_isCycle_not_hasExit`,
  `PaperLib.Quiver.NonUnitalLeavittPathAlgebra.ghostPath_mul_realPath_eq_vertex_of_not_hasExit`.

## References

* Gene D. Abrams and Gonzalo Aranda Pino, *The Leavitt path algebras of arbitrary graphs* (2008).
* Gene D. Abrams, Pere Ara, and Mercedes Siles Molina, *Leavitt Path Algebras*, Springer-Verlag,
  London (2017), doi:10.1007/978-1-4471-7344-1.
-/

public section

universe u v w

namespace PaperLib.Quiver

open _root_.Quiver

/-! ### 1. Non-unital Cuntz–Krieger path contraction calculus -/

section NonUnitalContraction

variable {V : Type u} [_root_.Quiver.{v} V] {A : Type w} [NonUnitalSemiring A]
  {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}

/-- Single-arrow real path evaluation `nuRealPath p s e.toPath = s e`. -/
theorem IsNonUnitalCuntzKriegerFamily.nuRealPath_toPath
    (hF : IsNonUnitalCuntzKriegerFamily p s t) {u v : V} (e : u ⟶ v) :
    nuRealPath p s e.toPath = s e :=
  (hF.2.2.1 e).2.1

/-- Single-arrow ghost path evaluation `nuGhostPath p t e.toPath = t e`. -/
theorem IsNonUnitalCuntzKriegerFamily.nuGhostPath_toPath
    (hF : IsNonUnitalCuntzKriegerFamily p s t) {u v : V} (e : u ⟶ v) :
    nuGhostPath p t e.toPath = t e :=
  (hF.2.2.1 e).2.2.1

/-- Contravariant concatenation law `σ(α₁.comp α₂) = σ(α₂) * σ(α₁)` for `nuRealPath`. -/
theorem IsNonUnitalCuntzKriegerFamily.nuRealPath_comp
    (hF : IsNonUnitalCuntzKriegerFamily p s t) {u x w : V} (α₁ : Path u x) (α₂ : Path x w) :
    nuRealPath p s (α₁.comp α₂) = nuRealPath p s α₂ * nuRealPath p s α₁ := by
  induction α₂ with
  | nil => rw [Path.comp_nil, nuRealPath_nil, hF.vertex_mul_nuRealPath]
  | cons α₂' e ih => rw [Path.comp_cons, nuRealPath_cons, nuRealPath_cons, ih, mul_assoc]

/-- Covariant concatenation law `τ(α₁.comp α₂) = τ(α₁) * τ(α₂)` for `nuGhostPath`. -/
theorem IsNonUnitalCuntzKriegerFamily.nuGhostPath_comp
    (hF : IsNonUnitalCuntzKriegerFamily p s t) {u x w : V} (α₁ : Path u x) (α₂ : Path x w) :
    nuGhostPath p t (α₁.comp α₂) = nuGhostPath p t α₁ * nuGhostPath p t α₂ := by
  induction α₂ with
  | nil => rw [Path.comp_nil, nuGhostPath_nil, hF.nuGhostPath_mul_vertex]
  | cons α₂' e ih => rw [Path.comp_cons, nuGhostPath_cons, nuGhostPath_cons, ih, mul_assoc]

/-- Paths with distinct sources satisfy `nuRealPath p s α * nuGhostPath p t β = 0`. -/
theorem IsNonUnitalCuntzKriegerFamily.nuRealPath_mul_nuGhostPath_of_source_ne
    (hF : IsNonUnitalCuntzKriegerFamily p s t) {u₁ w₁ u₂ w₂ : V}
    (α : Path u₁ w₁) (β : Path u₂ w₂) (h : u₁ ≠ u₂) :
    nuRealPath p s α * nuGhostPath p t β = 0 := by
  calc nuRealPath p s α * nuGhostPath p t β
    _ = (nuRealPath p s α * p u₁) * (p u₂ * nuGhostPath p t β) := by
      rw [hF.nuRealPath_mul_vertex, hF.vertex_mul_nuGhostPath]
    _ = nuRealPath p s α * (p u₁ * p u₂) * nuGhostPath p t β := by simp only [mul_assoc]
    _ = 0 := by rw [hF.2.1 h, mul_zero, zero_mul]

/-- **First non-unital Cuntz–Krieger contraction identity**: `σ(β.comp γ) * τ(β) = σ(γ)`. -/
theorem IsNonUnitalCuntzKriegerFamily.nuRealPath_comp_mul_nuGhostPath
    (hF : IsNonUnitalCuntzKriegerFamily p s t) {u w₂ w₁ : V} (β : Path u w₂) (γ : Path w₂ w₁) :
    nuRealPath p s (β.comp γ) * nuGhostPath p t β = nuRealPath p s γ := by
  induction β with
  | nil => rw [Path.nil_comp, nuGhostPath_nil, hF.nuRealPath_mul_vertex]
  | @cons x y β' e ih =>
    have hcomp : (β'.cons e).comp γ = β'.comp (e.toPath.comp γ) := by
      rw [← Path.comp_toPath_eq_cons, Path.comp_assoc]
    calc nuRealPath p s ((β'.cons e).comp γ) * nuGhostPath p t (β'.cons e)
      _ = (nuRealPath p s (β'.comp (e.toPath.comp γ)) * nuGhostPath p t β') * t e := by
        rw [hcomp, nuGhostPath_cons, mul_assoc]
      _ = nuRealPath p s γ * (s e * t e) := by
        rw [ih (e.toPath.comp γ), hF.nuRealPath_comp, hF.nuRealPath_toPath, mul_assoc]
      _ = nuRealPath p s γ := by rw [hF.2.2.2.1 e, hF.nuRealPath_mul_vertex]

/-- **Second non-unital Cuntz–Krieger contraction identity**: `σ(α) * τ(α.comp δ) = τ(δ)`. -/
theorem IsNonUnitalCuntzKriegerFamily.nuRealPath_mul_nuGhostPath_comp
    (hF : IsNonUnitalCuntzKriegerFamily p s t) {u w₁ w₂ : V} (α : Path u w₁) (δ : Path w₁ w₂) :
    nuRealPath p s α * nuGhostPath p t (α.comp δ) = nuGhostPath p t δ := by
  rw [hF.nuGhostPath_comp, ← mul_assoc, hF.nuRealPath_mul_nuGhostPath_self,
    hF.vertex_mul_nuGhostPath]

private theorem nuRealPath_mul_nuGhostPath_eq_zero_aux
    (hF : IsNonUnitalCuntzKriegerFamily p s t) :
    ∀ (n : ℕ) {u w₁ w₂ : V} (α : Path u w₁) (β : Path u w₂),
      α.length = n →
      ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨u, w₁, α⟩ ⟨u, w₂, β⟩ →
      ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨u, w₂, β⟩ ⟨u, w₁, α⟩ →
      nuRealPath p s α * nuGhostPath p t β = 0
  | n, u, w₁, w₂, α, β, hlen, hαβ, hβα => by
    cases hα : TauCeti.pathFirstArrowEquiv u w₁ α with
    | inl h =>
      obtain ⟨rfl⟩ := h
      have hnil : α = .nil := by
        simpa [hα] using ((TauCeti.pathFirstArrowEquiv u u).symm_apply_apply α).symm
      subst hnil
      exact absurd (totalPath_isPrefix_mk_iff.mpr ⟨β, (Path.nil_comp β).symm⟩) hαβ
    | inr yα =>
      obtain ⟨x₁, e, α'⟩ := yα
      have hα_eq : α = e.toPath.comp α' := by
        simpa [hα] using ((TauCeti.pathFirstArrowEquiv u w₁).symm_apply_apply α).symm
      cases hβ : TauCeti.pathFirstArrowEquiv u w₂ β with
      | inl h =>
        obtain ⟨rfl⟩ := h
        have hnil : β = .nil := by
          simpa [hβ] using ((TauCeti.pathFirstArrowEquiv u u).symm_apply_apply β).symm
        subst hnil
        exact absurd (totalPath_isPrefix_mk_iff.mpr ⟨α, (Path.nil_comp α).symm⟩) hβα
      | inr yβ =>
        obtain ⟨x₂, f, β'⟩ := yβ
        have hβ_eq : β = f.toPath.comp β' := by
          simpa [hβ] using ((TauCeti.pathFirstArrowEquiv u w₂).symm_apply_apply β).symm
        have hn : n = α'.length + 1 := by
          rw [← hlen, hα_eq, Path.length_comp, Path.length_toPath]; omega
        subst hn
        rw [hα_eq, hβ_eq, hF.nuRealPath_comp, hF.nuGhostPath_comp, hF.nuRealPath_toPath,
          hF.nuGhostPath_toPath]
        classical
        by_cases hstar : (⟨x₁, e⟩ : Star u) = ⟨x₂, f⟩
        · obtain ⟨rfl, he⟩ := Sigma.mk.inj hstar
          obtain rfl := eq_of_heq he
          have hmid : (nuRealPath p s α' * s e) * (t e * nuGhostPath p t β') =
              nuRealPath p s α' * nuGhostPath p t β' := by
            calc (nuRealPath p s α' * s e) * (t e * nuGhostPath p t β')
              _ = (nuRealPath p s α' * (s e * t e)) * nuGhostPath p t β' := by simp only [mul_assoc]
              _ = nuRealPath p s α' * nuGhostPath p t β' := by
                rw [hF.2.2.2.1 e, hF.nuRealPath_mul_vertex]
          rw [hmid]
          refine nuRealPath_mul_nuGhostPath_eq_zero_aux hF α'.length α' β' rfl ?_ ?_
          · intro h1
            obtain ⟨δ, rfl⟩ := totalPath_isPrefix_mk_iff.mp h1
            exact hαβ (totalPath_isPrefix_mk_iff.mpr ⟨δ, by rw [hα_eq, hβ_eq, Path.comp_assoc]⟩)
          · intro h2
            obtain ⟨γ, rfl⟩ := totalPath_isPrefix_mk_iff.mp h2
            exact hβα (totalPath_isPrefix_mk_iff.mpr ⟨γ, by rw [hα_eq, hβ_eq, Path.comp_assoc]⟩)
        · calc (nuRealPath p s α' * s e) * (t f * nuGhostPath p t β')
            _ = nuRealPath p s α' * (s e * t f) * nuGhostPath p t β' := by simp only [mul_assoc]
            _ = 0 := by rw [hF.2.2.2.2.1 e f hstar, mul_zero, zero_mul]

/-- **Third non-unital Cuntz–Krieger contraction identity**: if neither `⟨u, w₁, α⟩` nor
`⟨u, w₂, β⟩` is a prefix of the other in `TotalPath V`, then `σ(α) * τ(β) = 0`. -/
theorem IsNonUnitalCuntzKriegerFamily.nuRealPath_mul_nuGhostPath_eq_zero_of_not_isPrefix
    (hF : IsNonUnitalCuntzKriegerFamily p s t) {u w₁ w₂ : V} (α : Path u w₁) (β : Path u w₂)
    (hαβ : ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨u, w₁, α⟩ ⟨u, w₂, β⟩)
    (hβα : ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨u, w₂, β⟩ ⟨u, w₁, α⟩) :
    nuRealPath p s α * nuGhostPath p t β = 0 :=
  nuRealPath_mul_nuGhostPath_eq_zero_aux hF α.length α β rfl hαβ hβα

end NonUnitalContraction

namespace NonUnitalLeavittPathAlgebra

section PathIdentities

variable (k : Type w) [CommRing k] {V : Type u} [_root_.Quiver.{v} V]

/-- `realPath` on `e.toPath` equals `arrow k e`. -/
@[simp] theorem realPath_toPath {u v : V} (e : u ⟶ v) : realPath k e.toPath = arrow k e :=
  (isNonUnitalCuntzKriegerFamily_universal k V).nuRealPath_toPath e

/-- `ghostPath` on `e.toPath` equals `ghostArrow k e`. -/
@[simp] theorem ghostPath_toPath {u v : V} (e : u ⟶ v) : ghostPath k e.toPath = ghostArrow k e :=
  (isNonUnitalCuntzKriegerFamily_universal k V).nuGhostPath_toPath e

/-- Left target absorption `vertex k w * realPath k α = realPath k α`. -/
@[simp] theorem vertex_mul_realPath {u w : V} (α : Path u w) :
    vertex k w * realPath k α = realPath k α :=
  (isNonUnitalCuntzKriegerFamily_universal k V).vertex_mul_nuRealPath α

/-- Right source absorption `realPath k α * vertex k u = realPath k α`. -/
@[simp] theorem realPath_mul_vertex {u w : V} (α : Path u w) :
    realPath k α * vertex k u = realPath k α :=
  (isNonUnitalCuntzKriegerFamily_universal k V).nuRealPath_mul_vertex α

/-- Left source absorption `vertex k u * ghostPath k α = ghostPath k α`. -/
@[simp] theorem vertex_mul_ghostPath {u w : V} (α : Path u w) :
    vertex k u * ghostPath k α = ghostPath k α :=
  (isNonUnitalCuntzKriegerFamily_universal k V).vertex_mul_nuGhostPath α

/-- Right target absorption `ghostPath k α * vertex k w = ghostPath k α`. -/
@[simp] theorem ghostPath_mul_vertex {u w : V} (α : Path u w) :
    ghostPath k α * vertex k w = ghostPath k α :=
  (isNonUnitalCuntzKriegerFamily_universal k V).nuGhostPath_mul_vertex α

/-- Contravariant concatenation `realPath k (α₁.comp α₂) = realPath k α₂ * realPath k α₁`. -/
theorem realPath_comp {u x w : V} (α₁ : Path u x) (α₂ : Path x w) :
    realPath k (α₁.comp α₂) = realPath k α₂ * realPath k α₁ :=
  (isNonUnitalCuntzKriegerFamily_universal k V).nuRealPath_comp α₁ α₂

/-- Covariant concatenation `ghostPath k (α₁.comp α₂) = ghostPath k α₁ * ghostPath k α₂`. -/
theorem ghostPath_comp {u x w : V} (α₁ : Path u x) (α₂ : Path x w) :
    ghostPath k (α₁.comp α₂) = ghostPath k α₁ * ghostPath k α₂ :=
  (isNonUnitalCuntzKriegerFamily_universal k V).nuGhostPath_comp α₁ α₂

/-- `realPath k α * ghostPath k β = 0` when `α` and `β` have distinct source vertices. -/
theorem realPath_mul_ghostPath_of_source_ne {u₁ w₁ u₂ w₂ : V}
    (α : Path u₁ w₁) (β : Path u₂ w₂) (h : u₁ ≠ u₂) :
    realPath k α * ghostPath k β = 0 :=
  (isNonUnitalCuntzKriegerFamily_universal k V).nuRealPath_mul_nuGhostPath_of_source_ne α β h

/-- Contraction `realPath k (β.comp γ) * ghostPath k β = realPath k γ`. -/
theorem realPath_comp_mul_ghostPath {u w₂ w₁ : V} (β : Path u w₂) (γ : Path w₂ w₁) :
    realPath k (β.comp γ) * ghostPath k β = realPath k γ :=
  (isNonUnitalCuntzKriegerFamily_universal k V).nuRealPath_comp_mul_nuGhostPath β γ

/-- Contraction `realPath k α * ghostPath k (α.comp δ) = ghostPath k δ`. -/
theorem realPath_mul_ghostPath_comp {u w₁ w₂ : V} (α : Path u w₁) (δ : Path w₁ w₂) :
    realPath k α * ghostPath k (α.comp δ) = ghostPath k δ :=
  (isNonUnitalCuntzKriegerFamily_universal k V).nuRealPath_mul_nuGhostPath_comp α δ

/-- Vanishing `realPath k α * ghostPath k β = 0` for prefix-incomparable common-source paths. -/
theorem realPath_mul_ghostPath_eq_zero_of_not_isPrefix {u w₁ w₂ : V}
    (α : Path u w₁) (β : Path u w₂)
    (hαβ : ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨u, w₁, α⟩ ⟨u, w₂, β⟩)
    (hβα : ¬ TauCeti.Quiver.TotalPath.IsPrefix ⟨u, w₂, β⟩ ⟨u, w₁, α⟩) :
    realPath k α * ghostPath k β = 0 :=
  (isNonUnitalCuntzKriegerFamily_universal k V).nuRealPath_mul_nuGhostPath_eq_zero_of_not_isPrefix
    α β hαβ hβα

end PathIdentities

end NonUnitalLeavittPathAlgebra

/-! ### 2. Prefix-freeness and orthogonality of return paths (`CSP(v)`) -/

namespace Path

open _root_.Quiver.Path

section ReturnPathPrefix

variable {V : Type u} [_root_.Quiver.{v} V]

/-- **Prefix-freeness of return paths**: if `μ, ν : Path v v` are both return paths at `v` and
`μ` is a prefix of `ν` (`ν = μ.comp δ`), then `δ = .nil`. -/
theorem eq_of_isReturnPath_of_comp {v : V} {μ δ : Path v v}
    (hμ : μ.IsReturnPath) (hν : (μ.comp δ).IsReturnPath) : δ = .nil := by
  by_contra hδ
  have hδ_pos : 0 < δ.length := Nat.pos_of_ne_zero fun h0 ↦ hδ ((length_eq_zero_iff δ).mp h0)
  have hμ_pos : 0 < μ.length := hμ.length_pos
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hμ_pos)
  have hk_lt_dl : k < (μ.comp δ).vertices.tail.dropLast.length := by
    simp only [List.length_dropLast, List.length_tail, vertices_length, length_comp, hk]; omega
  have hk_lt_tl : k < (μ.comp δ).vertices.tail.length := by
    simp only [List.length_tail, vertices_length, length_comp, hk]; omega
  have hk_lt_v : μ.length < (μ.comp δ).vertices.length := by
    simp only [vertices_length, length_comp]; omega
  have hget : (μ.comp δ).vertices.tail.dropLast[k] = v := by
    rw [List.getElem_dropLast hk_lt_dl, List.getElem_tail hk_lt_tl]
    have hidx : k + 1 = μ.length := hk.symm
    simp only [hidx]
    exact vertices_comp_get_length_eq μ δ hk_lt_v
  have hmem := List.getElem_mem hk_lt_dl
  rw [hget] at hmem
  exact hν.2 hmem

/-- Two return paths `μ, ν : Path v v` with `⟨v, v, μ⟩.IsPrefix ⟨v, v, ν⟩` must be equal. -/
theorem eq_of_isReturnPath_of_isPrefix {v : V} {μ ν : Path v v}
    (hμ : μ.IsReturnPath) (hν : ν.IsReturnPath)
    (hpref : TauCeti.Quiver.TotalPath.IsPrefix ⟨v, v, μ⟩ ⟨v, v, ν⟩) : μ = ν := by
  obtain ⟨δ, rfl⟩ := totalPath_isPrefix_mk_iff.mp hpref
  rw [eq_of_isReturnPath_of_comp hμ hν, Path.comp_nil]

end ReturnPathPrefix

end Path

section ReturnPathOrthogonality

variable {V : Type u} [_root_.Quiver.{v} V] {A : Type w} [NonUnitalSemiring A]

/-- **Return-path orthogonality** in any non-unital Cuntz–Krieger family: for any two return paths
`μ, ν : Path v v` at `v`, `σ(μ) * τ(ν) = p v` if `μ = ν` and `0` otherwise. -/
theorem IsNonUnitalCuntzKriegerFamily.nuRealPath_mul_nuGhostPath_of_isReturnPath
    {p : V → A} {s t : ∀ ⦃u v : V⦄, (u ⟶ v) → A}
    (hF : IsNonUnitalCuntzKriegerFamily p s t) {v : V} {μ ν : Path v v}
    (hμ : μ.IsReturnPath) (hν : ν.IsReturnPath) [Decidable (μ = ν)] :
    nuRealPath p s μ * nuGhostPath p t ν = if μ = ν then p v else 0 := by
  split_ifs with h
  · subst h; exact hF.nuRealPath_mul_nuGhostPath_self μ
  · refine hF.nuRealPath_mul_nuGhostPath_eq_zero_of_not_isPrefix μ ν ?_ ?_
    · exact fun hp ↦ h (Path.eq_of_isReturnPath_of_isPrefix hμ hν hp)
    · exact fun hp ↦ h (Path.eq_of_isReturnPath_of_isPrefix hν hμ hp).symm

/-- **Return-path orthogonality** in `NonUnitalLeavittPathAlgebra k V`: for return paths
`μ, ν : Path v v`, `realPath k μ * ghostPath k ν = if μ = ν then vertex k v else 0`. -/
theorem NonUnitalLeavittPathAlgebra.realPath_mul_ghostPath_of_isReturnPath
    (k : Type w) [CommRing k] {v : V} {μ ν : Path v v}
    (hμ : μ.IsReturnPath) (hν : ν.IsReturnPath) [Decidable (μ = ν)] :
    NonUnitalLeavittPathAlgebra.realPath k μ * NonUnitalLeavittPathAlgebra.ghostPath k ν =
      if μ = ν then NonUnitalLeavittPathAlgebra.vertex k v else 0 :=
  (NonUnitalLeavittPathAlgebra.isNonUnitalCuntzKriegerFamily_universal k
    V).nuRealPath_mul_nuGhostPath_of_isReturnPath hμ hν

end ReturnPathOrthogonality

/-! ### 3. Unique factorization of closed paths into return paths and return degree -/

namespace Path

open _root_.Quiver.Path

section ReturnFactorization

variable {V : Type u} [_root_.Quiver.{v} V]

/-- Ordered left-to-right concatenation of a list of closed paths at `v`. -/
@[expose] def concatList {v : V} : List (Path v v) → Path v v
  | [] => .nil
  | μ :: L => μ.comp (concatList L)

/-- `concatList` of the empty list is `Path.nil`. -/
@[simp] theorem concatList_nil (v : V) : concatList ([] : List (Path v v)) = .nil := rfl

/-- `concatList` of `μ :: L` is `μ.comp (concatList L)`. -/
@[simp] theorem concatList_cons {v : V} (μ : Path v v) (L : List (Path v v)) :
    concatList (μ :: L) = μ.comp (concatList L) := rfl

/-- `concatList` of a singleton `[μ]` is `μ`. -/
@[simp] theorem concatList_singleton {v : V} (μ : Path v v) : concatList [μ] = μ :=
  Path.comp_nil μ

/-- `concatList` distributes over list append via `Path.comp`. -/
@[simp] theorem concatList_append {v : V} (L₁ L₂ : List (Path v v)) :
    concatList (L₁ ++ L₂) = (concatList L₁).comp (concatList L₂) := by
  induction L₁ with
  | nil => rw [List.nil_append, concatList_nil, Path.nil_comp]
  | cons μ L₁' ih => rw [List.cons_append, concatList_cons, concatList_cons, ih, Path.comp_assoc]

/-- Length of `concatList L` is the sum of the lengths of its factors. -/
@[simp] theorem length_concatList {v : V} (L : List (Path v v)) :
    (concatList L).length = (L.map Path.length).sum := by
  induction L with
  | nil => rfl
  | cons μ L' ih => simp [ih]

/-- `concatList (List.replicate n μ)` equals `μ.loopPow n`. -/
theorem concatList_replicate {v : V} (n : ℕ) (μ : Path v v) :
    concatList (List.replicate n μ) = μ.loopPow n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', concatList_append, ih, concatList_singleton, loopPow_succ]

/-- Left cancellation of `Path.comp` via `toTotalList_injective`. -/
theorem comp_left_cancel {a b c : V} {p : Path a b} {q₁ q₂ : Path b c}
    (h : p.comp q₁ = p.comp q₂) : q₁ = q₂ := by
  apply toTotalList_injective b c
  have hlist := congrArg toTotalList h
  rw [toTotalList_comp, toTotalList_comp] at hlist
  exact List.append_cancel_left hlist

private theorem eq_of_isReturnPath_comp_eq {v : V} {μ₁ μ₂ q₁ q₂ : Path v v}
    (hμ₁ : μ₁.IsReturnPath) (hμ₂ : μ₂.IsReturnPath) (h : μ₁.comp q₁ = μ₂.comp q₂) :
    μ₁ = μ₂ ∧ q₁ = q₂ := by
  have hμ_eq : μ₁ = μ₂ := by
    by_cases hle : μ₁.length ≤ μ₂.length
    · obtain ⟨r₁, hr₁⟩ := levi h hle
      exact eq_of_isReturnPath_of_isPrefix hμ₁ hμ₂ (totalPath_isPrefix_mk_iff.mpr ⟨r₁, hr₁.1.1⟩)
    · obtain ⟨r₁, hr₁⟩ := levi h.symm (Nat.le_of_not_ge hle)
      exact (eq_of_isReturnPath_of_isPrefix hμ₂ hμ₁
        (totalPath_isPrefix_mk_iff.mpr ⟨r₁, hr₁.1.1⟩)).symm
  subst hμ_eq
  exact ⟨rfl, comp_left_cancel h⟩

/-- **Unique factorization of closed paths into return paths**: every closed path `p : Path v v`
admits a unique list `L : List (Path v v)` of return paths (`∀ μ ∈ L, μ.IsReturnPath`) whose
concatenation `concatList L` equals `p` (with `L = []` iff `p = .nil`). -/
theorem existsUnique_isReturnPath_concatList {v : V} (p : Path v v) :
    ∃! L : List (Path v v), (∀ μ ∈ L, μ.IsReturnPath) ∧ concatList L = p := by
  suffices ∀ (n : ℕ) (p : Path v v), p.length = n →
      ∃! L : List (Path v v), (∀ μ ∈ L, μ.IsReturnPath) ∧ concatList L = p from
    this p.length p rfl
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro p hlen
  by_cases hp0 : p.length = 0
  · have hp_nil : p = .nil := (length_eq_zero_iff p).mp hp0
    subst hp_nil
    refine ⟨[], ⟨fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩, fun L ⟨hL, hcat⟩ ↦ ?_⟩
    cases L with
    | nil => rfl
    | cons μ L' =>
      have hpos := (hL μ List.mem_cons_self).length_pos
      have hc := congrArg Path.length hcat
      simp only [concatList_cons, length_comp, length_nil] at hc; omega
  · have hpos : 0 < p.length := Nat.pos_of_ne_zero hp0
    obtain ⟨μ, q, hp_eq, hμ⟩ := exists_isReturnPath_of_length_pos hpos
    have hq_lt : q.length < n := by
      have hc := congrArg Path.length hp_eq
      rw [length_comp] at hc; have := hμ.length_pos; omega
    obtain ⟨Lq, ⟨hLq_ret, hLq_cat⟩, hLq_uniq⟩ := ih q.length hq_lt q rfl
    refine ⟨μ :: Lq, ⟨?_, ?_⟩, fun L ⟨hL_ret, hL_cat⟩ ↦ ?_⟩
    · intro ν hν
      rcases List.mem_cons.mp hν with rfl | hmem
      · exact hμ
      · exact hLq_ret ν hmem
    · rw [concatList_cons, hLq_cat, hp_eq]
    · cases L with
      | nil =>
        rw [concatList_nil] at hL_cat
        exact absurd (hL_cat ▸ rfl) hp0
      | cons μ' L' =>
        have hμ' : μ'.IsReturnPath := hL_ret μ' List.mem_cons_self
        rw [concatList_cons] at hL_cat
        obtain ⟨rfl, hq_eq⟩ := eq_of_isReturnPath_comp_eq hμ' hμ (hL_cat.trans hp_eq)
        congr 1
        exact hLq_uniq L' ⟨fun ν hν ↦ hL_ret ν (List.mem_cons_of_mem _ hν), hq_eq⟩

/-- For a positive-length closed path `p : Path v v`, there exists a unique nonempty list `L` of
return paths at `v` with `concatList L = p`. -/
theorem existsUnique_nonempty_isReturnPath_concatList {v : V} {p : Path v v} (hp : 0 < p.length) :
    ∃! L : List (Path v v), L ≠ [] ∧ (∀ μ ∈ L, μ.IsReturnPath) ∧ concatList L = p := by
  obtain ⟨L, ⟨hret, hcat⟩, huniq⟩ := existsUnique_isReturnPath_concatList p
  have hne : L ≠ [] := by
    rintro rfl; rw [concatList_nil] at hcat; subst hcat; simp at hp
  exact ⟨L, ⟨hne, hret, hcat⟩, fun L' ⟨_, hret', hcat'⟩ ↦ huniq L' ⟨hret', hcat'⟩⟩

/-- Canonical list of return-path factors `[c₁, …, cₘ]` of a closed path `p : Path v v`. -/
noncomputable def returnFactors {v : V} (p : Path v v) : List (Path v v) :=
  Classical.choose (existsUnique_isReturnPath_concatList p)

/-- Every element of `p.returnFactors` is a return path at `v`. -/
theorem isReturnPath_of_mem_returnFactors {v : V} (p : Path v v) {μ : Path v v}
    (hμ : μ ∈ returnFactors p) : μ.IsReturnPath :=
  (Classical.choose_spec (existsUnique_isReturnPath_concatList p)).1.1 μ hμ

/-- Concatenating `p.returnFactors` recovers `p`. -/
@[simp] theorem concatList_returnFactors {v : V} (p : Path v v) :
    concatList (returnFactors p) = p :=
  (Classical.choose_spec (existsUnique_isReturnPath_concatList p)).1.2

/-- Uniqueness characterization of `p.returnFactors`. -/
theorem eq_returnFactors_of_concatList {v : V} {p : Path v v} {L : List (Path v v)}
    (hL : ∀ μ ∈ L, μ.IsReturnPath) (hcat : concatList L = p) :
    L = returnFactors p :=
  (Classical.choose_spec (existsUnique_isReturnPath_concatList p)).2 L ⟨hL, hcat⟩

/-- `returnFactors` of `Path.nil` is `[]`. -/
@[simp] theorem returnFactors_nil (v : V) : returnFactors (.nil : Path v v) = [] :=
  (eq_returnFactors_of_concatList (fun _ h ↦ False.elim (List.not_mem_nil h)) rfl).symm

/-- `returnFactors` of a return path `μ` is `[μ]`. -/
theorem IsReturnPath.returnFactors_eq_singleton {v : V} {μ : Path v v} (hμ : μ.IsReturnPath) :
    returnFactors μ = [μ] :=
  (eq_returnFactors_of_concatList
    (fun _ h ↦ (List.mem_singleton.mp h) ▸ hμ) (concatList_singleton μ)).symm

/-- `returnFactors` is additive (by list append) under composition of closed paths at `v`. -/
@[simp] theorem returnFactors_comp {v : V} (p q : Path v v) :
    returnFactors (p.comp q) = returnFactors p ++ returnFactors q := by
  symm
  refine eq_returnFactors_of_concatList (fun μ hμ ↦ ?_) ?_
  · rcases List.mem_append.mp hμ with hp | hq
    · exact isReturnPath_of_mem_returnFactors p hp
    · exact isReturnPath_of_mem_returnFactors q hq
  · rw [concatList_append, concatList_returnFactors, concatList_returnFactors]

/-- **Return degree** `RD(p)` of a closed path `p : Path v v` (equal to `0` at `Path.nil` and to
the number `m ≥ 1` of return-path factors for `0 < p.length`). -/
@[expose] noncomputable def returnDegree {v : V} (p : Path v v) : ℕ :=
  (returnFactors p).length

/-- Definitional characterization `p.returnDegree = p.returnFactors.length`. -/
theorem returnDegree_def {v : V} (p : Path v v) :
    returnDegree p = (returnFactors p).length := rfl

/-- The trivial path `Path.nil` has return degree `0`. -/
@[simp] theorem returnDegree_nil (v : V) : returnDegree (.nil : Path v v) = 0 := by
  simp [returnDegree]

/-- Additivity of return degree under composition of closed paths at `v`:
`(p.comp q).returnDegree = p.returnDegree + q.returnDegree`. -/
@[simp] theorem returnDegree_comp {v : V} (p q : Path v v) :
    returnDegree (p.comp q) = returnDegree p + returnDegree q := by
  simp [returnDegree]

/-- Return degree is positive iff path length is positive. -/
@[simp] theorem returnDegree_pos_iff {v : V} {p : Path v v} :
    0 < returnDegree p ↔ 0 < p.length := by
  constructor
  · intro hpos
    by_contra hp
    have hp0 : p = .nil := (length_eq_zero_iff p).mp (Nat.eq_zero_of_not_pos hp)
    subst hp0; simp at hpos
  · intro hpos
    rw [returnDegree, List.length_pos_iff]
    rintro hnil
    have hcat := concatList_returnFactors p
    rw [hnil, concatList_nil] at hcat
    subst hcat; simp at hpos

/-- Return degree equals `0` iff `p = .nil`. -/
@[simp] theorem returnDegree_eq_zero_iff {v : V} {p : Path v v} :
    returnDegree p = 0 ↔ p = .nil := by
  constructor
  · intro h0
    by_contra hne
    have hpos : 0 < p.length := Nat.pos_of_ne_zero ((length_eq_zero_iff p).not.mpr hne)
    have hrd := returnDegree_pos_iff.mpr hpos
    omega
  · rintro rfl; exact returnDegree_nil v

/-- A closed path `p : Path v v` is a return path (`IsReturnPath`) iff `p.returnDegree = 1`. -/
theorem returnDegree_eq_one_iff {v : V} {p : Path v v} :
    returnDegree p = 1 ↔ p.IsReturnPath := by
  constructor
  · intro h1
    rw [returnDegree, List.length_eq_one_iff] at h1
    obtain ⟨μ, hμ⟩ := h1
    have hmem : μ ∈ returnFactors p := by rw [hμ]; exact List.mem_singleton_self μ
    have hret := isReturnPath_of_mem_returnFactors p hmem
    have hcat := concatList_returnFactors p
    rw [hμ, concatList_singleton] at hcat
    exact hcat ▸ hret
  · intro hp
    rw [returnDegree, IsReturnPath.returnFactors_eq_singleton hp, List.length_singleton]

/-- Return degree never exceeds path length: `p.returnDegree ≤ p.length`. -/
theorem returnDegree_le_length {v : V} (p : Path v v) : returnDegree p ≤ p.length := by
  have hcat := (length_concatList (returnFactors p)).symm.trans
    (congrArg Path.length (concatList_returnFactors p))
  rw [← hcat, returnDegree]
  have hge1 : ∀ μ ∈ returnFactors p, 1 ≤ μ.length :=
    fun μ hμ ↦ (isReturnPath_of_mem_returnFactors p hμ).length_pos
  clear hcat
  generalize returnFactors p = L at hge1
  induction L with
  | nil => simp
  | cons μ L' ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 : 1 ≤ μ.length := hge1 μ List.mem_cons_self
    have h2 : L'.length ≤ (L'.map Path.length).sum :=
      ih fun ν hν ↦ hge1 ν (List.mem_cons_of_mem _ hν)
    omega

end ReturnFactorization

end Path

/-! ### 4. Concrete separation of cycles, return paths, and closed paths -/

section SeparationWitnesses

/-- On `CompleteTwoQuiver`, there exists a return path (`false → true → true → false`) that is
**not** a vertex-simple cycle (`¬IsCycle`). -/
theorem exists_isReturnPath_and_not_isCycle :
    ∃ (v : CompleteTwoQuiver) (p : Path v v), p.IsReturnPath ∧ ¬ p.IsCycle := by
  let v₀ : CompleteTwoQuiver := false
  let v₁ : CompleteTwoQuiver := true
  let e₀₁ : v₀ ⟶ v₁ := PUnit.unit
  let e₁₁ : v₁ ⟶ v₁ := PUnit.unit
  let e₁₀ : v₁ ⟶ v₀ := PUnit.unit
  let p : Path v₀ v₀ := ((Path.nil.cons e₀₁).cons e₁₁).cons e₁₀
  refine ⟨v₀, p, ?_, ?_⟩
  · rw [Path.isReturnPath_iff]
    refine ⟨by decide, ?_⟩
    change v₀ ∉ ([v₀, v₁, v₁, v₀] : List Bool).tail.dropLast
    decide
  · rw [Path.isCycle_iff]
    rintro ⟨-, hnd⟩
    have : ¬ ([v₀, v₁, v₁, v₀] : List Bool).dropLast.Nodup := by decide
    exact this hnd

/-- On `CompleteTwoQuiver`, there exists a closed path of positive length (`false → false → false`)
that is **not** a return path (`¬IsReturnPath`). -/
theorem exists_closedPath_pos_and_not_isReturnPath :
    ∃ (v : CompleteTwoQuiver) (p : Path v v), 0 < p.length ∧ ¬ p.IsReturnPath := by
  let v₀ : CompleteTwoQuiver := false
  let e₀₀ : v₀ ⟶ v₀ := PUnit.unit
  let p : Path v₀ v₀ := (Path.nil.cons e₀₀).cons e₀₀
  refine ⟨v₀, p, by decide, ?_⟩
  rw [Path.isReturnPath_iff]
  rintro ⟨-, hnot⟩
  have : v₀ ∈ ([v₀, v₀, v₀] : List Bool).tail.dropLast := by decide
  exact hnot this

end SeparationWitnesses

/-! ### 5. Four-way Condition (L) equivalence and exitless cycle rigidity -/

namespace Path

open _root_.Quiver.Path

section ExitlessAndSubcycle

variable {V : Type u} [_root_.Quiver.{v} V]

/-- **Embedded cycle extraction**: every closed path `p : Path v v` of positive length decomposes as
`p = p₁.comp (c.comp p₂)` around an embedded vertex-simple cycle `c : Path w w` (`c.IsCycle`). -/
theorem exists_subpath_isCycle_of_length_pos {v : V} {p : Path v v} (hp : 0 < p.length) :
    ∃ (w : V) (p₁ : Path v w) (c : Path w w) (p₂ : Path w v),
      c.IsCycle ∧ p = p₁.comp (c.comp p₂) := by
  classical
  suffices ∀ (n : ℕ) {v : V} (p : Path v v), p.length = n → 0 < n →
      ∃ (w : V) (p₁ : Path v w) (c : Path w w) (p₂ : Path w v),
        c.IsCycle ∧ p = p₁.comp (c.comp p₂) from this p.length p rfl hp
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro v p hlen hpos
  by_cases hnd : p.vertices.dropLast.Nodup
  · exact ⟨v, .nil, p, .nil, ⟨hlen ▸ hpos, hnd⟩, by simp⟩
  · rw [List.nodup_iff_injective_get, Function.not_injective_iff] at hnd
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, hij_eq, hij_ne⟩ := hnd
    have hij_val : i ≠ j := fun h ↦ hij_ne (Fin.ext h)
    wlog hij : i < j generalizing i j
    · exact this j hj i hi hij_eq.symm hij_ne.symm hij_val.symm
        (Nat.lt_of_le_of_ne (Nat.not_lt.mp hij) hij_val.symm)
    have hj_len : j < p.length := by simpa [List.length_dropLast, vertices_length] using hj
    have hj_vert : j < p.vertices.length := by rw [vertices_length]; omega
    obtain ⟨w, q, p₂, hp_eq, hq_len, hw_eq⟩ :=
      p.exists_eq_comp_and_length_eq_of_lt_length j hj_vert
    have hi_q : i < q.vertices.length := by rw [vertices_length, hq_len]; omega
    obtain ⟨w', p₁, r, hq_eq, hp₁_len, hw'_eq⟩ :=
      q.exists_eq_comp_and_length_eq_of_lt_length i hi_q
    have hww' : w' = w := by
      have hget_j : p.vertices.dropLast[j] = w := by rw [List.getElem_dropLast hj, ← hw_eq]
      have hget_i : p.vertices.dropLast[i] = w' := by
        rw [List.getElem_dropLast hi]
        have hi_dl : i < q.vertices.dropLast.length := by
          rw [List.length_dropLast, vertices_length, hq_len]; exact hij
        have hi_app : i < (q.vertices.dropLast ++ p₂.vertices).length := by
          rw [List.length_append]; omega
        calc p.vertices[i]
          _ = (q.vertices.dropLast ++ p₂.vertices)[i]'hi_app := by simp [hp_eq]
          _ = q.vertices.dropLast[i] := List.getElem_append_left hi_dl
          _ = q.vertices[i] := List.getElem_dropLast hi_dl
          _ = w' := hw'_eq.symm
      exact hget_i.symm.trans (hij_eq.trans hget_j)
    subst hww'
    have hr_len : r.length = j - i := by
      have := congrArg Path.length hq_eq
      rw [length_comp, hq_len, hp₁_len] at this; omega
    have hr_pos : 0 < r.length := by omega
    have hr_lt : r.length < n := by omega
    obtain ⟨u, s₁, c, s₂, hc, hr_decomp⟩ := ih r.length hr_lt r rfl hr_pos
    refine ⟨u, p₁.comp s₁, c, s₂.comp p₂, hc, ?_⟩
    rw [hp_eq, hq_eq, hr_decomp]; simp only [Path.comp_assoc]

/-- **Exitless path comparability**: if `p : Path u w₁` has no exit (`¬p.HasExit`), then every path
`q : Path u w₂` with the same source `u` is prefix-comparable with `p`. -/
theorem isPrefix_or_isPrefix_of_not_hasExit :
    ∀ (n : ℕ) {u w₁ w₂ : V} (p : Path u w₁) (q : Path u w₂),
      p.length = n → ¬ p.HasExit →
      TauCeti.Quiver.TotalPath.IsPrefix ⟨u, w₁, p⟩ ⟨u, w₂, q⟩ ∨
        TauCeti.Quiver.TotalPath.IsPrefix ⟨u, w₂, q⟩ ⟨u, w₁, p⟩
  | n, u, w₁, w₂, p, q, hlen, hno => by
    cases hp : TauCeti.pathFirstArrowEquiv u w₁ p with
    | inl h =>
      obtain ⟨rfl⟩ := h
      have hnil : p = .nil := by
        simpa [hp] using ((TauCeti.pathFirstArrowEquiv u u).symm_apply_apply p).symm
      subst hnil
      exact Or.inl (totalPath_isPrefix_mk_iff.mpr ⟨q, (Path.nil_comp q).symm⟩)
    | inr yp =>
      obtain ⟨x₁, e, p'⟩ := yp
      have hp_eq : p = e.toPath.comp p' := by
        simpa [hp] using ((TauCeti.pathFirstArrowEquiv u w₁).symm_apply_apply p).symm
      cases hq : TauCeti.pathFirstArrowEquiv u w₂ q with
      | inl h =>
        obtain ⟨rfl⟩ := h
        have hnil : q = .nil := by
          simpa [hq] using ((TauCeti.pathFirstArrowEquiv u u).symm_apply_apply q).symm
        subst hnil
        exact Or.inr (totalPath_isPrefix_mk_iff.mpr ⟨p, (Path.nil_comp p).symm⟩)
      | inr yq =>
        obtain ⟨x₂, f, q'⟩ := yq
        have hq_eq : q = f.toPath.comp q' := by
          simpa [hq] using ((TauCeti.pathFirstArrowEquiv u w₂).symm_apply_apply q).symm
        have hno_comp : ¬ (e.toPath.HasExit ∨ p'.HasExit) := by rwa [hp_eq, hasExit_comp] at hno
        push Not at hno_comp
        obtain ⟨hno_e, hno_p'⟩ := hno_comp
        have hstar : (⟨x₂, f⟩ : Star u) = ⟨x₁, e⟩ := by
          by_contra hne
          exact hno_e ((hasExit_toPath e).mpr ⟨x₂, f, hne⟩)
        obtain ⟨rfl, hf⟩ := Sigma.mk.inj hstar
        obtain rfl := eq_of_heq hf
        have hn : n = p'.length + 1 := by
          rw [← hlen, hp_eq, length_comp, length_toPath]; omega
        subst hn
        rcases isPrefix_or_isPrefix_of_not_hasExit p'.length p' q' rfl hno_p' with h1 | h2
        · obtain ⟨δ, rfl⟩ := totalPath_isPrefix_mk_iff.mp h1
          exact Or.inl (totalPath_isPrefix_mk_iff.mpr ⟨δ, by rw [hp_eq, hq_eq, Path.comp_assoc]⟩)
        · obtain ⟨γ, rfl⟩ := totalPath_isPrefix_mk_iff.mp h2
          exact Or.inr (totalPath_isPrefix_mk_iff.mpr ⟨γ, by rw [hp_eq, hq_eq, Path.comp_assoc]⟩)

/-- No power `p.loopPow n` of an exitless closed path `p` has an exit. -/
theorem not_hasExit_loopPow {v : V} {p : Path v v} (hno : ¬ p.HasExit) (n : ℕ) :
    ¬ (p.loopPow n).HasExit := by
  induction n with
  | zero => simp
  | succ n ih => rw [loopPow_succ, hasExit_comp]; push Not; exact ⟨ih, hno⟩

/-- If `c : Path v v` is a return path with `¬c.HasExit`, then `c` is the **unique** return path
based at `v`. -/
theorem eq_of_isReturnPath_of_not_hasExit {v : V} {c μ : Path v v}
    (hc : c.IsReturnPath) (hno : ¬ c.HasExit) (hμ : μ.IsReturnPath) : μ = c := by
  rcases isPrefix_or_isPrefix_of_not_hasExit c.length c μ rfl hno with h1 | h2
  · exact (eq_of_isReturnPath_of_isPrefix hc hμ h1).symm
  · exact eq_of_isReturnPath_of_isPrefix hμ hc h2

/-- If `c : Path v v` is a cycle with `¬c.HasExit`, then every return path at `v` equals `c`. -/
theorem eq_of_isReturnPath_of_isCycle_not_hasExit {v : V} {c μ : Path v v}
    (hc : c.IsCycle) (hno : ¬ c.HasExit) (hμ : μ.IsReturnPath) : μ = c :=
  eq_of_isReturnPath_of_not_hasExit hc.isReturnPath hno hμ

/-- If `c : Path v v` is an exitless cycle, then **every** closed path `q : Path v v` based at `v`
equals `c.loopPow q.returnDegree`. -/
theorem eq_loopPow_of_isCycle_not_hasExit {v : V} {c : Path v v}
    (hc : c.IsCycle) (hno : ¬ c.HasExit) (q : Path v v) :
    q = c.loopPow (returnDegree q) := by
  have hall : ∀ μ ∈ returnFactors q, μ = c :=
    fun μ hμ ↦ eq_of_isReturnPath_of_isCycle_not_hasExit hc hno
      (isReturnPath_of_mem_returnFactors q hμ)
  have hrep : returnFactors q = List.replicate (returnFactors q).length c :=
    List.eq_replicate_iff.mpr ⟨rfl, hall⟩
  calc q
    _ = concatList (returnFactors q) := (concatList_returnFactors q).symm
    _ = concatList (List.replicate (returnDegree q) c) := by rw [returnDegree, ← hrep]
    _ = c.loopPow (returnDegree q) := concatList_replicate (returnDegree q) c

/-- Along an exitless cycle `c : Path v v`, every path `q : Path v w` starting at `v` is an initial
prefix of some positive power `c.loopPow n` (`q.comp r = c.loopPow n` with `¬q.HasExit` and
`¬r.HasExit`). -/
theorem exists_comp_eq_loopPow_of_isCycle_not_hasExit {v w : V} {c : Path v v}
    (hc : c.IsCycle) (hno : ¬ c.HasExit) (q : Path v w) :
    ∃ (n : ℕ) (r : Path w v), q.comp r = c.loopPow n ∧ ¬ q.HasExit ∧ ¬ r.HasExit := by
  let N := q.length + 1
  have hnoN : ¬ (c.loopPow N).HasExit := not_hasExit_loopPow hno N
  rcases isPrefix_or_isPrefix_of_not_hasExit (c.loopPow N).length (c.loopPow N) q rfl hnoN
    with hbad | hok
  · obtain ⟨δ, hδ⟩ := totalPath_isPrefix_mk_iff.mp hbad
    have hlen := congrArg Path.length hδ
    rw [length_comp, length_loopPow] at hlen
    have : N ≤ N * c.length := Nat.le_mul_of_pos_right N hc.length_pos
    omega
  · obtain ⟨r, hr⟩ := totalPath_isPrefix_mk_iff.mp hok
    have hno_qr : ¬ (q.HasExit ∨ r.HasExit) := by rwa [hr, hasExit_comp] at hnoN
    push Not at hno_qr
    exact ⟨N, r, hr.symm, hno_qr.1, hno_qr.2⟩

end ExitlessAndSubcycle

end Path

section ConditionLEquivalences

variable {V : Type u} [_root_.Quiver.{v} V]

/-- **Condition (L) Equivalence `(i) ↔ (ii)`**: every cycle in `V` has an exit iff every
positive-length closed path in `V` has an exit. -/
theorem everyCycleHasExit_iff_forall_closedPath_hasExit :
    EveryCycleHasExit V ↔ ∀ (v : V) (p : Path v v), 0 < p.length → p.HasExit := by
  constructor
  · intro hL v p hp
    obtain ⟨w, p₁, c, p₂, hc, rfl⟩ := Path.exists_subpath_isCycle_of_length_pos hp
    rw [Path.hasExit_comp, Path.hasExit_comp]
    exact Or.inr (Or.inl (hL w c hc))
  · intro hall v c hc
    exact hall v c hc.length_pos

/-- **Condition (L) Equivalence `(i) ↔ (iii)`**: every cycle in `V` has an exit iff every return
path (`IsReturnPath`) in `V` has an exit. -/
theorem everyCycleHasExit_iff_forall_isReturnPath_hasExit :
    EveryCycleHasExit V ↔ ∀ (v : V) (p : Path v v), p.IsReturnPath → p.HasExit := by
  constructor
  · intro hL v p hp
    exact everyCycleHasExit_iff_forall_closedPath_hasExit.mp hL v p hp.length_pos
  · intro hall v c hc
    exact hall v c hc.isReturnPath

/-- **Condition (L) Equivalence `(i) ↔ (iv)`**: every cycle in `V` has an exit iff at every vertex
`v` supporting at least one return path, there exists at least one return path at `v` with an
exit. -/
theorem everyCycleHasExit_iff_forall_nonempty_isReturnPath_exists_hasExit :
    EveryCycleHasExit V ↔
      ∀ v : V, (∃ μ : Path v v, μ.IsReturnPath) → ∃ c : Path v v, c.IsReturnPath ∧ c.HasExit := by
  rw [everyCycleHasExit_iff_forall_isReturnPath_hasExit]
  constructor
  · rintro hall v ⟨μ, hμ⟩
    exact ⟨μ, hμ, hall v μ hμ⟩
  · intro hex v μ hμ
    obtain ⟨c, hc, hc_exit⟩ := hex v ⟨μ, hμ⟩
    by_contra hno
    have hmc : c = μ := Path.eq_of_isReturnPath_of_not_hasExit hμ hno hc
    exact hno (hmc ▸ hc_exit)

/-- **Full four-way `List.TFAE` equivalence of Condition (L)** for any quiver `V`:
`(1)` every cycle has an exit (`EveryCycleHasExit V`);
`(2)` every closed path of positive length has an exit;
`(3)` every closed simple path (`IsReturnPath`) has an exit;
`(4)` at every vertex `v` with nonempty return-path set, some return path at `v` has an exit. -/
theorem everyCycleHasExit_tfae :
    List.TFAE
      [EveryCycleHasExit V,
       ∀ (v : V) (p : Path v v), 0 < p.length → p.HasExit,
       ∀ (v : V) (p : Path v v), p.IsReturnPath → p.HasExit,
       ∀ v : V, (∃ μ : Path v v, μ.IsReturnPath) →
         ∃ c : Path v v, c.IsReturnPath ∧ c.HasExit] := by
  tfae_have 1 ↔ 2 := everyCycleHasExit_iff_forall_closedPath_hasExit
  tfae_have 1 ↔ 3 := everyCycleHasExit_iff_forall_isReturnPath_hasExit
  tfae_have 1 ↔ 4 := everyCycleHasExit_iff_forall_nonempty_isReturnPath_exists_hasExit
  tfae_finish

end ConditionLEquivalences

namespace NonUnitalLeavittPathAlgebra

section ExitlessCornerIdentity

variable (k : Type w) [CommRing k] {V : Type u} [_root_.Quiver.{v} V]

/-- If `e : u ⟶ v` has no exit (`¬e.toPath.HasExit`), then `u` is a regular vertex with singleton
outgoing star `{⟨v, e⟩}`, so `(CK2)` simplifies to `ghostArrow k e * arrow k e = vertex k u`. -/
theorem ghostArrow_mul_arrow_eq_vertex_of_not_hasExit {u v : V} (e : u ⟶ v)
    (hno : ¬ e.toPath.HasExit) :
    ghostArrow k e * arrow k e = vertex k u := by
  have hall : ∀ x : Star u, x = ⟨v, e⟩ := by
    intro ⟨z, f⟩
    by_contra hne
    exact hno ((Path.hasExit_toPath e).mpr ⟨z, f, hne⟩)
  let _ : Unique (Star u) := ⟨⟨⟨v, e⟩⟩, hall⟩
  have hu : IsRegularVertex u := ⟨⟨⟨v, e⟩⟩, Finite.of_fintype (Star u)⟩
  rw [vertex_eq_sum_star k hu, Finset.univ_unique, Finset.sum_singleton]; rfl

/-- Along any exitless path `q : Path u w` (`¬q.HasExit`), `ghostPath k q * realPath k q =
vertex k u`. -/
theorem ghostPath_mul_realPath_eq_vertex_of_not_hasExit {u w : V} (q : Path u w)
    (hno : ¬ q.HasExit) :
    ghostPath k q * realPath k q = vertex k u := by
  induction q with
  | nil => exact vertex_mul_self k u
  | @cons x y q' e ih =>
    rw [Path.hasExit_cons] at hno
    push Not at hno
    obtain ⟨hno_q', hno_e⟩ := hno
    have he : ¬ e.toPath.HasExit := by rw [Path.hasExit_toPath]; push Not; exact hno_e
    calc (ghostPath k q' * ghostArrow k e) * (arrow k e * realPath k q')
      _ = ghostPath k q' * (ghostArrow k e * arrow k e) * realPath k q' := by simp only [mul_assoc]
      _ = ghostPath k q' * vertex k x * realPath k q' := by
          rw [ghostArrow_mul_arrow_eq_vertex_of_not_hasExit k e he]
      _ = ghostPath k q' * realPath k q' := by rw [ghostPath_mul_vertex]
      _ = vertex k u := ih hno_q'

end ExitlessCornerIdentity

end NonUnitalLeavittPathAlgebra

end PaperLib.Quiver
