module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.LinearAlgebra.Quotient.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Adapted Bases for Submodules and Quotient Modules

Given a commutative ring $R$, an $R$-module $M$, a submodule $W \le M$, and a basis of $M$
splitting into a basis of $W$ and a complementary index family, the images of the complementary
basis vectors in $M / W$ form a basis of the quotient module $M / W$.

## Main declarations

* `Submodule.adaptedQuotientBasisOfEquiv`: for any splitting $\iota \simeq \iota_W \oplus \iota_Q$
  of a basis $b : \mathrm{Basis}\ \iota\ R\ M$ such that the $\iota_W$-indexed subfamily forms a
  basis of $W \le M$, the induced basis of $M / W$ indexed by $\iota_Q$.
* `Submodule.adaptedQuotientBasis`: for a finite basis $(b_0, \dots, b_{k-1})$ of $M$ and $i \le k$
  such that $(b_0, \dots, b_{i-1})$ forms a basis of $W$, the induced basis
  $(\overline{b_i}, \dots, \overline{b_{k-1}})$ of $M / W$ indexed by `Fin (k - i)`.
* `Submodule.adaptedQuotientBasisOfEquiv_repr_mk`, `Submodule.adaptedQuotientBasisOfEquiv_apply`,
  `Submodule.adaptedQuotientBasis_repr_mk`, `Submodule.adaptedQuotientBasis_apply`: coordinate
  representation and pointwise evaluation APIs.
* `Submodule.finrank_quotient_of_adaptedBasis`: when $R$ satisfies strong rank condition and
  $W \le M$ admits an adapted basis of length $i \le k$, $\mathrm{finrank}_R(M / W) = k - i$.
-/

public section

namespace Submodule

section AdaptedBasis

variable {R M ι ιW ιQ : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private noncomputable def adaptedQuotientCoord
    (b : Module.Basis ι R M) (e : ι ≃ ιW ⊕ ιQ) : M →ₗ[R] (ιQ →₀ R) :=
  ((LinearMap.snd R (ιW →₀ R) (ιQ →₀ R)).comp
    (Finsupp.domLCongr e ≪≫ₗ Finsupp.sumFinsuppLEquivProdFinsupp R).toLinearMap).comp
    b.repr.toLinearMap

@[simp]
private theorem adaptedQuotientCoord_apply
    (b : Module.Basis ι R M) (e : ι ≃ ιW ⊕ ιQ) (m : M) (q : ιQ) :
    adaptedQuotientCoord b e m q = b.repr m (e.symm (Sum.inr q)) := by
  simp [adaptedQuotientCoord]

private theorem mem_ker_adaptedQuotientCoord_of_mem
    (W : Submodule R M) (b : Module.Basis ι R M) (e : ι ≃ ιW ⊕ ιQ)
    (bW : Module.Basis ιW R W) (hbW : ∀ j : ιW, (bW j : M) = b (e.symm (Sum.inl j)))
    {w : M} (hw : w ∈ W) :
    adaptedQuotientCoord b e w = 0 := by
  classical
  have hmem : w ∈ Submodule.span R (Set.range fun j : ιW ↦ b (e.symm (Sum.inl j))) := by
    have hbw : (⟨w, hw⟩ : W) ∈ Submodule.span R (Set.range bW) := by
      rw [bW.span_eq]
      exact Submodule.mem_top
    have hmap := Submodule.mem_map_of_mem (f := W.subtype) hbw
    rw [Submodule.map_span, ← Set.range_comp] at hmap
    have hcomp : (W.subtype ∘ bW) = fun j : ιW ↦ b (e.symm (Sum.inl j)) :=
      funext hbW
    rw [hcomp] at hmap
    exact hmap
  clear hw
  induction hmem using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨j, rfl⟩
    ext q
    rw [adaptedQuotientCoord_apply, Finsupp.zero_apply, b.repr_self, Finsupp.single_apply]
    have hne : e.symm (Sum.inl j) ≠ e.symm (Sum.inr q) :=
      fun h ↦ Sum.inl_ne_inr (e.symm.injective h)
    simp [hne]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

private noncomputable def adaptedQuotientRepr
    (W : Submodule R M) (b : Module.Basis ι R M) (e : ι ≃ ιW ⊕ ιQ)
    (bW : Module.Basis ιW R W) (hbW : ∀ j : ιW, (bW j : M) = b (e.symm (Sum.inl j))) :
    (M ⧸ W) ≃ₗ[R] (ιQ →₀ R) := by
  classical
  let coordQ := adaptedQuotientCoord b e
  have hker : W ≤ LinearMap.ker coordQ := fun w hw ↦
    LinearMap.mem_ker.mpr (mem_ker_adaptedQuotientCoord_of_mem W b e bW hbW hw)
  refine LinearEquiv.ofLinearMap (W.liftQ coordQ hker)
    (W.mkQ ∘ₗ Finsupp.linearCombination R fun q ↦ b (e.symm (Sum.inr q))) ?_ ?_
  · ext q q'
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lsingle_apply,
      Finsupp.linearCombination_single, one_smul, W.mkQ_apply, W.liftQ_apply]
    change adaptedQuotientCoord b e (b (e.symm (Sum.inr q))) q' = Finsupp.single q (1 : R) q'
    rw [adaptedQuotientCoord_apply, b.repr_self, Finsupp.single_apply, Finsupp.single_apply]
    have hiff : e.symm (Sum.inr q) = e.symm (Sum.inr q') ↔ q = q' :=
      e.symm.injective.eq_iff.trans Sum.inr_injective.eq_iff
    simp [hiff]
  · apply LinearMap.ext
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H m =>
      let fL : ιW → ι := e.symm ∘ Sum.inl
      let fR : ιQ → ι := e.symm ∘ Sum.inr
      have hfL : Function.Injective fL := e.symm.injective.comp Sum.inl_injective
      have hfR : Function.Injective fR := e.symm.injective.comp Sum.inr_injective
      let sL := (b.repr m).support.preimage fL hfL.injOn
      let sR := (b.repr m).support.preimage fR hfR.injOn
      have hm : m = (∑ j ∈ sL, b.repr m (fL j) • b (fL j)) +
          (∑ q ∈ sR, b.repr m (fR q) • b (fR q)) := by
        conv_lhs => rw [← b.linearCombination_repr m, Finsupp.linearCombination_apply]
        rw [Finsupp.sum, ← Finset.sum_image (f := fun x ↦ b.repr m x • b x) hfL.injOn,
          ← Finset.sum_image (f := fun x ↦ b.repr m x • b x) hfR.injOn, ← Finset.sum_union]
        · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext x
          rcases hx : e x with j | q
          · have hj : fL j = x := e.symm_apply_eq.mpr hx.symm
            rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
            constructor
            · intro hmem
              exact Or.inl ⟨j, Finset.mem_preimage.mpr (by simpa [hj] using hmem), hj⟩
            · rintro (⟨j', hj', rfl⟩ | ⟨q', hq', rfl⟩)
              · exact Finset.mem_preimage.mp hj'
              · exact Finset.mem_preimage.mp hq'
          · have hq : fR q = x := e.symm_apply_eq.mpr hx.symm
            rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
            constructor
            · intro hmem
              exact Or.inr ⟨q, Finset.mem_preimage.mpr (by simpa [hq] using hmem), hq⟩
            · rintro (⟨j', hj', rfl⟩ | ⟨q', hq', rfl⟩)
              · exact Finset.mem_preimage.mp hj'
              · exact Finset.mem_preimage.mp hq'
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨j, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨q, _, hEq⟩
          exact Sum.inl_ne_inr (e.symm.injective hEq.symm)
      have hWmem : (∑ j ∈ sL, b.repr m (fL j) • b (fL j)) ∈ W := by
        refine W.sum_mem fun j _ ↦ W.smul_mem _ ?_
        change b (e.symm (Sum.inl j)) ∈ W
        rw [← hbW j]
        exact (bW j).property
      have hR : Finsupp.linearCombination R (fun q ↦ b (fR q)) (coordQ m) =
          ∑ q ∈ sR, b.repr m (fR q) • b (fR q) := by
        rw [Finsupp.linearCombination_apply, Finsupp.sum]
        refine Finset.sum_subset ?_ ?_
        · intro q hq
          rw [Finsupp.mem_support_iff] at hq
          rw [Finset.mem_preimage, Finsupp.mem_support_iff]
          simpa [coordQ, fR] using hq
        · intro q _ hq
          rw [Finsupp.mem_support_iff, not_not] at hq
          simp [hq]
      calc W.mkQ (Finsupp.linearCombination R
            (fun q ↦ b (e.symm (Sum.inr q))) (W.liftQ coordQ hker (Submodule.Quotient.mk m)))
          = W.mkQ (Finsupp.linearCombination R (fun q ↦ b (fR q)) (coordQ m)) := rfl
        _ = W.mkQ (∑ q ∈ sR, b.repr m (fR q) • b (fR q)) := by
            rw [hR]
        _ = Submodule.Quotient.mk m := by
            rw [mkQ_apply, Submodule.Quotient.eq]
            let sumL : M := ∑ j ∈ sL, b.repr m (fL j) • b (fL j)
            let sumR : M := ∑ q ∈ sR, b.repr m (fR q) • b (fR q)
            have hm' : m = sumL + sumR := hm
            have hsub : sumR - m = -sumL := by
              rw [hm']
              abel
            change sumR - m ∈ W
            rw [hsub]
            exact W.neg_mem hWmem

private theorem adaptedQuotientRepr_symm_single
    (W : Submodule R M) (b : Module.Basis ι R M) (e : ι ≃ ιW ⊕ ιQ)
    (bW : Module.Basis ιW R W) (hbW : ∀ j : ιW, (bW j : M) = b (e.symm (Sum.inl j)))
    (q : ιQ) :
    (adaptedQuotientRepr W b e bW hbW).symm (Finsupp.single q 1) =
      Submodule.Quotient.mk (b (e.symm (Sum.inr q))) := by
  simp [adaptedQuotientRepr]

private def finSplitEquiv (i k : ℕ) (hik : i ≤ k) : Fin k ≃ Fin i ⊕ Fin (k - i) where
  toFun n :=
    if h : n.1 < i then Sum.inl ⟨n.1, h⟩
    else Sum.inr ⟨n.1 - i, by omega⟩
  invFun
    | Sum.inl j => ⟨j.1, by omega⟩
    | Sum.inr q => ⟨i + q.1, by omega⟩
  left_inv n := by
    dsimp only
    split_ifs with h
    · rfl
    · ext; dsimp only; omega
  right_inv x := by
    rcases x with j | q
    · simp [j.2]
    · have h : ¬ (i + q.1 < i) := by omega
      simp [h]

private theorem finSplitEquiv_symm_inr (i k : ℕ) (hik : i ≤ k) (q : Fin (k - i)) :
    (finSplitEquiv i k hik).symm (Sum.inr q) = ⟨i + q.1, by omega⟩ :=
  rfl

/-- Given a commutative ring $R$, an $R$-module $M$, a submodule $W \le M$, a basis
`b : Module.Basis ι R M`, an index splitting `e : ι ≃ ιW ⊕ ιQ`, and a basis
`bW : Module.Basis ιW R W` matching the `ιW`-part of `b`, the quotient classes
`Submodule.Quotient.mk (b (e.symm (Sum.inr q)))` form a basis of $M / W$ indexed by `ιQ`. -/
noncomputable def adaptedQuotientBasisOfEquiv
    (W : Submodule R M) (b : Module.Basis ι R M) (e : ι ≃ ιW ⊕ ιQ)
    (bW : Module.Basis ιW R W) (hbW : ∀ j : ιW, (bW j : M) = b (e.symm (Sum.inl j))) :
    Module.Basis ιQ R (M ⧸ W) :=
  Module.Basis.ofRepr (adaptedQuotientRepr W b e bW hbW)

/-- Coordinate representation of `Submodule.adaptedQuotientBasisOfEquiv` on quotient classes. -/
@[simp]
theorem adaptedQuotientBasisOfEquiv_repr_mk
    (W : Submodule R M) (b : Module.Basis ι R M) (e : ι ≃ ιW ⊕ ιQ)
    (bW : Module.Basis ιW R W) (hbW : ∀ j : ιW, (bW j : M) = b (e.symm (Sum.inl j)))
    (m : M) (q : ιQ) :
    (adaptedQuotientBasisOfEquiv W b e bW hbW).repr (Submodule.Quotient.mk m) q =
      b.repr m (e.symm (Sum.inr q)) := by
  simp [adaptedQuotientBasisOfEquiv, adaptedQuotientRepr]

/-- Evaluation of `Submodule.adaptedQuotientBasisOfEquiv` on an index `q : ιQ`. -/
@[simp]
theorem adaptedQuotientBasisOfEquiv_apply
    (W : Submodule R M) (b : Module.Basis ι R M) (e : ι ≃ ιW ⊕ ιQ)
    (bW : Module.Basis ιW R W) (hbW : ∀ j : ιW, (bW j : M) = b (e.symm (Sum.inl j))) (q : ιQ) :
    adaptedQuotientBasisOfEquiv W b e bW hbW q =
      Submodule.Quotient.mk (b (e.symm (Sum.inr q))) := by
  rw [adaptedQuotientBasisOfEquiv, Module.Basis.coe_ofRepr]
  exact adaptedQuotientRepr_symm_single W b e bW hbW q

/-- Given a commutative ring $R$, an $R$-module $M$, a submodule $W \le M$, a finite basis
`b : Module.Basis (Fin k) R M`, and an index $i \le k$ such that `(b ⟨0, _⟩, ..., b ⟨i - 1, _⟩)`
forms a basis `bW : Module.Basis (Fin i) R W`, the quotient classes
`Submodule.Quotient.mk (b ⟨i + q.1, _⟩)` for `q : Fin (k - i)` form a basis of $M / W$. -/
noncomputable def adaptedQuotientBasis
    (W : Submodule R M) {k i : ℕ} (hik : i ≤ k) (b : Module.Basis (Fin k) R M)
    (bW : Module.Basis (Fin i) R W) (hbW : ∀ j : Fin i, (bW j : M) = b ⟨j.1, by omega⟩) :
    Module.Basis (Fin (k - i)) R (M ⧸ W) :=
  adaptedQuotientBasisOfEquiv W b (finSplitEquiv i k hik) bW hbW

/-- Coordinate representation of `Submodule.adaptedQuotientBasis` on quotient classes. -/
@[simp]
theorem adaptedQuotientBasis_repr_mk
    (W : Submodule R M) {k i : ℕ} (hik : i ≤ k) (b : Module.Basis (Fin k) R M)
    (bW : Module.Basis (Fin i) R W) (hbW : ∀ j : Fin i, (bW j : M) = b ⟨j.1, by omega⟩)
    (m : M) (q : Fin (k - i)) :
    (adaptedQuotientBasis W hik b bW hbW).repr (Submodule.Quotient.mk m) q =
      b.repr m ⟨i + q.1, by omega⟩ :=
  adaptedQuotientBasisOfEquiv_repr_mk W b (finSplitEquiv i k hik) bW hbW m q

/-- Evaluation of `Submodule.adaptedQuotientBasis` on an index `q : Fin (k - i)`. -/
@[simp]
theorem adaptedQuotientBasis_apply
    (W : Submodule R M) {k i : ℕ} (hik : i ≤ k) (b : Module.Basis (Fin k) R M)
    (bW : Module.Basis (Fin i) R W) (hbW : ∀ j : Fin i, (bW j : M) = b ⟨j.1, by omega⟩)
    (q : Fin (k - i)) :
    adaptedQuotientBasis W hik b bW hbW q = Submodule.Quotient.mk (b ⟨i + q.1, by omega⟩) :=
  adaptedQuotientBasisOfEquiv_apply W b (finSplitEquiv i k hik) bW hbW q

/-- When $R$ satisfies `StrongRankCondition` and $W \le M$ admits an adapted basis of length
$i \le k$, the quotient module $M / W$ has `Module.finrank R (M ⧸ W) = k - i`. -/
theorem finrank_quotient_of_adaptedBasis [StrongRankCondition R]
    (W : Submodule R M) {k i : ℕ} (hik : i ≤ k) (b : Module.Basis (Fin k) R M)
    (bW : Module.Basis (Fin i) R W) (hbW : ∀ j : Fin i, (bW j : M) = b ⟨j.1, by omega⟩) :
    Module.finrank R (M ⧸ W) = k - i := by
  rw [Module.finrank_eq_card_basis (adaptedQuotientBasis W hik b bW hbW), Fintype.card_fin]

end AdaptedBasis

end Submodule
