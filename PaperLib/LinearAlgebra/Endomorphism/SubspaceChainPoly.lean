module

public import PaperLib.LinearAlgebra.Endomorphism.SubmoduleTypeCount
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.FieldTheory.Finiteness

/-!
# Subspace Pair Chains and Aggarwal--Ram Polynomiality

This module proves the unconditional endomorphism dimension identity
$\dim_F(W + \Delta(W)) + \dim_F(W \cap \Delta^{-1}(W)) = 2 \dim_F W$, defines the set of subspace
pair chains `Module.End.subspacePairChain` with prescribed subspace and preimage-intersection
dimensions, and establishes the Aggarwal--Ram polynomiality theorem: over any finite field $F$, the
number of subspace pair chains for an endomorphism $\Delta$ of similarity class type $\tau$ equals
the evaluation at $|F|$ of a universal integer polynomial `Module.End.subspacePairChainPoly`
depending only on $\tau$ and the dimension-pair list.

## Main declarations

- `Module.End.sup_map_le_iff_le_inf_comap`, `Module.End.finrank_sup_map_add_finrank_inf_comap`,
  `Module.End.finrank_inf_comap_eq_finrank_iff`: preimage-intersection equivalence and the
  unconditional dimension identity $\dim_F(W + \Delta(W)) + \dim_F(W \cap \Delta^{-1}(W)) =
  2 \dim_F W$.
- `Module.End.subspacePairChain`, `Module.End.mem_subspacePairChain`,
  `Module.End.subspacePairChain_nil`, `Module.End.subspacePairChain_eq_empty_of_lt`,
  `Module.End.subspacePairChain_eq_empty_of_step_lt`,
  `Module.End.subspacePairChain_eq_empty_of_finrank_lt`,
  `Module.End.subspacePairChainEquivInvariantFlags`: subspace pair chains, admissibility vanishing
  lemmas, and identification of the diagonal case with `Module.End.invariantFlags`.
- `Module.End.subspacePairChainPoly`, `Module.End.subspacePairChainPoly_nil`,
  `Module.End.subspacePairChainPoly_of_not_admissible`, `Module.End.subspacePairChainPoly_of_eq`,
  `Module.End.subspacePairChainPoly_rec`, `Module.End.card_subspacePairChain_eq_eval`: the
  universal Aggarwal--Ram polynomial and the finite-field counting theorem
  $|\mathcal{C}(\Delta, \mathbf{p})| = Q_{\tau, \mathbf{p}}(|F|)$.
- `Module.End.natCard_subspacePairChain_zero_zmod_two_fin_two_diag`,
  `Module.End.natCard_subspacePairChain_zero_zmod_two_fin_two_offdiag`,
  `Module.End.natCard_subspacePairChain_nilpotent_zmod_two_fin_two`: concrete diagonal, vanishing,
  and non-invariant witnesses over $\mathbb{F}_2^2$.
-/

@[expose] public section

open scoped Polynomial

namespace Module.End

section DimensionIdentity

/-- For any endomorphism $\Delta \in \mathrm{End}_F(V)$ and submodules $U, W \le V$,
$U + \Delta(U) \le W$ if and only if $U \le W \cap \Delta^{-1}(W)$. -/
theorem sup_map_le_iff_le_inf_comap {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    (Δ : Module.End F V) (U W : Submodule F V) :
    U ⊔ U.map Δ ≤ W ↔ U ≤ W ⊓ W.comap Δ := by
  rw [sup_le_iff, Submodule.map_le_iff_le_comap, le_inf_iff]

/-- **Unconditional Endomorphism Dimension Identity**: for every endomorphism
$\Delta \in \mathrm{End}_F(V)$ on a finite-dimensional vector space $V$ over a division ring $F$
and every subspace $W \le V$, $\dim_F(W + \Delta(W)) + \dim_F(W \cap \Delta^{-1}(W)) = 2 \dim_F W$.
-/
theorem finrank_sup_map_add_finrank_inf_comap {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (Δ : Module.End F V) (W : Submodule F V) :
    Module.finrank F ↥(W ⊔ W.map Δ) + Module.finrank F ↥(W ⊓ W.comap Δ) =
      2 * Module.finrank F W := by
  let f : W →ₗ[F] V ⧸ W := W.mkQ.comp (Δ.comp W.subtype)
  let g : ↥(W ⊔ W.map Δ) →ₗ[F] V ⧸ W := W.mkQ.comp (W ⊔ W.map Δ).subtype
  have hrange : LinearMap.range f = LinearMap.range g := by
    apply le_antisymm
    · rintro y ⟨⟨x, hx⟩, rfl⟩; exact ⟨⟨Δ x, Submodule.mem_sup_right ⟨x, hx, rfl⟩⟩, rfl⟩
    · rintro y ⟨⟨z, hz⟩, rfl⟩
      rcases Submodule.mem_sup.mp hz with ⟨w, hw, _, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨⟨x, hx⟩, ?_⟩
      change W.mkQ (Δ x) = W.mkQ (w + Δ x)
      simp only [map_add, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hw, zero_add]
  have hker_f : LinearMap.ker f = (W ⊓ W.comap Δ).comap W.subtype := by
    ext ⟨x, hx⟩; simp [f, Submodule.Quotient.mk_eq_zero]
  have hker_g : LinearMap.ker g = W.comap (W ⊔ W.map Δ).subtype := by
    ext ⟨z, hz⟩; simp [g, Submodule.Quotient.mk_eq_zero]
  have hf := LinearMap.finrank_range_add_finrank_ker f
  have hg := LinearMap.finrank_range_add_finrank_ker g
  rw [hrange, hker_f,
    (Submodule.comapSubtypeEquivOfLe (inf_le_left : W ⊓ W.comap Δ ≤ W)).finrank_eq] at hf
  rw [hker_g,
    (Submodule.comapSubtypeEquivOfLe (le_sup_left : W ≤ W ⊔ W.map Δ)).finrank_eq] at hg
  omega

/-- Over a finite-dimensional vector space over a division ring,
$\dim_F(W \cap \Delta^{-1}(W)) = \dim_F W$ iff $\Delta(W) \le W$. -/
theorem finrank_inf_comap_eq_finrank_iff {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (Δ : Module.End F V) (W : Submodule F V) :
    Module.finrank F ↥(W ⊓ W.comap Δ) = Module.finrank F W ↔ W.map Δ ≤ W := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [inf_eq_left.mpr (Submodule.map_le_iff_le_comap.mp h)]⟩
  have heq : W ⊓ W.comap Δ = W := Submodule.eq_of_le_of_finrank_eq inf_le_left h
  exact Submodule.map_le_iff_le_comap.mpr (le_trans (le_of_eq heq.symm) inf_le_right)

end DimensionIdentity

section SubspacePairChainDef

/-- The set of subspace pair chains for $\Delta \in \mathrm{End}_F(V)$ with prescribed
dimension-pair list `pairs`: tuples `U : Fin pairs.length → Submodule F V` satisfying
$\dim_F U_i = (\text{pairs}[i])_1$, $\dim_F(U_i \cap \Delta^{-1}(U_i)) = (\text{pairs}[i])_2$,
and $U_{i+1} + \Delta(U_{i+1}) \le U_i$ for every $i + 1 < \text{pairs.length}$. -/
def subspacePairChain {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    (Δ : Module.End F V) (pairs : List (ℕ × ℕ)) :
    Set (Fin pairs.length → Submodule F V) :=
  {U | (∀ i : Fin pairs.length, Module.finrank F (U i) = pairs[i].1 ∧
          Module.finrank F ↥(U i ⊓ (U i).comap Δ) = pairs[i].2) ∧
        ∀ (i : Fin pairs.length) (hi : i.1 + 1 < pairs.length),
          U ⟨i.1 + 1, hi⟩ ⊔ (U ⟨i.1 + 1, hi⟩).map Δ ≤ U i}

@[simp] lemma mem_subspacePairChain {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    {Δ : Module.End F V} {pairs : List (ℕ × ℕ)} {U : Fin pairs.length → Submodule F V} :
    U ∈ subspacePairChain Δ pairs ↔
      (∀ i : Fin pairs.length, Module.finrank F (U i) = pairs[i].1 ∧
        Module.finrank F ↥(U i ⊓ (U i).comap Δ) = pairs[i].2) ∧
      ∀ (i : Fin pairs.length) (hi : i.1 + 1 < pairs.length),
        U ⟨i.1 + 1, hi⟩ ⊔ (U ⟨i.1 + 1, hi⟩).map Δ ≤ U i := Iff.rfl

@[simp] lemma subspacePairChain_nil {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V]
    (Δ : Module.End F V) : subspacePairChain Δ [] = Set.univ := by
  ext U; simp [subspacePairChain]

/-- If any pair $(m_i, n_i)$ satisfies $m_i < n_i$, then `subspacePairChain Δ pairs` is empty. -/
theorem subspacePairChain_eq_empty_of_lt {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (Δ : Module.End F V) {pairs : List (ℕ × ℕ)}
    (h : ∃ i : Fin pairs.length, pairs[i].1 < pairs[i].2) :
    subspacePairChain Δ pairs = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; rintro U ⟨hdim, _⟩; obtain ⟨i, hi⟩ := h
  have hle := Submodule.finrank_mono (inf_le_left : U i ⊓ (U i).comap Δ ≤ U i)
  rw [(hdim i).1, (hdim i).2] at hle; omega

/-- If any adjacent step satisfies $n_i < m_{i+1}$, then `subspacePairChain Δ pairs` is empty. -/
theorem subspacePairChain_eq_empty_of_step_lt {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (Δ : Module.End F V) {pairs : List (ℕ × ℕ)}
    (h : ∃ (i : Fin pairs.length) (hi : i.1 + 1 < pairs.length),
      pairs[i].2 < (pairs[i.1 + 1]'hi).1) :
    subspacePairChain Δ pairs = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; rintro U ⟨hdim, hstep⟩; obtain ⟨i, hi, hlt⟩ := h
  have hfr := Submodule.finrank_mono ((sup_map_le_iff_le_inf_comap Δ _ _).mp (hstep i hi))
  rw [(hdim ⟨i.1 + 1, hi⟩).1, (hdim i).2] at hfr
  change (pairs[i.1 + 1]'hi).1 ≤ pairs[i].2 at hfr; omega

/-- If any required subspace dimension exceeds $\dim_F V$, `subspacePairChain Δ pairs` is empty. -/
theorem subspacePairChain_eq_empty_of_finrank_lt {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (Δ : Module.End F V) {pairs : List (ℕ × ℕ)}
    (h : ∃ i : Fin pairs.length, Module.finrank F V < pairs[i].1) :
    subspacePairChain Δ pairs = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; rintro U ⟨hdim, _⟩; obtain ⟨i, hi⟩ := h
  have hle := Submodule.finrank_le (U i); rw [(hdim i).1] at hle; omega

/-- In the diagonal case $m_i = n_i$ for all $i$, subspace pair chains are canonically in bijection
with descending $\Delta$-invariant flags `Module.End.invariantFlags Δ (pairs.map Prod.fst)`. -/
def subspacePairChainEquivInvariantFlags {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (Δ : Module.End F V) {pairs : List (ℕ × ℕ)}
    (hdiag : ∀ p ∈ pairs, p.1 = p.2) :
    subspacePairChain Δ pairs ≃ invariantFlags Δ (pairs.map Prod.fst) where
  toFun := fun ⟨U, hdim, hstep⟩ ↦
    ⟨fun i ↦ U (i.cast (List.length_map Prod.fst)),
      fun i ↦ (finrank_inf_comap_eq_finrank_iff Δ _).mp (by
        let j : Fin pairs.length := i.cast (List.length_map Prod.fst)
        rw [(hdim j).1, (hdim j).2]; exact (hdiag pairs[j] (List.getElem_mem j.isLt)).symm),
      fun i ↦ by
        let j : Fin pairs.length := i.cast (List.length_map Prod.fst)
        change Module.finrank F (U j) = (pairs.map Prod.fst).get i; rw [(hdim j).1]; simp [j],
      fun i j hij ↦ by
        have hstep' : ∀ (a b : Fin pairs.length), a ≤ b → U b ≤ U a := by
          intro a b hab
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp hab)
          induction k generalizing b with
          | zero => rw [show b = a from Fin.ext (by omega)]
          | succ k ih =>
            have hlt : a.1 + k < pairs.length := by omega
            have hlt1 : (⟨a.1 + k, hlt⟩ : Fin pairs.length).1 + 1 < pairs.length := by dsimp; omega
            have hbe : b = ⟨_, hlt1⟩ := Fin.ext (by dsimp; omega)
            exact (hbe ▸ le_sup_left.trans (hstep ⟨a.1 + k, hlt⟩ hlt1)).trans
              (ih ⟨a.1 + k, hlt⟩ (by simp [Fin.le_iff_val_le_val]) rfl)
        exact hstep' _ _ (Fin.le_iff_val_le_val.mpr hij)⟩
  invFun := fun ⟨W, hinv, hdim, hanti⟩ ↦
    ⟨fun i ↦ W (i.cast (List.length_map Prod.fst).symm),
      fun i ↦ by
        have h1 : Module.finrank F (W (i.cast (List.length_map Prod.fst).symm)) = pairs[i].1 := by
          simpa using hdim (i.cast (List.length_map Prod.fst).symm)
        exact ⟨h1, by rw [(finrank_inf_comap_eq_finrank_iff Δ _).mpr (hinv _), h1]
                      exact hdiag pairs[i] (List.getElem_mem i.isLt)⟩,
      fun i hi ↦ by
        have hle := hanti (i.cast (List.length_map Prod.fst).symm)
          ((⟨i.1 + 1, hi⟩ : Fin pairs.length).cast (List.length_map Prod.fst).symm)
          (by simp [Fin.le_iff_val_le_val])
        exact sup_le hle ((hinv _).trans hle)⟩
  left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext <| funext fun _ ↦ rfl
  right_inv := fun ⟨_, _, _, _⟩ ↦ Subtype.ext <| funext fun _ ↦ rfl

end SubspacePairChainDef

section AggarwalRamPolynomial

private lemma sum_map_eq_fin_sum {α : Type*} (l : List α) (f : α → ℕ) :
    (l.map f).sum = ∑ i : Fin l.length, f l[i] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ fun i : Fin (a :: l).length ↦ f (a :: l)[i]).symm

private lemma fstSum_ofFn_lt {pairs : List (ℕ × ℕ)}
    (hle : ∀ p ∈ pairs, p.2 ≤ p.1) (hgap : (pairs.map fun p ↦ p.1 - p.2).sum ≠ 0)
    (e : Fin pairs.length → ℕ) :
    ((List.ofFn fun i : Fin pairs.length ↦ (pairs[i].2, e i)).map Prod.fst).sum <
      (pairs.map Prod.fst).sum := by
  rw [List.map_ofFn, List.sum_ofFn, sum_map_eq_fin_sum]; rw [sum_map_eq_fin_sum] at hgap
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hgap
  refine Finset.sum_lt_sum (fun i _ ↦ hle pairs[i] (List.getElem_mem i.isLt))
    ⟨i₀, Finset.mem_univ i₀, ?_⟩
  dsimp only [Function.comp_apply]; have := hle pairs[i₀] (List.getElem_mem i₀.isLt); omega

private lemma fstSum_ofFn_eq {pairs : List (ℕ × ℕ)} (d : Fin pairs.length → ℕ) :
    ((List.ofFn fun i : Fin pairs.length ↦ (pairs[i].1, d i)).map Prod.fst).sum =
      (pairs.map Prod.fst).sum := by
  rw [List.map_ofFn, List.sum_ofFn, sum_map_eq_fin_sum]; rfl

private lemma gapSum_ofFn_lt {pairs : List (ℕ × ℕ)} {d : Fin pairs.length → ℕ}
    (hd_le : ∀ i : Fin pairs.length, pairs[i].2 ≤ d i ∧ d i ≤ pairs[i].1)
    (hd_lt : ∃ i : Fin pairs.length, pairs[i].2 < d i) :
    ((List.ofFn fun i : Fin pairs.length ↦ (pairs[i].1, d i)).map fun p ↦ p.1 - p.2).sum <
      (pairs.map fun p ↦ p.1 - p.2).sum := by
  rw [List.map_ofFn, List.sum_ofFn, sum_map_eq_fin_sum]; obtain ⟨i₀, hi₀⟩ := hd_lt
  refine Finset.sum_lt_sum
    (fun i _ ↦ by dsimp only [Function.comp_apply]; have := hd_le i; omega)
    ⟨i₀, Finset.mem_univ i₀, by dsimp only [Function.comp_apply]; have := hd_le i₀; omega⟩

/-- The universal Aggarwal--Ram polynomial $Q_{\tau, \mathbf{p}}(X) \in \mathbb{Z}[X]$ counting
subspace pair chains of dimension pairs $\mathbf{p}$ for an endomorphism of similarity class type
$\tau$, defined by well-founded double-counting recursion on $(\sum_i m_i, \sum_i (m_i - n_i))$. -/
noncomputable def subspacePairChainPoly (τ : SimilarityClassType) (pairs : List (ℕ × ℕ)) :
    Polynomial ℤ :=
  if hAdm : (∀ p ∈ pairs, p.2 ≤ p.1 ∧ p.1 ≤ τ.totalDim) ∧
      ∀ (i : Fin pairs.length) (hi : i.1 + 1 < pairs.length),
        (pairs[i.1 + 1]'hi).1 ≤ pairs[i].2 then
    if hGap : (pairs.map fun p ↦ p.1 - p.2).sum = 0 then
      invariantFlagPoly τ (pairs.map Prod.fst)
    else
      let way2Dom : Finset (Fin pairs.length → ℕ) :=
        (Fintype.piFinset fun i : Fin pairs.length ↦ Finset.Iic pairs[i].2).filter
          fun e ↦ ∀ i : Fin pairs.length, 2 * pairs[i].2 - e i ≤ pairs[i].1
      let way1StrictDom : Finset (Fin pairs.length → ℕ) :=
        (Fintype.piFinset fun i : Fin pairs.length ↦ Finset.Icc pairs[i].2 pairs[i].1).filter
          fun d ↦ ∃ i : Fin pairs.length, pairs[i].2 < d i
      (∑ e ∈ way2Dom,
        subspacePairChainPoly τ (List.ofFn fun i : Fin pairs.length ↦ (pairs[i].2, e i)) *
          ∏ i : Fin pairs.length,
            let prevU := if hi : 0 < i.1 then (pairs[i.1 - 1]'(by omega)).2 else τ.totalDim
            QAnalogue.polyQBinom ℤ (prevU - (2 * pairs[i].2 - e i))
              (pairs[i].1 - (2 * pairs[i].2 - e i))) -
      (∑ d ∈ way1StrictDom.attach,
        subspacePairChainPoly τ (List.ofFn fun i : Fin pairs.length ↦ (pairs[i].1, d.1 i)) *
          ∏ i : Fin pairs.length,
            let nextW := if hi : i.1 + 1 < pairs.length then (pairs[i.1 + 1]'hi).1 else 0
            QAnalogue.polyQBinom ℤ (d.1 i - nextW) (pairs[i].2 - nextW))
  else 0
termination_by ((pairs.map Prod.fst).sum, (pairs.map fun p ↦ p.1 - p.2).sum)
decreasing_by
  · exact Prod.Lex.left _ _ (fstSum_ofFn_lt (fun p hp ↦ (hAdm.1 p hp).1) hGap _)
  · have hd := Finset.mem_filter.mp d.2
    have hmem : ∀ i : Fin pairs.length, pairs[i].2 ≤ d.1 i ∧ d.1 i ≤ pairs[i].1 :=
      fun i ↦ Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hd.1 i)
    rw [fstSum_ofFn_eq]; exact Prod.Lex.right _ (gapSum_ofFn_lt hmem hd.2)

@[simp] lemma subspacePairChainPoly_nil (τ : SimilarityClassType) :
    subspacePairChainPoly τ [] = 1 := by rw [subspacePairChainPoly]; simp

/-- When `pairs` is inadmissible for `τ.totalDim`, `subspacePairChainPoly τ pairs = 0`. -/
lemma subspacePairChainPoly_of_not_admissible (τ : SimilarityClassType) (pairs : List (ℕ × ℕ))
    (h : ¬ ((∀ p ∈ pairs, p.2 ≤ p.1 ∧ p.1 ≤ τ.totalDim) ∧
      ∀ (i : Fin pairs.length) (hi : i.1 + 1 < pairs.length),
        (pairs[i.1 + 1]'hi).1 ≤ pairs[i].2)) :
    subspacePairChainPoly τ pairs = 0 := by rw [subspacePairChainPoly]; split_ifs; rfl

/-- On admissible diagonal lists ($m_i = n_i$), `subspacePairChainPoly` reduces to
`invariantFlagPoly`. -/
lemma subspacePairChainPoly_of_eq (τ : SimilarityClassType) (pairs : List (ℕ × ℕ))
    (hAdm : (∀ p ∈ pairs, p.2 ≤ p.1 ∧ p.1 ≤ τ.totalDim) ∧
      ∀ (i : Fin pairs.length) (hi : i.1 + 1 < pairs.length),
        (pairs[i.1 + 1]'hi).1 ≤ pairs[i].2)
    (hdiag : ∀ p ∈ pairs, p.1 = p.2) :
    subspacePairChainPoly τ pairs = invariantFlagPoly τ (pairs.map Prod.fst) := by
  have hGap : (pairs.map fun p ↦ p.1 - p.2).sum = 0 := by
    rw [sum_map_eq_fin_sum]
    exact Finset.sum_eq_zero fun i _ ↦
      Nat.sub_eq_zero_of_le (hdiag pairs[i] (List.getElem_mem i.isLt)).le
  rw [subspacePairChainPoly]; split_ifs; rfl

/-- Unfolding equation for `subspacePairChainPoly` in the recursive case
$\sum_i (m_i - n_i) > 0$. -/
lemma subspacePairChainPoly_rec (τ : SimilarityClassType) (pairs : List (ℕ × ℕ))
    (hAdm : (∀ p ∈ pairs, p.2 ≤ p.1 ∧ p.1 ≤ τ.totalDim) ∧
      ∀ (i : Fin pairs.length) (hi : i.1 + 1 < pairs.length),
        (pairs[i.1 + 1]'hi).1 ≤ pairs[i].2)
    (hGap : (pairs.map fun p ↦ p.1 - p.2).sum ≠ 0) :
    subspacePairChainPoly τ pairs =
      (∑ e ∈ (Fintype.piFinset fun i : Fin pairs.length ↦ Finset.Iic pairs[i].2).filter
            (fun e ↦ ∀ i : Fin pairs.length, 2 * pairs[i].2 - e i ≤ pairs[i].1),
          subspacePairChainPoly τ (List.ofFn fun i : Fin pairs.length ↦ (pairs[i].2, e i)) *
            ∏ i : Fin pairs.length, QAnalogue.polyQBinom ℤ
              ((if hi : 0 < i.1 then (pairs[i.1 - 1]'(by omega)).2 else τ.totalDim) -
                (2 * pairs[i].2 - e i))
              (pairs[i].1 - (2 * pairs[i].2 - e i))) -
      (∑ d ∈ (Fintype.piFinset fun i : Fin pairs.length ↦ Finset.Icc pairs[i].2 pairs[i].1).filter
            (fun d ↦ ∃ i : Fin pairs.length, pairs[i].2 < d i),
          subspacePairChainPoly τ (List.ofFn fun i : Fin pairs.length ↦ (pairs[i].1, d i)) *
            ∏ i : Fin pairs.length, QAnalogue.polyQBinom ℤ
              (d i - if hi : i.1 + 1 < pairs.length then (pairs[i.1 + 1]'hi).1 else 0)
              (pairs[i].2 -
                if hi : i.1 + 1 < pairs.length then (pairs[i.1 + 1]'hi).1 else 0)) := by
  rw [subspacePairChainPoly]; split_ifs; dsimp only; congr 1
  exact Finset.sum_attach _ (fun d : Fin pairs.length → ℕ ↦
    subspacePairChainPoly τ (List.ofFn fun i : Fin pairs.length ↦ (pairs[i].1, d i)) *
      ∏ i : Fin pairs.length, QAnalogue.polyQBinom ℤ
        (d i - if hi : i.1 + 1 < pairs.length then (pairs[i.1 + 1]'hi).1 else 0)
        (pairs[i].2 - if hi : i.1 + 1 < pairs.length then (pairs[i.1 + 1]'hi).1 else 0))

private lemma cast_qBinom_eq_eval_polyQBinom (q n k : ℕ) :
    ((qBinom q n k : ℕ) : ℤ) = (QAnalogue.polyQBinom ℤ n k).eval (q : ℤ) := by
  rw [QAnalogue.eval_polyQBinom]
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [qBinom_succ_succ, QAnalogue.qBinom_succ_succ, Nat.cast_add, Nat.cast_mul,
        Nat.cast_pow, ih]

private lemma sigma_subtype_ext {α ι : Type} {β : Type*} {γ : Type*}
    {P : α → β → Prop} {Q : β → ι → γ → Prop}
    {a₁ a₂ : α} {b₁ : {b // P a₁ b}} {b₂ : {b // P a₂ b}}
    {c₁ : ∀ i, {s // Q b₁.1 i s}} {c₂ : ∀ i, {s // Q b₂.1 i s}}
    (ha : a₁ = a₂) (hb : b₁.1 = b₂.1) (hc : ∀ i, (c₁ i).1 = (c₂ i).1) :
    (⟨a₁, ⟨b₁, c₁⟩⟩ : Σ a, Σ b : {b // P a b}, ∀ i, {s // Q b.1 i s}) = ⟨a₂, ⟨b₂, c₂⟩⟩ := by
  subst ha; have hbeq : b₁ = b₂ := Subtype.ext hb; subst hbeq
  exact Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (funext fun i ↦ Subtype.ext (hc i)))))

private def subspacePairChainOfFnEquiv {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Δ : Module.End F V) {n : ℕ} (f : Fin n → ℕ × ℕ) :
    subspacePairChain Δ (List.ofFn f) ≃
      {U : Fin n → Submodule F V //
        (∀ i : Fin n, Module.finrank F (U i) = (f i).1 ∧
          Module.finrank F ↥(U i ⊓ (U i).comap Δ) = (f i).2) ∧
        ∀ (i : Fin n) (hi : i.1 + 1 < n),
          U ⟨i.1 + 1, hi⟩ ⊔ (U ⟨i.1 + 1, hi⟩).map Δ ≤ U i} where
  toFun := fun ⟨U, hdim, hstep⟩ ↦
    ⟨U ∘ Fin.cast List.length_ofFn.symm,
      fun i ↦ by simpa using hdim (i.cast List.length_ofFn.symm),
      fun i hi ↦ hstep (i.cast List.length_ofFn.symm) (by simpa using hi)⟩
  invFun := fun ⟨U, hdim, hstep⟩ ↦
    ⟨U ∘ Fin.cast List.length_ofFn,
      fun i ↦ by simpa [Fin.cast] using hdim (i.cast List.length_ofFn),
      fun i hi ↦ hstep (i.cast List.length_ofFn) (by simpa using hi)⟩
  left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext <| funext fun _ ↦ rfl
  right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext <| funext fun _ ↦ rfl

private def auxPairSet {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (Δ : Module.End F V) (pairs : List (ℕ × ℕ)) :
    Set ((Fin pairs.length → Submodule F V) × (Fin pairs.length → Submodule F V)) :=
  {p | (∀ i : Fin pairs.length, Module.finrank F (p.1 i) = pairs[i].1) ∧
       (∀ i : Fin pairs.length, Module.finrank F (p.2 i) = pairs[i].2) ∧
       (∀ i : Fin pairs.length, p.2 i ⊔ (p.2 i).map Δ ≤ p.1 i) ∧
       (∀ (i : Fin pairs.length) (hi : i.1 + 1 < pairs.length), p.1 ⟨i.1 + 1, hi⟩ ≤ p.2 i)}

private lemma card_auxPairSet_way1 {F V : Type*} [Field F] [_root_.Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (Δ : Module.End F V) (pairs : List (ℕ × ℕ))
    (hstep_le : ∀ (i : Fin pairs.length) (hi : i.1 + 1 < pairs.length),
      (pairs[i.1 + 1]'hi).1 ≤ pairs[i].2) :
    Nat.card (auxPairSet Δ pairs) =
      ∑ d ∈ Fintype.piFinset (fun i : Fin pairs.length ↦ Finset.Icc pairs[i].2 pairs[i].1),
        Nat.card (subspacePairChain Δ (List.ofFn fun i : Fin pairs.length ↦ (pairs[i].1, d i))) *
          ∏ i : Fin pairs.length, qBinom (Nat.card F)
            (d i - if hi : i.1 + 1 < pairs.length then (pairs[i.1 + 1]'hi).1 else 0)
            (pairs[i].2 - if hi : i.1 + 1 < pairs.length then (pairs[i.1 + 1]'hi).1 else 0) := by
  have : _root_.Finite V := Module.finite_of_finite F
  have : _root_.Finite (Submodule F V) :=
    _root_.Finite.of_injective (fun U : Submodule F V ↦ (U : Set V)) SetLike.coe_injective
  let D := Fintype.piFinset fun i : Fin pairs.length ↦ Finset.Icc pairs[i].2 pairs[i].1
  let nextW (W : Fin pairs.length → Submodule F V) (i : Fin pairs.length) :=
    if hi : i.1 + 1 < pairs.length then W ⟨i.1 + 1, hi⟩ else ⊥
  let P1 (d : D) (W : Fin pairs.length → Submodule F V) : Prop :=
    (∀ i, Module.finrank F (W i) = pairs[i].1 ∧
      Module.finrank F ↥(W i ⊓ (W i).comap Δ) = d.1 i) ∧
    ∀ (i : Fin pairs.length) (hi : i.1 + 1 < pairs.length),
      W ⟨i.1 + 1, hi⟩ ⊔ (W ⟨i.1 + 1, hi⟩).map Δ ≤ W i
  let e1 : auxPairSet Δ pairs ≃
      Σ d : D, Σ W : {W // P1 d W}, ∀ i : Fin pairs.length,
        {S : Submodule F V // nextW W.1 i ≤ S ∧ S ≤ W.1 i ⊓ (W.1 i).comap Δ ∧
          Module.finrank F S = pairs[i].2} :=
    { toFun := fun p ↦
        let W := p.1.1; let U := p.1.2
        ⟨⟨fun i ↦ Module.finrank F ↥(W i ⊓ (W i).comap Δ),
          Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr
            ⟨p.2.2.1 i ▸ Submodule.finrank_mono
                ((sup_map_le_iff_le_inf_comap Δ _ _).mp (p.2.2.2.1 i)),
             p.2.1 i ▸ Submodule.finrank_mono (inf_le_left : W i ⊓ (W i).comap Δ ≤ W i)⟩⟩,
          ⟨W, fun i ↦ ⟨p.2.1 i, rfl⟩, fun i hi ↦
            (sup_le_sup (p.2.2.2.2 i hi) (Submodule.map_mono (p.2.2.2.2 i hi))).trans
              (p.2.2.2.1 i)⟩,
          fun i ↦ ⟨U i, by dsimp [nextW]; split_ifs with hi; exacts [p.2.2.2.2 i hi, bot_le],
            (sup_map_le_iff_le_inf_comap Δ _ _).mp (p.2.2.2.1 i), p.2.2.1 i⟩⟩
      invFun := fun x ↦
        ⟨(x.2.1.1, fun i ↦ (x.2.2 i).1), fun i ↦ (x.2.1.2.1 i).1, fun i ↦ (x.2.2 i).2.2.2,
          fun i ↦ (sup_map_le_iff_le_inf_comap Δ _ _).mpr (x.2.2 i).2.2.1,
          fun i hi ↦ by simpa [nextW, hi] using (x.2.2 i).2.1⟩
      left_inv := fun ⟨(_, _), _, _, _, _⟩ ↦ Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun ⟨_, W, _⟩ ↦ by
        dsimp only
        refine sigma_subtype_ext (P := P1)
          (Q := fun W i S ↦ nextW W i ≤ S ∧ S ≤ W i ⊓ (W i).comap Δ ∧
            Module.finrank F S = pairs[i].2) ?_ rfl fun _ ↦ rfl
        exact Subtype.ext <| funext fun i ↦ (W.2.1 i).2 }
  rw [Nat.card_congr e1, Nat.card_sigma, ← Finset.sum_coe_sort D]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  let : Fintype {W // P1 d W} := Fintype.ofFinite _
  rw [Nat.card_sigma]
  have hfib : ∀ W : {W // P1 d W},
      Nat.card (∀ i : Fin pairs.length,
        {S : Submodule F V // nextW W.1 i ≤ S ∧ S ≤ W.1 i ⊓ (W.1 i).comap Δ ∧
          Module.finrank F S = pairs[i].2}) =
        ∏ i : Fin pairs.length, qBinom (Nat.card F)
          (d.1 i - if hi : i.1 + 1 < pairs.length then (pairs[i.1 + 1]'hi).1 else 0)
          (pairs[i].2 - if hi : i.1 + 1 < pairs.length then (pairs[i.1 + 1]'hi).1 else 0) := by
    intro W; rw [Nat.card_pi]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hnext_le : nextW W.1 i ≤ W.1 i ⊓ (W.1 i).comap Δ := by
      dsimp only [nextW]; split_ifs with hi
      exacts [(sup_map_le_iff_le_inf_comap Δ _ _).mp (W.2.2 i hi), bot_le]
    have hnext_dim : Module.finrank F (nextW W.1 i) =
        if hi : i.1 + 1 < pairs.length then (pairs[i.1 + 1]'hi).1 else 0 := by
      by_cases hi : i.1 + 1 < pairs.length
      · rw [show nextW W.1 i = W.1 ⟨i.1 + 1, hi⟩ by simp [nextW, hi], dite_eq_left hi]
        exact (W.2.1 ⟨i.1 + 1, hi⟩).1
      · rw [show nextW W.1 i = ⊥ by simp [nextW, hi], dite_eq_right hi, finrank_bot]
    have hle : (if hi : i.1 + 1 < pairs.length then (pairs[i.1 + 1]'hi).1 else 0) ≤ pairs[i].2 := by
      split_ifs with hi; exacts [hstep_le i hi, Nat.zero_le _]
    have hc := Submodule.natCard_le_and_le_and_finrank_eq hnext_le
      (pairs[i].2 - if hi : i.1 + 1 < pairs.length then (pairs[i.1 + 1]'hi).1 else 0)
    rwa [(W.2.1 i).2, hnext_dim, Nat.add_sub_cancel' hle] at hc
  simp_rw [hfib]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    Nat.card_congr (subspacePairChainOfFnEquiv Δ (fun i : Fin pairs.length ↦ (pairs[i].1, d.1 i)))]

private lemma card_auxPairSet_way2 {F V : Type*} [Field F] [_root_.Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (Δ : Module.End F V) (pairs : List (ℕ × ℕ)) :
    Nat.card (auxPairSet Δ pairs) =
      ∑ e ∈ (Fintype.piFinset fun i : Fin pairs.length ↦ Finset.Iic pairs[i].2).filter
            (fun e ↦ ∀ i : Fin pairs.length, 2 * pairs[i].2 - e i ≤ pairs[i].1),
        Nat.card (subspacePairChain Δ (List.ofFn fun i : Fin pairs.length ↦ (pairs[i].2, e i))) *
          ∏ i : Fin pairs.length, qBinom (Nat.card F)
            ((if hi : 0 < i.1 then (pairs[i.1 - 1]'(by omega)).2 else Module.finrank F V) -
              (2 * pairs[i].2 - e i))
            (pairs[i].1 - (2 * pairs[i].2 - e i)) := by
  have : _root_.Finite V := Module.finite_of_finite F
  have : _root_.Finite (Submodule F V) :=
    _root_.Finite.of_injective (fun U : Submodule F V ↦ (U : Set V)) SetLike.coe_injective
  let E := (Fintype.piFinset fun i : Fin pairs.length ↦ Finset.Iic pairs[i].2).filter
    fun e ↦ ∀ i : Fin pairs.length, 2 * pairs[i].2 - e i ≤ pairs[i].1
  let prevU (U : Fin pairs.length → Submodule F V) (i : Fin pairs.length) :=
    if hi : 0 < i.1 then U ⟨i.1 - 1, by omega⟩ else ⊤
  let P2 (e : E) (U : Fin pairs.length → Submodule F V) : Prop :=
    (∀ i, Module.finrank F (U i) = pairs[i].2 ∧
      Module.finrank F ↥(U i ⊓ (U i).comap Δ) = e.1 i) ∧
    ∀ (i : Fin pairs.length) (hi : i.1 + 1 < pairs.length),
      U ⟨i.1 + 1, hi⟩ ⊔ (U ⟨i.1 + 1, hi⟩).map Δ ≤ U i
  let e2 : auxPairSet Δ pairs ≃
      Σ e : E, Σ U : {U // P2 e U}, ∀ i : Fin pairs.length,
        {S : Submodule F V // U.1 i ⊔ (U.1 i).map Δ ≤ S ∧ S ≤ prevU U.1 i ∧
          Module.finrank F S = pairs[i].1} :=
    { toFun := fun p ↦
        let W := p.1.1; let U := p.1.2
        ⟨⟨fun i ↦ Module.finrank F ↥(U i ⊓ (U i).comap Δ),
          Finset.mem_filter.mpr
            ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Iic.mpr
              (p.2.2.1 i ▸ Submodule.finrank_mono (inf_le_left : U i ⊓ (U i).comap Δ ≤ U i)),
             fun i ↦ by
              dsimp only; have hid := finrank_sup_map_add_finrank_inf_comap Δ (U i)
              have hle : Module.finrank F ↥(U i ⊔ (U i).map Δ) ≤ Module.finrank F (W i) :=
                Submodule.finrank_mono (p.2.2.2.1 i)
              rw [p.2.2.1 i] at hid; rw [p.2.1 i] at hle; omega⟩⟩,
          ⟨U, fun i ↦ ⟨p.2.2.1 i, rfl⟩, fun i hi ↦
            (p.2.2.2.1 ⟨i.1 + 1, hi⟩).trans (p.2.2.2.2 i hi)⟩,
          fun i ↦ ⟨W i, p.2.2.2.1 i, by
            dsimp only [prevU]; split_ifs with hi
            · have heq : (⟨(⟨i.1 - 1, by omega⟩ : Fin pairs.length).1 + 1, by dsimp; omega⟩ :
                  Fin pairs.length) = i := Fin.ext (by dsimp; omega)
              simpa [heq] using p.2.2.2.2 ⟨i.1 - 1, by omega⟩ (by dsimp; omega)
            · exact le_top,
            p.2.1 i⟩⟩
      invFun := fun x ↦
        ⟨(fun i ↦ (x.2.2 i).1, x.2.1.1), fun i ↦ (x.2.2 i).2.2.2, fun i ↦ (x.2.1.2.1 i).1,
          fun i ↦ (x.2.2 i).2.1, fun i hi ↦ by
            have heq : (⟨(⟨i.1 + 1, hi⟩ : Fin pairs.length).1 - 1, by omega⟩ :
                Fin pairs.length) = i := Fin.ext (by simp)
            simpa [prevU, Nat.succ_pos i.1, heq] using (x.2.2 ⟨i.1 + 1, hi⟩).2.2.1⟩
      left_inv := fun ⟨(_, _), _, _, _, _⟩ ↦ Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun ⟨_, U, _⟩ ↦ by
        dsimp only
        refine sigma_subtype_ext (P := P2)
          (Q := fun U i S ↦ U i ⊔ (U i).map Δ ≤ S ∧ S ≤ prevU U i ∧
            Module.finrank F S = pairs[i].1) ?_ rfl fun _ ↦ rfl
        exact Subtype.ext <| funext fun i ↦ (U.2.1 i).2 }
  rw [Nat.card_congr e2, Nat.card_sigma, ← Finset.sum_coe_sort E]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  let : Fintype {U // P2 e U} := Fintype.ofFinite _
  rw [Nat.card_sigma]
  have hfib : ∀ U : {U // P2 e U},
      Nat.card (∀ i : Fin pairs.length,
        {S : Submodule F V // U.1 i ⊔ (U.1 i).map Δ ≤ S ∧ S ≤ prevU U.1 i ∧
          Module.finrank F S = pairs[i].1}) =
        ∏ i : Fin pairs.length, qBinom (Nat.card F)
          ((if hi : 0 < i.1 then (pairs[i.1 - 1]'(by omega)).2 else Module.finrank F V) -
            (2 * pairs[i].2 - e.1 i))
          (pairs[i].1 - (2 * pairs[i].2 - e.1 i)) := by
    intro U; rw [Nat.card_pi]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsup_dim : Module.finrank F ↥(U.1 i ⊔ (U.1 i).map Δ) = 2 * pairs[i].2 - e.1 i := by
      have hid := finrank_sup_map_add_finrank_inf_comap Δ (U.1 i)
      rw [(U.2.1 i).1, (U.2.1 i).2] at hid; omega
    have hsup_le : U.1 i ⊔ (U.1 i).map Δ ≤ prevU U.1 i := by
      dsimp only [prevU]; split_ifs with hi
      · have heq : (⟨(⟨i.1 - 1, by omega⟩ : Fin pairs.length).1 + 1, by dsimp; omega⟩ :
            Fin pairs.length) = i := Fin.ext (by dsimp; omega)
        simpa [heq] using U.2.2 ⟨i.1 - 1, by omega⟩ (by dsimp; omega)
      · exact le_top
    have hprev_dim : Module.finrank F (prevU U.1 i) =
        if hi : 0 < i.1 then (pairs[i.1 - 1]'(by omega)).2 else Module.finrank F V := by
      by_cases hi : 0 < i.1
      · rw [show prevU U.1 i = U.1 ⟨i.1 - 1, by omega⟩ by simp [prevU, hi], dite_eq_left hi]
        exact (U.2.1 ⟨i.1 - 1, by omega⟩).1
      · rw [show prevU U.1 i = ⊤ by simp [prevU, hi], dite_eq_right hi, finrank_top]
    have hc := Submodule.natCard_le_and_le_and_finrank_eq hsup_le
      (pairs[i].1 - (2 * pairs[i].2 - e.1 i))
    rwa [hprev_dim, hsup_dim, Nat.add_sub_cancel' ((Finset.mem_filter.mp e.2).2 i)] at hc
  simp_rw [hfib]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    Nat.card_congr (subspacePairChainOfFnEquiv Δ (fun i : Fin pairs.length ↦ (pairs[i].2, e.1 i)))]

/-- **Aggarwal--Ram Polynomiality Theorem for Subspace Pair Chains**: over a finite field $F$ and a
finite-dimensional vector space $V$, for any endomorphism $\Delta \in \mathrm{End}_F(V)$ with
similarity class type $\tau$ and any dimension-pair list `pairs`, the number of subspace pair
chains equals `(subspacePairChainPoly τ pairs).eval (Fintype.card F)`. -/
theorem card_subspacePairChain_eq_eval {F V : Type*} [Field F] [Fintype F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (Δ : Module.End F V) {τ : SimilarityClassType} (hτ : HasSimilarityClassType Δ τ)
    (pairs : List (ℕ × ℕ)) :
    (Nat.card (subspacePairChain Δ pairs) : ℤ) =
      (subspacePairChainPoly τ pairs).eval (Fintype.card F : ℤ) := by
  have hN : τ.totalDim = Module.finrank F V := totalDim_eq_finrank_of_hasSimilarityClassType hτ
  have hwf : WellFounded (Prod.Lex (· < ·) (· < ·) : ℕ × ℕ → ℕ × ℕ → Prop) :=
    WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf
  induction pairs using
    (InvImage.wf (fun ps : List (ℕ × ℕ) ↦
      ((ps.map Prod.fst).sum, (ps.map fun p ↦ p.1 - p.2).sum)) hwf).induction with
  | h pairs ih =>
    by_cases hAdm : (∀ p ∈ pairs, p.2 ≤ p.1 ∧ p.1 ≤ τ.totalDim) ∧
        ∀ (i : Fin pairs.length) (hi : i.1 + 1 < pairs.length),
          (pairs[i.1 + 1]'hi).1 ≤ pairs[i].2
    · by_cases hGap : (pairs.map fun p ↦ p.1 - p.2).sum = 0
      · have hdiag : ∀ p ∈ pairs, p.1 = p.2 := fun p hp ↦ by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
          have hsum0 : ∑ j : Fin pairs.length, (pairs[j].1 - pairs[j].2) = 0 :=
            (sum_map_eq_fin_sum pairs fun p ↦ p.1 - p.2).symm.trans hGap
          have hsub0 : pairs[i].1 - pairs[i].2 = 0 :=
            (Finset.sum_eq_zero_iff.mp hsum0) ⟨i, hi⟩ (Finset.mem_univ _)
          have := (hAdm.1 pairs[i] (List.getElem_mem hi)).1; omega
        rw [subspacePairChainPoly_of_eq τ pairs hAdm hdiag,
          Nat.card_congr (subspacePairChainEquivInvariantFlags Δ hdiag)]
        exact card_invariantFlags_eq_eval_invariantFlagPoly Δ hτ (pairs.map Prod.fst)
      · let D := Fintype.piFinset fun i : Fin pairs.length ↦ Finset.Icc pairs[i].2 pairs[i].1
        let d0 : Fin pairs.length → ℕ := fun i ↦ pairs[i].2
        let L1 (d : Fin pairs.length → ℕ) := List.ofFn fun i : Fin pairs.length ↦ (pairs[i].1, d i)
        let L2 (e : Fin pairs.length → ℕ) := List.ofFn fun i : Fin pairs.length ↦ (pairs[i].2, e i)
        let nW (i : Fin pairs.length) :=
          if hi : i.1 + 1 < pairs.length then (pairs[i.1 + 1]'hi).1 else 0
        let pU (i : Fin pairs.length) :=
          if hi : 0 < i.1 then (pairs[i.1 - 1]'(by omega)).2 else τ.totalDim
        have hd0 : d0 ∈ D := Fintype.mem_piFinset.mpr fun i ↦
          Finset.mem_Icc.mpr ⟨le_rfl, (hAdm.1 pairs[i] (List.getElem_mem i.isLt)).1⟩
        have hDerase : D.erase d0 = D.filter fun d ↦ ∃ i : Fin pairs.length, pairs[i].2 < d i := by
          ext d; simp only [Finset.mem_erase, Finset.mem_filter]
          refine ⟨fun ⟨hne, hd⟩ ↦ ⟨hd, ?_⟩, fun ⟨hd, i, hi⟩ ↦ ⟨fun heq ↦ by
            have hdi : d i = pairs[i].2 := congrFun heq i; omega, hd⟩⟩
          by_contra hnot; push Not at hnot; apply hne; funext i
          exact le_antisymm (hnot i) (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hd i)).1
        have hL1_d0 : (List.ofFn fun i : Fin pairs.length ↦ (pairs[i].1, d0 i)) = pairs :=
          List.ext_getElem (by simp) fun i h1 h2 ↦ by simp [d0]
        have hway1 : (Nat.card (auxPairSet Δ pairs) : ℤ) =
            (Nat.card (subspacePairChain Δ pairs) : ℤ) +
            (∑ d ∈ D.filter (fun d ↦ ∃ i : Fin pairs.length, pairs[i].2 < d i),
              subspacePairChainPoly τ (L1 d) *
                ∏ i : Fin pairs.length,
                  QAnalogue.polyQBinom ℤ (d i - nW i) (pairs[i].2 - nW i)).eval
              (Fintype.card F : ℤ) := by
          rw [card_auxPairSet_way1 Δ pairs hAdm.2, ← Finset.add_sum_erase _ _ hd0, hDerase, hL1_d0,
            Finset.prod_eq_one (fun i _ ↦ qBinom_self _ _), mul_one, Nat.cast_add, Nat.cast_sum]
          simp only [← Polynomial.coe_evalRingHom, map_sum, map_mul, map_prod]
          simp only [Polynomial.coe_evalRingHom]
          congr 1; refine Finset.sum_congr rfl fun d hd ↦ ?_
          have hd' := Finset.mem_filter.mp hd
          have hmem : ∀ i, pairs[i].2 ≤ d i ∧ d i ≤ pairs[i].1 :=
            fun i ↦ Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hd'.1 i)
          have hlt : Prod.Lex (· < ·) (· < ·)
              (((L1 d).map Prod.fst).sum, ((L1 d).map fun p ↦ p.1 - p.2).sum)
              ((pairs.map Prod.fst).sum, (pairs.map fun p ↦ p.1 - p.2).sum) :=
            fstSum_ofFn_eq d ▸ Prod.Lex.right _ (gapSum_ofFn_lt hmem hd'.2)
          rw [Nat.cast_mul, ih _ hlt, Nat.cast_prod]
          congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [Nat.card_eq_fintype_card, cast_qBinom_eq_eval_polyQBinom]
        have hway2 : (Nat.card (auxPairSet Δ pairs) : ℤ) =
            (∑ e ∈ (Fintype.piFinset fun i : Fin pairs.length ↦ Finset.Iic pairs[i].2).filter
                (fun e ↦ ∀ i : Fin pairs.length, 2 * pairs[i].2 - e i ≤ pairs[i].1),
              subspacePairChainPoly τ (L2 e) *
                ∏ i : Fin pairs.length, QAnalogue.polyQBinom ℤ
                  (pU i - (2 * pairs[i].2 - e i)) (pairs[i].1 - (2 * pairs[i].2 - e i))).eval
              (Fintype.card F : ℤ) := by
          rw [card_auxPairSet_way2 Δ pairs, Nat.cast_sum]
          simp only [← Polynomial.coe_evalRingHom, map_sum, map_mul, map_prod]
          simp only [Polynomial.coe_evalRingHom]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [Nat.cast_mul, ih _ (Prod.Lex.left _ _
            (fstSum_ofFn_lt (fun p hp ↦ (hAdm.1 p hp).1) hGap e)), Nat.cast_prod]
          congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [← hN, Nat.card_eq_fintype_card, cast_qBinom_eq_eval_polyQBinom]
        rw [subspacePairChainPoly_rec τ pairs hAdm hGap, Polynomial.eval_sub]; linarith
    · rw [subspacePairChainPoly_of_not_admissible τ pairs hAdm, Polynomial.eval_zero]
      have hempty : subspacePairChain Δ pairs = ∅ := by
        by_cases h1 : ∀ p ∈ pairs, p.2 ≤ p.1 ∧ p.1 ≤ τ.totalDim
        · have h2 : ¬ ∀ (i : Fin pairs.length) (hi : i.1 + 1 < pairs.length),
              (pairs[i.1 + 1]'hi).1 ≤ pairs[i].2 := fun h2 ↦ hAdm ⟨h1, h2⟩
          push Not at h2; exact subspacePairChain_eq_empty_of_step_lt Δ h2
        · push Not at h1
          obtain ⟨p, hp, hbad⟩ := h1
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
          by_cases hlt : pairs[i].1 < pairs[i].2
          · exact subspacePairChain_eq_empty_of_lt Δ ⟨⟨i, hi⟩, hlt⟩
          · exact subspacePairChain_eq_empty_of_finrank_lt Δ
              ⟨⟨i, hi⟩, by rw [← hN]; exact hbad (by omega)⟩
      rw [hempty]; simp

end AggarwalRamPolynomial

section ConcreteWitnesses

/-- Concrete diagonal witness over $\mathbb{F}_2^2$: the zero endomorphism has $3$ subspace pair
chains of type `[(1, 1)]` (all three lines in $\mathbb{F}_2^2$). -/
theorem natCard_subspacePairChain_zero_zmod_two_fin_two_diag :
    Nat.card (subspacePairChain (0 : Module.End (ZMod 2) (Fin 2 → ZMod 2)) [(1, 1)]) = 3 := by
  rw [Nat.card_congr (subspacePairChainEquivInvariantFlags
      (0 : Module.End (ZMod 2) (Fin 2 → ZMod 2)) (pairs := [(1, 1)]) (by simp))]
  exact natCard_invariantFlags_zero_zmod_two_fin_two

/-- Concrete off-diagonal vanishing witness over $\mathbb{F}_2^2$: the zero endomorphism has no
subspace pair chains of type `[(1, 0)]`, because every subspace is $0$-invariant. -/
theorem natCard_subspacePairChain_zero_zmod_two_fin_two_offdiag :
    Nat.card (subspacePairChain (0 : Module.End (ZMod 2) (Fin 2 → ZMod 2)) [(1, 0)]) = 0 := by
  have hempty : subspacePairChain (0 : Module.End (ZMod 2) (Fin 2 → ZMod 2)) [(1, 0)] = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; rintro U ⟨hdim, _⟩
    have h1 := (hdim 0).1; have h2 := (hdim 0).2
    rw [(finrank_inf_comap_eq_finrank_iff
      (0 : Module.End (ZMod 2) (Fin 2 → ZMod 2)) (U 0)).mpr (by simp), h1] at h2
    simp at h2
  rw [hempty]; simp

/-- Concrete non-invariant witness over $\mathbb{F}_2^2$: the regular nilpotent shift
$\Delta(x_0, x_1) = (x_1, 0)$ has exactly $2$ subspace pair chains of type `[(1, 0)]` (the two
non-invariant lines among the $3$ lines of $\mathbb{F}_2^2$). -/
theorem natCard_subspacePairChain_nilpotent_zmod_two_fin_two :
    let Δ : Module.End (ZMod 2) (Fin 2 → ZMod 2) :=
      { toFun := fun v i ↦ if i = 0 then v 1 else 0
        map_add' := fun u v ↦ funext fun i ↦ by fin_cases i <;> simp
        map_smul' := fun c v ↦ funext fun i ↦ by fin_cases i <;> simp }
    Nat.card (subspacePairChain Δ [(1, 0)]) = 2 := by
  intro Δ
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker Δ) = 1 := by
    let e : LinearMap.ker Δ ≃ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v ↦ v.1 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun c ↦ ⟨fun i ↦ if i = 0 then c else 0, by ext i; fin_cases i <;> simp [Δ]⟩
        left_inv := fun ⟨v, hv⟩ ↦ Subtype.ext <| funext fun i ↦ by
          have hv0 : v 1 = 0 := by simpa [Δ] using congrFun hv 0
          fin_cases i <;> simp [hv0]
        right_inv := fun _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_self]
  have hinv_iff : ∀ W : Submodule (ZMod 2) (Fin 2 → ZMod 2),
      Module.finrank (ZMod 2) W = 1 → (W.map Δ ≤ W ↔ W = LinearMap.ker Δ) := by
    intro W hW
    refine ⟨fun hinv ↦ ?_, fun hEq ↦ by
      rw [hEq]; rintro _ ⟨v, hv, rfl⟩; rw [LinearMap.mem_ker.mp hv]; exact Submodule.zero_mem _⟩
    refine Submodule.eq_of_le_of_finrank_eq (fun v hv ↦ ?_) (by rw [hW, hker_dim])
    by_contra hne
    have hD2v : Δ (Δ v) = 0 := by ext i; fin_cases i <;> simp [Δ]
    have hli : LinearIndependent (ZMod 2) ![v, Δ v] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hsum : g 0 • v + g 1 • Δ v = 0 := by simpa [Fin.sum_univ_two] using hg
      have happly := congrArg Δ hsum
      simp only [map_add, map_smul, hD2v, smul_zero, add_zero, map_zero] at happly
      have hg0 : g 0 = 0 := (smul_eq_zero.mp happly).resolve_right hne
      rw [hg0, zero_smul, zero_add] at hsum
      have hg1 : g 1 = 0 := (smul_eq_zero.mp hsum).resolve_right hne
      intro i; fin_cases i <;> assumption
    have hle := Submodule.finrank_mono (Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩; fin_cases i; exacts [hv, hinv ⟨v, hv, rfl⟩] :
        Set.range ![v, Δ v] ⊆ (W : Set _)))
    rw [finrank_span_eq_card hli, Fintype.card_fin, hW] at hle; omega
  let e : subspacePairChain Δ [(1, 0)] ≃
      {W : Submodule (ZMod 2) (Fin 2 → ZMod 2) //
        Module.finrank (ZMod 2) W = 1 ∧ W ≠ LinearMap.ker Δ} :=
    { toFun := fun ⟨U, hdim, _⟩ ↦
        ⟨U 0, (hdim 0).1, fun hEq ↦ by
          have h := (hdim 0).2
          rw [(finrank_inf_comap_eq_finrank_iff Δ (U 0)).mpr
            ((hinv_iff (U 0) (hdim 0).1).mpr hEq), (hdim 0).1] at h
          simp at h⟩
      invFun := fun ⟨W, hW, hne⟩ ↦
        ⟨fun _ ↦ W, fun i ↦ by
          fin_cases i; refine ⟨hW, ?_⟩; change Module.finrank (ZMod 2) ↥(W ⊓ W.comap Δ) = 0
          have hle := Submodule.finrank_mono (inf_le_left : W ⊓ W.comap Δ ≤ W)
          have hnot : Module.finrank (ZMod 2) ↥(W ⊓ W.comap Δ) ≠ Module.finrank (ZMod 2) W :=
            fun heq ↦ hne ((hinv_iff W hW).mp ((finrank_inf_comap_eq_finrank_iff Δ W).mp heq))
          omega,
          fun i hi ↦ by fin_cases i; simp at hi⟩
      left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext <| funext fun i ↦ by fin_cases i; rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  classical
  let S := Finset.univ.filter fun W : Submodule (ZMod 2) (Fin 2 → ZMod 2) ↦
    Module.finrank (ZMod 2) W = 1
  have hcard_all : S.card = 3 := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      Submodule.natCard_finrank_eq (F := ZMod 2) (V := Fin 2 → ZMod 2) 1,
      Nat.card_zmod, Module.finrank_fin_fun]; decide
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype,
    show Finset.univ.filter (fun W : Submodule (ZMod 2) (Fin 2 → ZMod 2) ↦
        Module.finrank (ZMod 2) W = 1 ∧ W ≠ LinearMap.ker Δ) = S.erase (LinearMap.ker Δ) by
      ext W; simp [S, and_comm],
    Finset.card_erase_of_mem (by simp [S, hker_dim]), hcard_all]

end ConcreteWitnesses

end Module.End
