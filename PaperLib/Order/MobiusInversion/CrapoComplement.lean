module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.ModularLattice

/-!
# Crapo's Complementation Theorem and Modular–Distributive Möbius Dichotomies

This module formalizes relative complement sets, restricted Weisner cancellation, Crapo's
complementation theorem, vanishing of the Möbius function on non-complemented intervals, antichain
and modular diagonal reductions, Rota's distributive-lattice Möbius dichotomy, and sharpness
witnesses on the five-element non-modular pentagon lattice $N_5$ and modular diamond lattice $M_3$:

1. **Relative complements (`Finset.relComplFinset`) and relative atoms (`Finset.relAtomFinset`)**:
   symmetry, endpoint and off-interval evaluations, `IsCompl` characterization in bounded lattices,
   covering characterization, `OrderDual` transport, and `OrderIso` invariance.
2. **Restricted Weisner cancellation and Crapo's complementation theorem**: lower and upper
   restricted Weisner identities and interval/bounded Crapo double-sum formulas over any `[Ring 𝕜]`.
3. **Non-complemented vanishing and antichain–modular diagonal reduction**: vanishing of $\mu$ and
   `eulerChar` without complements, antichain diagonal collapse, and modularity of relative
   complement antichains.
4. **Rota's distributive-lattice Möbius dichotomy**: complement uniqueness (`≤ 1`), closed formula
   $\mu(u, v) = (-1)^{|\mathrm{Atoms}(u, v)|}$ on relatively complemented intervals (else $0$),
   integer trichotomy $\{-1, 0, 1\}$, and sharp non-vanishing biconditional over $\mathbb{Z}$.
5. **Sharpness witnesses (`Order.CrapoPentagon`, `Order.CrapoDiamond`)**: non-antichain complements
   and failure of the modular diagonal formula on $N_5$, and non-unique complements with
   $\mu_{\mathbb{Z}}(\bot, \top) = 2 \notin \{-1, 0, 1\}$ on $M_3$.

## Main declarations

- `Finset.relComplFinset`, `Finset.mem_relComplFinset`, `Finset.mem_relComplFinset_comm`,
  `Finset.relComplFinset_self_left`, `Finset.relComplFinset_self_right`,
  `Finset.mem_relComplFinset_bot_top`, `Finset.relComplFinset_toDual`,
  `OrderIso.map_relComplFinset`
- `Finset.relAtomFinset`, `Finset.mem_relAtomFinset`, `Finset.relAtomFinset_self`,
  `OrderIso.map_relAtomFinset`
- `IncidenceAlgebra.sum_Icc_filter_sup_eq_mu_of_lt_inf`,
  `IncidenceAlgebra.sum_Icc_filter_inf_eq_mu_of_sup_lt`,
  `IncidenceAlgebra.mu_eq_sum_relComplFinset`, `IncidenceAlgebra.mu_bot_top_eq_sum_relComplFinset`,
  `IncidenceAlgebra.eulerChar_eq_sum_relComplFinset`
- `IncidenceAlgebra.mu_eq_zero_of_relComplFinset_eq_empty`,
  `IncidenceAlgebra.eulerChar_eq_zero_of_not_complementedLattice`,
  `IncidenceAlgebra.complementedLattice_of_eulerChar_ne_zero`,
  `IncidenceAlgebra.mu_eq_sum_relComplFinset_of_isAntichain`, `Finset.isAntichain_relComplFinset`,
  `IncidenceAlgebra.mu_eq_sum_relComplFinset_of_isModularLattice`,
  `IncidenceAlgebra.eulerChar_eq_sum_relComplFinset_of_isModularLattice`
- `Finset.card_relComplFinset_le_one`, `IncidenceAlgebra.mu_eq_neg_one_pow_card_relAtomFinset`,
  `IncidenceAlgebra.mu_distribLattice_apply`, `IncidenceAlgebra.mu_int_mem_of_distribLattice`,
  `IncidenceAlgebra.mu_int_ne_zero_iff_relComplFinset_nonempty`
- `Order.CrapoPentagon`, `Order.CrapoDiamond`
-/

@[expose] public section

open Finset OrderDual IncidenceAlgebra

/-! ### 1. Relative Complement Sets and Relative Atom Sets -/

namespace Finset

section RelCompl
variable {α : Type*} [Lattice α] [LocallyFiniteOrder α] [DecidableEq α]

/-- The finite set $\mathrm{Compl}_{[u, v]}(t) = \{x \in [u, v] \mid x \sqcap t = u \wedge
x \sqcup t = v\}$ of relative complements of $t$ inside $[u, v]$ in a locally finite lattice. -/
def relComplFinset (u v t : α) : Finset α :=
  (Icc u v).filter (fun x ↦ x ⊓ t = u ∧ x ⊔ t = v)

/-- Definitional expansion of `Finset.relComplFinset`. -/
lemma relComplFinset_def (u v t : α) :
    relComplFinset u v t = (Icc u v).filter (fun x ↦ x ⊓ t = u ∧ x ⊔ t = v) := rfl

/-- Membership characterization for `Finset.relComplFinset`: $x \in \mathrm{Compl}_{[u, v]}(t)$
if and only if $x \in [u, v]$, $x \sqcap t = u$, and $x \sqcup t = v$. -/
@[simp, grind =]
lemma mem_relComplFinset {u v t x : α} :
    x ∈ relComplFinset u v t ↔ x ∈ Icc u v ∧ x ⊓ t = u ∧ x ⊔ t = v := mem_filter

/-- Symmetry of relative complementation inside $[u, v]$: $x$ is a relative complement of
$t \in [u, v]$ if and only if $t$ is a relative complement of $x \in [u, v]$. -/
theorem mem_relComplFinset_comm {u v t x : α} :
    x ∈ relComplFinset u v t ∧ t ∈ Icc u v ↔ t ∈ relComplFinset u v x ∧ x ∈ Icc u v := by
  simp only [mem_relComplFinset, inf_comm, sup_comm]
  tauto

/-- On any nonempty interval $u \le v$, the unique relative complement of $u$ is $\{v\}$. -/
@[simp]
theorem relComplFinset_self_left {u v : α} (huv : u ≤ v) :
    relComplFinset u v u = {v} := by
  ext x
  simp only [mem_relComplFinset, mem_Icc, mem_singleton]
  refine ⟨fun ⟨⟨hux, _⟩, _, hxsup⟩ ↦ ?_, ?_⟩
  · rwa [sup_eq_left.2 hux] at hxsup
  · rintro rfl; exact ⟨⟨huv, le_rfl⟩, inf_eq_right.2 huv, sup_eq_left.2 huv⟩

/-- On any nonempty interval $u \le v$, the unique relative complement of $v$ is $\{u\}$. -/
@[simp]
theorem relComplFinset_self_right {u v : α} (huv : u ≤ v) :
    relComplFinset u v v = {u} := by
  ext x
  simp only [mem_relComplFinset, mem_Icc, mem_singleton]
  refine ⟨fun ⟨⟨_, hxv⟩, hxinf, _⟩ ↦ ?_, ?_⟩
  · rwa [inf_eq_left.2 hxv] at hxinf
  · rintro rfl; exact ⟨⟨le_rfl, huv⟩, inf_eq_left.2 huv, sup_eq_right.2 huv⟩

/-- When $u \not\le v$, the interval $[u, v]$ is empty and admits no relative complements. -/
theorem relComplFinset_eq_empty_of_not_le {u v : α} (h : ¬ u ≤ v) (t : α) :
    relComplFinset u v t = ∅ := by
  rw [relComplFinset_def, Icc_eq_empty h, filter_empty]

/-- In a bounded locally finite lattice, relative complements in $[\bot, \top]$ coincide with
global lattice complements (`IsCompl`). -/
@[grind =]
theorem mem_relComplFinset_bot_top [BoundedOrder α] {t x : α} :
    x ∈ relComplFinset (⊥ : α) ⊤ t ↔ IsCompl x t := by
  simp [mem_relComplFinset, isCompl_iff, disjoint_iff, codisjoint_iff]

/-- Order duality transports $\mathrm{Compl}_{[u, v]}(t)$ onto $\mathrm{Compl}_{[v, u]}(t)$ in
$\alpha^{\mathrm{op}}$. -/
theorem relComplFinset_toDual (u v t : α) :
    relComplFinset (toDual v) (toDual u) (toDual t) =
      (relComplFinset u v t).map toDual.toEmbedding := by
  ext x
  rw [mem_relComplFinset, mem_Icc, mem_map_equiv, toDual_symm_eq, mem_relComplFinset, mem_Icc,
    toDual_le, le_toDual, ← ofDual.injective.eq_iff (a := x ⊓ toDual t),
    ← ofDual.injective.eq_iff (a := x ⊔ toDual t), _root_.ofDual_inf, _root_.ofDual_sup,
    ofDual_toDual, ofDual_toDual, ofDual_toDual]
  tauto

/-- Order duality transports $\mathrm{Compl}_{[u, v]}(t)$ in $\alpha^{\mathrm{op}}$ onto
$\mathrm{Compl}_{[v, u]}(t)$ in $\alpha$. -/
theorem relComplFinset_ofDual (u v t : αᵒᵈ) :
    relComplFinset (ofDual v) (ofDual u) (ofDual t) =
      (relComplFinset u v t).map ofDual.toEmbedding :=
  relComplFinset_toDual (α := αᵒᵈ) u v t

end RelCompl

section RelAtom
variable {α : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

/-- The computable finite set $\mathrm{Atoms}(u, v) = \{x \in (u, v] \mid (u, x) = \emptyset\}$ of
relative atoms (elements covering $u$) inside $[u, v]$. -/
def relAtomFinset (u v : α) : Finset α :=
  (Ioc u v).filter (fun x ↦ Ioo u x = ∅)

/-- Definitional expansion of `Finset.relAtomFinset`. -/
lemma relAtomFinset_def (u v : α) :
    relAtomFinset u v = (Ioc u v).filter (fun x ↦ Ioo u x = ∅) := rfl

/-- Membership in `Finset.relAtomFinset u v` holds if and only if $x \le v$ and $u \lessdot x$. -/
@[simp, grind =]
theorem mem_relAtomFinset {u v x : α} :
    x ∈ relAtomFinset u v ↔ x ≤ v ∧ u ⋖ x := by
  rw [relAtomFinset_def, mem_filter, mem_Ioc, covBy_iff_Ioo_eq, ← coe_eq_empty, coe_Ioo]
  tauto

/-- Every singleton interval $[u, u]$ has an empty relative atom set. -/
@[simp]
theorem relAtomFinset_self (u : α) : relAtomFinset u u = ∅ := by
  ext x
  simp only [mem_relAtomFinset, notMem_empty, iff_false]
  exact fun ⟨hxu, hcov⟩ ↦ hcov.lt.not_ge hxu

/-- When $u \not< v$, the half-open interval $(u, v]$ is empty and has no relative atoms. -/
theorem relAtomFinset_eq_empty_of_not_lt {u v : α} (h : ¬ u < v) :
    relAtomFinset u v = ∅ := by
  rw [relAtomFinset_def, Ioc_eq_empty h, filter_empty]

end RelAtom

end Finset

namespace OrderIso

section MapRelCompl
variable {α β : Type*} [Lattice α] [LocallyFiniteOrder α] [DecidableEq α]
  [Lattice β] [LocallyFiniteOrder β] [DecidableEq β]

/-- Order isomorphisms between locally finite lattices commute with `Finset.relComplFinset`. -/
@[simp]
theorem map_relComplFinset (e : α ≃o β) (u v t : α) :
    (relComplFinset u v t).map e.toEmbedding = relComplFinset (e u) (e v) (e t) := by
  ext y
  simp only [mem_map_equiv, mem_relComplFinset, mem_Icc]
  change (u ≤ e.symm y ∧ e.symm y ≤ v) ∧ e.symm y ⊓ t = u ∧ e.symm y ⊔ t = v ↔
    (e u ≤ y ∧ y ≤ e v) ∧ y ⊓ e t = e u ∧ y ⊔ e t = e v
  rw [← e.symm.le_iff_le (x := e u), ← e.symm.le_iff_le (y := e v), e.symm_apply_apply,
    e.symm_apply_apply, ← e.symm.injective.eq_iff (a := y ⊓ e t),
    ← e.symm.injective.eq_iff (a := y ⊔ e t), e.symm.map_inf, e.symm.map_sup,
    e.symm_apply_apply, e.symm_apply_apply, e.symm_apply_apply]

end MapRelCompl

section MapRelAtom
variable {α β : Type*} [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
  [PartialOrder β] [LocallyFiniteOrder β] [DecidableEq β]

/-- Order isomorphisms between locally finite partial orders commute with `Finset.relAtomFinset`. -/
@[simp]
theorem map_relAtomFinset (e : α ≃o β) (u v : α) :
    (relAtomFinset u v).map e.toEmbedding = relAtomFinset (e u) (e v) := by
  ext y
  simp only [mem_map_equiv, mem_relAtomFinset]
  change e.symm y ≤ v ∧ u ⋖ e.symm y ↔ y ≤ e v ∧ e u ⋖ y
  rw [← e.symm.le_iff_le (y := e v), ← apply_covBy_apply_iff e.symm, e.symm_apply_apply,
    e.symm_apply_apply]

end MapRelAtom

end OrderIso

/-! ### 2. Restricted Weisner Cancellation and Crapo's Complementation Theorem -/

namespace IncidenceAlgebra

section Crapo
variable {𝕜 α : Type*} [Ring 𝕜] [Lattice α] [LocallyFiniteOrder α] [DecidableEq α]

/-- **Restricted Weisner cancellation**: in any locally finite lattice $\alpha$ and associative
unital ring $\mathbb{k}$, if $u < y \sqcap t$, then $\sum_{x \in [u, y],\, x \sqcup t = v}
\mu(u, x) = 0$. -/
theorem sum_Icc_filter_sup_eq_mu_of_lt_inf {u y t v : α} (h : u < y ⊓ t) :
    ∑ x ∈ (Icc u y).filter (fun x ↦ x ⊔ t = v), mu 𝕜 u x = 0 := by
  classical
  by_cases htv : t ≤ v
  · have hdetect (x : α) (_hx : x ∈ Icc u y) :
        (if x ⊔ t = v then mu 𝕜 u x else 0) =
          ∑ z ∈ Icc t v, if x ≤ z then mu 𝕜 u x * mu 𝕜 z v else 0 := by
      by_cases hxv : x ≤ v
      · have hset : (Icc t v).filter (fun z ↦ x ≤ z) = Icc (x ⊔ t) v := by
          ext z; simp only [mem_filter, mem_Icc, sup_le_iff]; tauto
        rw [← sum_filter, hset, ← mul_sum, sum_Icc_mu_left]
        split_ifs <;> simp
      · have hxne : x ⊔ t ≠ v := fun heq ↦ hxv (le_sup_left.trans heq.le)
        rw [ite_eq_right hxne]
        exact (sum_eq_zero fun z hz ↦
          ite_eq_right fun hxz ↦ hxv (hxz.trans (mem_Icc.1 hz).2)).symm
    rw [sum_filter, sum_congr rfl hdetect, sum_comm]
    refine sum_eq_zero fun z hz ↦ ?_
    have hset : (Icc u y).filter (fun x ↦ x ≤ z) = Icc u (y ⊓ z) := by
      ext x; simp only [mem_filter, mem_Icc, le_inf_iff, and_assoc]
    have hlt : u < y ⊓ z := h.trans_le (inf_le_inf_left y (mem_Icc.1 hz).1)
    rw [← sum_filter, hset, ← sum_mul, sum_Icc_mu_right, ite_eq_right hlt.ne, zero_mul]
  · exact sum_eq_zero fun x hx ↦ (htv (le_sup_right.trans (mem_filter.1 hx).2.le)).elim

/-- **Dual restricted Weisner cancellation**: in any locally finite lattice $\alpha$ and associative
unital ring $\mathbb{k}$, if $y \sqcup t < v$, then $\sum_{x \in [y, v],\, x \sqcap t = u}
\mu(x, v) = 0$. -/
theorem sum_Icc_filter_inf_eq_mu_of_sup_lt {u y t v : α} (h : y ⊔ t < v) :
    ∑ x ∈ (Icc y v).filter (fun x ↦ x ⊓ t = u), mu 𝕜 x v = 0 := by
  have hsum := sum_Icc_filter_sup_eq_mu_of_lt_inf (𝕜 := 𝕜) (u := toDual v) (y := toDual y)
    (t := toDual t) (v := toDual u) h
  have hmap : ((Icc (toDual v) (toDual y)).filter (fun x ↦ x ⊔ toDual t = toDual u)) =
      ((Icc y v).filter (fun x ↦ x ⊓ t = u)).map toDual.toEmbedding := by
    ext x
    rw [mem_filter, mem_Icc, mem_map_equiv, toDual_symm_eq, mem_filter, mem_Icc,
      toDual_le, le_toDual, ← ofDual.injective.eq_iff (a := x ⊔ toDual t),
      _root_.ofDual_sup, ofDual_toDual, ofDual_toDual, and_comm (a := ofDual x ≤ v)]
  rw [hmap, sum_map] at hsum
  simpa [mu_toDual] using hsum

/-- **Crapo's complementation theorem** (interval form): for any element $t \in [u, v]$ in a
locally finite lattice $\alpha$ and any associative unital ring $\mathbb{k}$,
$\mu(u, v) = \sum_{x \in \mathrm{Compl}_{[u, v]}(t)} \sum_{y \in \mathrm{Compl}_{[u, v]}(t),\,
x \le y} \mu(u, x)\,\mu(y, v)$. -/
theorem mu_eq_sum_relComplFinset {u v t : α} (ht : t ∈ Icc u v) :
    mu 𝕜 u v = ∑ x ∈ relComplFinset u v t,
      ∑ y ∈ @Finset.filter α (fun y ↦ x ≤ y) (fun _ ↦ Classical.propDecidable _)
        (relComplFinset u v t), mu 𝕜 u x * mu 𝕜 y v := by
  obtain ⟨hut, htv⟩ := mem_Icc.1 ht
  have hv_mem : v ∈ (Icc u v).filter (fun x ↦ x ⊔ t = v) :=
    mem_filter.2 ⟨right_mem_Icc.2 (hut.trans htv), sup_eq_left.2 htv⟩
  have hstep1 : mu 𝕜 u v =
      ∑ x ∈ (Icc u v).filter (fun x ↦ x ⊔ t = v), ∑ y ∈ Icc x v, mu 𝕜 u x * mu 𝕜 y v := by
    have hterm (x : α) (_hx : x ∈ (Icc u v).filter (fun x ↦ x ⊔ t = v)) :
        ∑ y ∈ Icc x v, mu 𝕜 u x * mu 𝕜 y v = if x = v then mu 𝕜 u v else 0 := by
      rw [← mul_sum, sum_Icc_mu_left]; split_ifs with hxv <;> simp [hxv]
    rw [sum_congr rfl hterm, sum_ite_eq' _ v, ite_eq_left hv_mem]
  have hsplit (x : α) (_hx : x ∈ (Icc u v).filter (fun x ↦ x ⊔ t = v)) :
      ∑ y ∈ Icc x v, mu 𝕜 u x * mu 𝕜 y v =
        (∑ y ∈ (Icc x v).filter (fun y ↦ y ⊓ t = u), mu 𝕜 u x * mu 𝕜 y v) +
        (∑ y ∈ (Icc x v).filter (fun y ↦ ¬ y ⊓ t = u), mu 𝕜 u x * mu 𝕜 y v) :=
    (sum_filter_add_sum_filter_not (Icc x v) (fun y ↦ y ⊓ t = u) _).symm
  rw [hstep1, sum_congr rfl hsplit, sum_add_distrib]
  have hS2 : ∑ x ∈ (Icc u v).filter (fun x ↦ x ⊔ t = v),
      ∑ y ∈ (Icc x v).filter (fun y ↦ ¬ y ⊓ t = u), mu 𝕜 u x * mu 𝕜 y v = 0 := by
    rw [sum_comm' (t' := (Icc u v).filter (fun y ↦ ¬ y ⊓ t = u))
      (s' := fun y ↦ (Icc u y).filter (fun x ↦ x ⊔ t = v)) ?_]
    · refine sum_eq_zero fun y hy ↦ ?_
      obtain ⟨hyIcc, hyne⟩ := mem_filter.1 hy
      have hlt : u < y ⊓ t := lt_of_le_of_ne (le_inf (mem_Icc.1 hyIcc).1 hut) (Ne.symm hyne)
      rw [← sum_mul, sum_Icc_filter_sup_eq_mu_of_lt_inf hlt, zero_mul]
    · intro x y; simp only [mem_filter, mem_Icc]
      exact ⟨fun ⟨⟨⟨hux, _⟩, hxsup⟩, ⟨hxy, hyv⟩, hyne⟩ ↦
        ⟨⟨⟨hux, hxy⟩, hxsup⟩, ⟨hux.trans hxy, hyv⟩, hyne⟩,
        fun ⟨⟨⟨hux, hxy⟩, hxsup⟩, ⟨_, hyv⟩, hyne⟩ ↦
        ⟨⟨⟨hux, hxy.trans hyv⟩, hxsup⟩, ⟨hxy, hyv⟩, hyne⟩⟩
  rw [hS2, add_zero]
  have hS1_outer : ∑ x ∈ (Icc u v).filter (fun x ↦ x ⊔ t = v),
      ∑ y ∈ (Icc x v).filter (fun y ↦ y ⊓ t = u), mu 𝕜 u x * mu 𝕜 y v =
      ∑ x ∈ relComplFinset u v t,
      ∑ y ∈ (Icc x v).filter (fun y ↦ y ⊓ t = u), mu 𝕜 u x * mu 𝕜 y v := by
    refine (sum_subset (fun x hx ↦ mem_filter.2 ⟨(mem_relComplFinset.1 hx).1,
      (mem_relComplFinset.1 hx).2.2⟩) (fun x hx hxnot ↦ sum_eq_zero fun y hy ↦ ?_)).symm
    obtain ⟨hxIcc, hxsup⟩ := mem_filter.1 hx
    obtain ⟨hyIcc, hyinf⟩ := mem_filter.1 hy
    have hxt : x ⊓ t = u := le_antisymm
      ((inf_le_inf_right t (mem_Icc.1 hyIcc).1).trans hyinf.le) (le_inf (mem_Icc.1 hxIcc).1 hut)
    exact (hxnot (mem_relComplFinset.2 ⟨hxIcc, hxt, hxsup⟩)).elim
  rw [hS1_outer]
  refine sum_congr rfl fun x hx ↦ ?_
  obtain ⟨hxIcc, _, hxsup⟩ := mem_relComplFinset.1 hx
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext y
  rw [mem_filter, mem_Icc, @mem_filter _ _ (fun _ ↦ Classical.propDecidable _),
    mem_relComplFinset, mem_Icc]
  refine ⟨fun ⟨⟨hxy, hyv⟩, hyinf⟩ ↦ ?_, fun ⟨⟨⟨_, hyv⟩, hyinf, _⟩, hxy⟩ ↦ ⟨⟨hxy, hyv⟩, hyinf⟩⟩
  exact ⟨⟨⟨(mem_Icc.1 hxIcc).1.trans hxy, hyv⟩, hyinf,
    le_antisymm (sup_le hyv htv) (hxsup.symm.le.trans (sup_le_sup_right hxy t))⟩, hxy⟩

/-- Computable `[DecidableLE α]` form of Crapo's complementation theorem on $[u, v]$. -/
theorem mu_eq_sum_relComplFinset_filter [DecidableLE α] {u v t : α} (ht : t ∈ Icc u v) :
    mu 𝕜 u v = ∑ x ∈ relComplFinset u v t,
      ∑ y ∈ (relComplFinset u v t).filter (fun y ↦ x ≤ y), mu 𝕜 u x * mu 𝕜 y v := by
  convert mu_eq_sum_relComplFinset (𝕜 := 𝕜) ht

/-- **Crapo's complementation theorem** (global bounded form): in any bounded locally finite lattice
$\alpha$ and associative unital ring $\mathbb{k}$, for every $t \in \alpha$,
$\mu(\bot, \top) = \sum_{x \in \mathrm{Compl}_{[\bot, \top]}(t)}
\sum_{y \in \mathrm{Compl}_{[\bot, \top]}(t),\, x \le y} \mu(\bot, x)\,\mu(y, \top)$. -/
theorem mu_bot_top_eq_sum_relComplFinset [BoundedOrder α] (t : α) :
    mu 𝕜 (⊥ : α) ⊤ = ∑ x ∈ relComplFinset ⊥ ⊤ t,
      ∑ y ∈ @Finset.filter α (fun y ↦ x ≤ y) (fun _ ↦ Classical.propDecidable _)
        (relComplFinset ⊥ ⊤ t), mu 𝕜 ⊥ x * mu 𝕜 y ⊤ :=
  mu_eq_sum_relComplFinset (mem_Icc.2 ⟨bot_le, le_top⟩)

/-- Global Crapo complementation formula expressed directly for `IncidenceAlgebra.eulerChar`. -/
theorem eulerChar_eq_sum_relComplFinset [BoundedOrder α] (t : α) :
    eulerChar 𝕜 α = ∑ x ∈ relComplFinset ⊥ ⊤ t,
      ∑ y ∈ @Finset.filter α (fun y ↦ x ≤ y) (fun _ ↦ Classical.propDecidable _)
        (relComplFinset ⊥ ⊤ t), mu 𝕜 ⊥ x * mu 𝕜 y ⊤ :=
  mu_bot_top_eq_sum_relComplFinset t

/-! ### 3. Vanishing on Non-Complemented Intervals and Antichain / Modular Diagonal Reduction -/

/-- If an element $t \in [u, v]$ admits no relative complement in $[u, v]$, then $\mu(u, v) = 0$. -/
theorem mu_eq_zero_of_relComplFinset_eq_empty {u v t : α} (ht : t ∈ Icc u v)
    (hemp : relComplFinset u v t = ∅) :
    mu 𝕜 u v = 0 := by
  rw [mu_eq_sum_relComplFinset ht, hemp, sum_empty]

/-- Every finite bounded lattice that is not complemented has vanishing Euler characteristic
$\mu(\bot, \top) = 0$ over any associative unital ring. -/
theorem eulerChar_eq_zero_of_not_complementedLattice [BoundedOrder α]
    (h : ¬ ComplementedLattice α) :
    eulerChar 𝕜 α = 0 := by
  have hex : ∃ t : α, ∀ x : α, ¬ IsCompl x t := by
    by_contra! h'
    exact h ⟨fun t ↦ let ⟨x, hx⟩ := h' t; ⟨x, hx.symm⟩⟩
  obtain ⟨t, ht⟩ := hex
  have hemp : relComplFinset (⊥ : α) ⊤ t = ∅ := by
    ext x; simp only [mem_relComplFinset_bot_top, notMem_empty, iff_false]; exact ht x
  exact mu_eq_zero_of_relComplFinset_eq_empty (mem_Icc.2 ⟨bot_le, le_top⟩) hemp

/-- Contrapositive complementation criterion: if a bounded locally finite lattice has nonzero Euler
characteristic $\mu(\bot, \top) \ne 0$ over some associative unital ring, then it is
complemented. -/
theorem complementedLattice_of_eulerChar_ne_zero [BoundedOrder α]
    (h : eulerChar 𝕜 α ≠ 0) :
    ComplementedLattice α := by
  by_contra hnot
  exact h (eulerChar_eq_zero_of_not_complementedLattice hnot)

/-- **Antichain diagonal reduction**: if $t \in [u, v]$ and $\mathrm{Compl}_{[u, v]}(t)$ is an
antichain under $\le$, then Crapo's double sum collapses to the diagonal sum
$\mu(u, v) = \sum_{x \in \mathrm{Compl}_{[u, v]}(t)} \mu(u, x)\,\mu(x, v)$. -/
theorem mu_eq_sum_relComplFinset_of_isAntichain {u v t : α} (ht : t ∈ Icc u v)
    (ha : IsAntichain (· ≤ ·) (relComplFinset u v t : Set α)) :
    mu 𝕜 u v = ∑ x ∈ relComplFinset u v t, mu 𝕜 u x * mu 𝕜 x v := by
  rw [mu_eq_sum_relComplFinset ht]
  refine sum_congr rfl fun x hx ↦ ?_
  have hsingle : @Finset.filter α (fun y ↦ x ≤ y) (fun _ ↦ Classical.propDecidable _)
      (relComplFinset u v t) = {x} := by
    ext y
    rw [@mem_filter _ _ (fun _ ↦ Classical.propDecidable _), mem_singleton]
    exact ⟨fun ⟨hy, hxy⟩ ↦ (ha.eq hx hy hxy).symm, fun hy ↦ ⟨hy.symm ▸ hx, hy.symm.le⟩⟩
  rw [hsingle, sum_singleton]

end Crapo

end IncidenceAlgebra

namespace Finset

/-- In any modular locally finite lattice, the relative complement set $\mathrm{Compl}_{[u, v]}(t)$
is an antichain for all $u, v, t$. -/
theorem isAntichain_relComplFinset {α : Type*} [Lattice α] [IsModularLattice α]
    [LocallyFiniteOrder α] [DecidableEq α] (u v t : α) :
    IsAntichain (· ≤ ·) (relComplFinset u v t : Set α) := by
  intro x hx y hy hne hxy
  rw [mem_coe, mem_relComplFinset] at hx hy
  obtain ⟨hxIcc, _, hxsup⟩ := hx
  obtain ⟨hyIcc, hyinf, _⟩ := hy
  have hmod : (x ⊔ t) ⊓ y = x ⊔ t ⊓ y := sup_inf_assoc_of_le t hxy
  rw [hxsup, inf_eq_right.2 (mem_Icc.1 hyIcc).2, inf_comm t y, hyinf,
    sup_eq_left.2 (mem_Icc.1 hxIcc).1] at hmod
  exact hne hmod.symm

end Finset

namespace IncidenceAlgebra

section Modular
variable {𝕜 α : Type*} [Ring 𝕜] [Lattice α] [IsModularLattice α] [LocallyFiniteOrder α]
  [DecidableEq α]

/-- **Modular Crapo diagonal formula** (interval form): in a locally finite modular lattice,
for every $t \in [u, v]$, $\mu(u, v) = \sum_{x \in \mathrm{Compl}_{[u, v]}(t)}
\mu(u, x)\,\mu(x, v)$. -/
theorem mu_eq_sum_relComplFinset_of_isModularLattice {u v t : α} (ht : t ∈ Icc u v) :
    mu 𝕜 u v = ∑ x ∈ relComplFinset u v t, mu 𝕜 u x * mu 𝕜 x v :=
  mu_eq_sum_relComplFinset_of_isAntichain ht (isAntichain_relComplFinset u v t)

/-- **Modular Crapo diagonal formula** (global `mu ⊥ ⊤` form): in a bounded locally finite modular
lattice, $\mu(\bot, \top)$ equals $\sum_{x \in \mathrm{Compl}_{[\bot, \top]}(t)}
\mu(\bot, x)\,\mu(x, \top)$ for every $t \in \alpha$. -/
theorem mu_bot_top_eq_sum_relComplFinset_of_isModularLattice [BoundedOrder α] (t : α) :
    mu 𝕜 (⊥ : α) ⊤ = ∑ x ∈ relComplFinset ⊥ ⊤ t, mu 𝕜 ⊥ x * mu 𝕜 x ⊤ :=
  mu_eq_sum_relComplFinset_of_isModularLattice (mem_Icc.2 ⟨bot_le, le_top⟩)

/-- **Modular Crapo diagonal formula** for `IncidenceAlgebra.eulerChar`. -/
theorem eulerChar_eq_sum_relComplFinset_of_isModularLattice [BoundedOrder α] (t : α) :
    eulerChar 𝕜 α = ∑ x ∈ relComplFinset ⊥ ⊤ t, mu 𝕜 ⊥ x * mu 𝕜 x ⊤ :=
  mu_bot_top_eq_sum_relComplFinset_of_isModularLattice t

end Modular

end IncidenceAlgebra

/-! ### 4. Rota's Distributive-Lattice Möbius Dichotomy -/

namespace Finset

/-- Uniqueness of relative complements in a locally finite distributive lattice:
$|\mathrm{Compl}_{[u, v]}(t)| \le 1$ for all $u, v, t$. -/
theorem card_relComplFinset_le_one {α : Type*} [DistribLattice α] [LocallyFiniteOrder α]
    [DecidableEq α] (u v t : α) :
    #(relComplFinset u v t) ≤ 1 := by
  rw [card_le_one_iff]
  intro x y hx hy
  have hle : ∀ {p q : α}, p ∈ relComplFinset u v t → q ∈ relComplFinset u v t → p ≤ q := by
    intro p q hp hq
    obtain ⟨hpIcc, hpinf, _⟩ := mem_relComplFinset.1 hp
    obtain ⟨hqIcc, _, hqsup⟩ := mem_relComplFinset.1 hq
    have h : p = p ⊓ q := by
      calc p = p ⊓ v := (inf_eq_left.2 (mem_Icc.1 hpIcc).2).symm
        _ = p ⊓ (q ⊔ t) := by rw [hqsup]
        _ = p ⊓ q ⊔ p ⊓ t := inf_sup_left p q t
        _ = p ⊓ q ⊔ u := by rw [hpinf]
        _ = p ⊓ q := sup_eq_left.2 (le_inf (mem_Icc.1 hpIcc).1 (mem_Icc.1 hqIcc).1)
    exact inf_eq_left.1 h.symm
  exact le_antisymm (hle hx hy) (hle hy hx)

end Finset

namespace IncidenceAlgebra

private lemma mu_of_Ico_singleton {𝕜 α : Type*} [AddCommGroup 𝕜] [One 𝕜] [Preorder α]
    [LocallyFiniteOrder α] [DecidableEq α] {a b : α} (hne : a ≠ b) (hIco : Ico a b = {a}) :
    mu 𝕜 a b = -1 := by
  rw [mu_eq_neg_sum_Ico_of_ne hne, hIco, sum_singleton, mu_self]

private lemma mu_of_covBy_aux {𝕜 α : Type*} [AddCommGroup 𝕜] [One 𝕜] [PartialOrder α]
    [LocallyFiniteOrder α] [DecidableEq α] {a b : α} (h : a ⋖ b) : mu 𝕜 a b = -1 := by
  refine mu_of_Ico_singleton h.ne ?_
  ext x; rw [mem_Ico, mem_singleton]
  exact ⟨fun ⟨hax, hxb⟩ ↦ (eq_of_le_of_not_lt hax fun hlt ↦ h.2 hlt hxb).symm,
    fun hx ↦ ⟨hx.symm.le, hx.symm ▸ h.lt⟩⟩

section Distrib
variable {𝕜 α : Type*} [Ring 𝕜] [DistribLattice α] [LocallyFiniteOrder α] [DecidableEq α]

/-- On any relatively complemented interval $u \le v$ of a locally finite distributive lattice,
$\mu(u, v) = (-1)^{|\mathrm{Atoms}(u, v)|}$ over any associative unital ring $\mathbb{k}$. -/
theorem mu_eq_neg_one_pow_card_relAtomFinset {u v : α} (huv : u ≤ v)
    (hcompl : ∀ t ∈ Icc u v, (relComplFinset u v t).Nonempty) :
    mu 𝕜 u v = (-1 : 𝕜) ^ #(relAtomFinset u v) := by
  induction hn : #(Icc u v) using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    rcases eq_or_lt_of_le huv with rfl | hlt
    · rw [relAtomFinset_self, card_empty, pow_zero, mu_self]
    · obtain ⟨t, htIoc, htmin⟩ :=
        exists_min_image (Ioc u v) (fun z ↦ #(Icc u z)) (nonempty_Ioc.2 hlt)
      obtain ⟨hut, htv⟩ := mem_Ioc.1 htIoc
      have htcov : u ⋖ t := ⟨hut, fun w huw hwt ↦ not_le_of_gt
        (card_lt_card (Icc_ssubset_Icc_right hut.le le_rfl hwt))
        (htmin w (mem_Ioc.2 ⟨huw, hwt.le.trans htv⟩))⟩
      have htIcc : t ∈ Icc u v := mem_Icc.2 ⟨hut.le, htv⟩
      obtain ⟨c, hc⟩ := card_eq_one.1 (le_antisymm (card_relComplFinset_le_one u v t)
        (card_pos.2 (hcompl t htIcc)))
      obtain ⟨hcIcc, hcinf, hcsup⟩ := mem_relComplFinset.1 (hc ▸ mem_singleton_self c)
      obtain ⟨huc, hcv⟩ := mem_Icc.1 hcIcc
      have hmu_prod : mu 𝕜 u v = mu 𝕜 u c * mu 𝕜 c v := by
        rw [mu_eq_sum_relComplFinset_of_isModularLattice htIcc, hc, sum_singleton]
      have hcv_lt : c < v := lt_of_le_of_ne hcv fun heq ↦
        hut.ne (hcinf.symm.trans ((heq ▸ rfl : c ⊓ t = v ⊓ t).trans (inf_eq_right.2 htv)))
      have hcv_cov : c ⋖ v := by
        refine ⟨hcv_lt, fun z hcz hzv ↦ ?_⟩
        have hz_eq : z = c ⊔ (z ⊓ t) := by
          calc z = z ⊓ v := (inf_eq_left.2 hzv.le).symm
            _ = z ⊓ (c ⊔ t) := by rw [hcsup]
            _ = z ⊓ c ⊔ z ⊓ t := inf_sup_left z c t
            _ = c ⊔ z ⊓ t := by rw [inf_eq_right.2 hcz.le]
        rcases eq_or_lt_of_le (inf_le_right : z ⊓ t ≤ t) with hzt_eq | hzt_lt
        · rw [hzt_eq, hcsup] at hz_eq; exact hzv.ne hz_eq
        · have hzt_u : z ⊓ t = u :=
            (eq_of_le_of_not_lt (le_inf (huc.trans hcz.le) hut.le) fun h' ↦ htcov.2 h' hzt_lt).symm
          rw [hzt_u, sup_eq_left.2 huc] at hz_eq; exact hcz.ne' hz_eq
      have hcompl_uc : ∀ s ∈ Icc u c, (relComplFinset u c s).Nonempty := by
        intro s hs
        obtain ⟨hus, hsc⟩ := mem_Icc.1 hs
        obtain ⟨q, hq⟩ := hcompl s (mem_Icc.2 ⟨hus, hsc.trans hcv⟩)
        obtain ⟨hqIcc, hqinf, hqsup⟩ := mem_relComplFinset.1 hq
        refine ⟨q ⊓ c, mem_relComplFinset.2
          ⟨mem_Icc.2 ⟨le_inf (mem_Icc.1 hqIcc).1 huc, inf_le_right⟩, ?_, ?_⟩⟩
        · rw [inf_assoc, inf_comm c s, inf_eq_left.2 hsc, hqinf]
        · rw [sup_inf_right, hqsup, sup_comm c s, sup_eq_right.2 hsc, inf_eq_right.2 hcv]
      have hmu_uc : mu 𝕜 u c = (-1 : 𝕜) ^ #(relAtomFinset u c) :=
        ih #(Icc u c) (hn ▸ card_lt_card (Icc_ssubset_Icc_right huv le_rfl hcv_lt))
          huc hcompl_uc rfl
      have ht_not_mem : t ∉ relAtomFinset u c := fun hmem ↦
        hut.ne (hcinf.symm.trans (inf_eq_right.2 (mem_relAtomFinset.1 hmem).1))
      have hatoms_eq : relAtomFinset u v = insert t (relAtomFinset u c) := by
        ext a
        rw [mem_insert, mem_relAtomFinset, mem_relAtomFinset]
        refine ⟨fun ⟨hav, hacov⟩ ↦ ?_, ?_⟩
        · by_cases hat : a = t
          · exact Or.inl hat
          · refine Or.inr ⟨?_, hacov⟩
            have hat_lt : a ⊓ t < a := lt_of_le_of_ne inf_le_left fun heq ↦
              hat (eq_of_le_of_not_lt (inf_eq_left.1 heq) fun hlt' ↦ htcov.2 hacov.lt hlt')
            have hat_u : a ⊓ t = u :=
              (eq_of_le_of_not_lt (le_inf hacov.le hut.le) fun hlt' ↦ hacov.2 hlt' hat_lt).symm
            have ha_eq : a = a ⊓ c := by
              calc a = a ⊓ v := (inf_eq_left.2 hav).symm
                _ = a ⊓ (c ⊔ t) := by rw [hcsup]
                _ = a ⊓ c ⊔ a ⊓ t := inf_sup_left a c t
                _ = a ⊓ c ⊔ u := by rw [hat_u]
                _ = a ⊓ c := sup_eq_left.2 (le_inf hacov.le huc)
            exact inf_eq_left.1 ha_eq.symm
        · rintro (rfl | ⟨hac, hacov⟩)
          · exact ⟨htv, htcov⟩
          · exact ⟨hac.trans hcv, hacov⟩
      rw [hmu_prod, hmu_uc, mu_of_covBy_aux hcv_cov, hatoms_eq,
        card_insert_of_notMem ht_not_mem, pow_succ]

/-- **Rota's distributive-lattice Möbius dichotomy**: for all $u, v$ in a locally finite
distributive lattice and any associative unital ring $\mathbb{k}$, $\mu(u, v)$ equals
$(-1)^{|\mathrm{Atoms}(u, v)|}$ if $u \le v$ and $[u, v]$ is relatively complemented, and $0$
otherwise. -/
theorem mu_distribLattice_apply (u v : α) :
    mu 𝕜 u v =
      @ite 𝕜 (u ≤ v ∧ ∀ t ∈ Icc u v, (relComplFinset u v t).Nonempty)
        (Classical.propDecidable _) ((-1 : 𝕜) ^ #(relAtomFinset u v)) 0 := by
  by_cases h : u ≤ v ∧ ∀ t ∈ Icc u v, (relComplFinset u v t).Nonempty
  · rw [ite_eq_left (h := Classical.propDecidable _) h]
    exact mu_eq_neg_one_pow_card_relAtomFinset h.1 h.2
  · rw [ite_eq_right (h := Classical.propDecidable _) h]
    by_cases huv : u ≤ v
    · have hnot : ¬ ∀ t ∈ Icc u v, (relComplFinset u v t).Nonempty := fun hc ↦ h ⟨huv, hc⟩
      push Not at hnot
      obtain ⟨t, ht, hemp⟩ := hnot
      exact mu_eq_zero_of_relComplFinset_eq_empty ht hemp
    · exact apply_eq_zero_of_not_le huv _

/-- Computable `[DecidableLE α]` closed `if`-formula for `mu` on a locally finite distributive
lattice. -/
theorem mu_distribLattice_apply_ite [DecidableLE α] (u v : α) :
    mu 𝕜 u v =
      if u ≤ v ∧ ∀ t ∈ Icc u v, (relComplFinset u v t).Nonempty then
        (-1 : 𝕜) ^ #(relAtomFinset u v)
      else 0 := by
  convert mu_distribLattice_apply (𝕜 := 𝕜) u v

/-- Over $\mathbb{Z}$, the Möbius function of any locally finite distributive lattice takes values
exclusively in $\{-1, 0, 1\}$. -/
theorem mu_int_mem_of_distribLattice (u v : α) :
    mu ℤ u v ∈ ({-1, 0, 1} : Set ℤ) := by
  rw [mu_distribLattice_apply]
  split_ifs
  · rcases neg_one_pow_eq_or ℤ #(relAtomFinset u v) with h1 | hm1 <;> simp [*]
  · simp

/-- Sharp non-vanishing biconditional over $\mathbb{Z}$ on a locally finite distributive lattice:
$\mu_{\mathbb{Z}}(u, v) \ne 0$ if and only if $u \le v$ and every element of $[u, v]$ admits a
relative complement in $[u, v]$. -/
theorem mu_int_ne_zero_iff_relComplFinset_nonempty (u v : α) :
    mu ℤ u v ≠ 0 ↔ u ≤ v ∧ ∀ t ∈ Icc u v, (relComplFinset u v t).Nonempty := by
  rw [mu_distribLattice_apply]
  refine ⟨fun hne ↦ ?_, fun h ↦ ?_⟩
  · by_contra hnot
    exact hne (ite_eq_right (h := Classical.propDecidable _) hnot)
  · rw [ite_eq_left (h := Classical.propDecidable _) h]
    exact pow_ne_zero _ (by decide)

end Distrib

end IncidenceAlgebra

/-! ### 5. Sharpness Witnesses on the Pentagon $N_5$ and Modular Diamond $M_3$ -/

namespace Order

/-- Concrete five-element non-modular pentagon lattice $N_5 = \{\bot, a, b, c, \top\}$ with strict
chain $\bot < a < b < \top$ and incomparable complement $c$ ($\bot < c < \top$, $a \sqcup c =
b \sqcup c = \top$, $a \sqcap c = b \sqcap c = \bot$). -/
inductive CrapoPentagon : Type
  /-- Least element $\bot$ of $N_5$. -/
  | bot : CrapoPentagon
  /-- Lower chain element $a$ of $N_5$ ($\bot < a < b$). -/
  | a : CrapoPentagon
  /-- Upper chain element $b$ of $N_5$ ($a < b < \top$). -/
  | b : CrapoPentagon
  /-- Side element $c$ of $N_5$ complementary to both $a$ and $b$. -/
  | c : CrapoPentagon
  /-- Greatest element $\top$ of $N_5$. -/
  | top : CrapoPentagon

/-- Computable decidable equality on `Order.CrapoPentagon`. -/
instance instDecidableEqCrapoPentagon : DecidableEq CrapoPentagon
  | .bot, .bot | .a, .a | .b, .b | .c, .c | .top, .top => isTrue rfl
  | .bot, .a | .bot, .b | .bot, .c | .bot, .top
  | .a, .bot | .a, .b | .a, .c | .a, .top
  | .b, .bot | .b, .a | .b, .c | .b, .top
  | .c, .bot | .c, .a | .c, .b | .c, .top
  | .top, .bot | .top, .a | .top, .b | .top, .c => isFalse fun h ↦ nomatch h

namespace CrapoPentagon

/-- Boolean comparison relation on `Order.CrapoPentagon`. -/
def leBool : CrapoPentagon → CrapoPentagon → Bool
  | .bot, _ | _, .top | .a, .a | .a, .b | .b, .b | .c, .c => true
  | _, _ => false

/-- Join operation on `Order.CrapoPentagon`. -/
def sup : CrapoPentagon → CrapoPentagon → CrapoPentagon
  | .bot, y => y | x, .bot => x | .top, _ => .top | _, .top => .top
  | .a, .a => .a | .a, .b => .b | .b, .a => .b | .b, .b => .b | .c, .c => .c
  | _, _ => .top

/-- Meet operation on `Order.CrapoPentagon`. -/
def inf : CrapoPentagon → CrapoPentagon → CrapoPentagon
  | .top, y => y | x, .top => x | .bot, _ => .bot | _, .bot => .bot
  | .a, .a => .a | .a, .b => .a | .b, .a => .a | .b, .b => .b | .c, .c => .c
  | _, _ => .bot

/-- Lattice structure on the five-element pentagon $N_5$. -/
instance instLattice : Lattice CrapoPentagon where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := sup
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := inf
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Computable decidability of `≤` on `Order.CrapoPentagon`. -/
instance instDecidableLE : DecidableRel (· ≤ · : CrapoPentagon → CrapoPentagon → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Computable decidability of `<` on `Order.CrapoPentagon`. -/
instance instDecidableLT : DecidableRel (· < · : CrapoPentagon → CrapoPentagon → Prop) :=
  fun _ _ ↦ instDecidableAnd

/-- Bounded order structure on `Order.CrapoPentagon`. -/
instance instBoundedOrder : BoundedOrder CrapoPentagon where
  top := .top
  bot := .bot
  le_top x := by cases x <;> rfl
  bot_le x := by cases x <;> rfl

/-- `Order.CrapoPentagon` is nontrivial ($\bot \ne \top$). -/
instance instNontrivial : Nontrivial CrapoPentagon := ⟨⟨.bot, .top, by decide⟩⟩

/-- Finite enumeration of `Order.CrapoPentagon`. -/
instance instFintype : Fintype CrapoPentagon where
  elems := {.bot, .a, .b, .c, .top}
  complete x := by cases x <;> decide

/-- Locally finite order structure on `Order.CrapoPentagon`. -/
instance instLocallyFiniteOrder : LocallyFiniteOrder CrapoPentagon :=
  Fintype.toLocallyFiniteOrder

/-- The five-element pentagon $N_5$ is not a modular lattice
(`(a ⊔ c) ⊓ b = b ≠ a = a ⊔ (c ⊓ b)`). -/
theorem not_isModularLattice : ¬ IsModularLattice CrapoPentagon := fun h ↦ by
  have hmod : (CrapoPentagon.a ⊔ .c) ⊓ .b = CrapoPentagon.a ⊔ (.c ⊓ .b) :=
    @sup_inf_assoc_of_le CrapoPentagon _ h .a .c .b (by decide)
  revert hmod; decide

/-- Active non-complemented interval witness on $N_5$: in $[a, \top] = \{a, b, \top\}$, the element
$b$ has empty relative complement set $\mathrm{Compl}_{[a, \top]}(b) = \emptyset$. -/
theorem not_complementedLattice_Icc_a_top :
    relComplFinset (.a : CrapoPentagon) ⊤ .b = ∅ := by decide

/-- In $N_5$, the relative complement set of $c$ in $[\bot, \top]$ is $\{a, b\}$. -/
theorem relComplFinset_bot_top_c :
    relComplFinset (⊥ : CrapoPentagon) ⊤ .c = {.a, .b} := by decide

/-- In $N_5$, the two complements of $c$ satisfy the strict comparability $a < b$. -/
theorem a_lt_b : (CrapoPentagon.a : CrapoPentagon) < .b := by decide

/-- In $N_5$, $\mathrm{Compl}_{[\bot, \top]}(c) = \{a, b\}$ is not an antichain. -/
theorem not_isAntichain_relComplFinset_c :
    ¬ IsAntichain (· ≤ ·) (relComplFinset (⊥ : CrapoPentagon) ⊤ .c : Set CrapoPentagon) := by
  intro ha
  have heq : (CrapoPentagon.a : CrapoPentagon) = .b :=
    ha.eq (by rw [mem_coe, relComplFinset_bot_top_c]; decide)
      (by rw [mem_coe, relComplFinset_bot_top_c]; decide) a_lt_b.le
  revert heq; decide

private lemma mu_bot_a : mu ℤ (⊥ : CrapoPentagon) .a = -1 :=
  IncidenceAlgebra.mu_of_Ico_singleton (by decide) (by decide)

private lemma mu_b_top : mu ℤ (.b : CrapoPentagon) ⊤ = -1 :=
  IncidenceAlgebra.mu_of_Ico_singleton (by decide) (by decide)

private lemma mu_a_top : mu ℤ (.a : CrapoPentagon) ⊤ = 0 :=
  mu_eq_zero_of_relComplFinset_eq_empty (by decide : (.b : CrapoPentagon) ∈ Icc .a ⊤)
    not_complementedLattice_Icc_a_top

private lemma mu_bot_b : mu ℤ (⊥ : CrapoPentagon) .b = 0 :=
  mu_eq_zero_of_relComplFinset_eq_empty (by decide : (.a : CrapoPentagon) ∈ Icc ⊥ .b) (by decide)

/-- First diagonal product at $x = a \in \mathrm{Compl}_{[\bot, \top]}(c)$ vanishes:
$\mu(\bot, a)\,\mu(a, \top) = 0$. -/
theorem mu_bot_a_mul_mu_a_top :
    mu ℤ (⊥ : CrapoPentagon) .a * mu ℤ (.a : CrapoPentagon) ⊤ = 0 := by
  rw [mu_bot_a, mu_a_top, mul_zero]

/-- Second diagonal product at $x = b \in \mathrm{Compl}_{[\bot, \top]}(c)$ vanishes:
$\mu(\bot, b)\,\mu(b, \top) = 0$. -/
theorem mu_bot_b_mul_mu_b_top :
    mu ℤ (⊥ : CrapoPentagon) .b * mu ℤ (.b : CrapoPentagon) ⊤ = 0 := by
  rw [mu_bot_b, mu_b_top, zero_mul]

/-- The diagonal sum $\sum_{x \in \mathrm{Compl}_{[\bot, \top]}(c)} \mu(\bot, x)\,\mu(x, \top)$ on
$N_5$ equals $0$. -/
theorem sum_diag_relComplFinset_c_eq_zero :
    ∑ x ∈ relComplFinset (⊥ : CrapoPentagon) ⊤ .c, mu ℤ ⊥ x * mu ℤ x ⊤ = 0 := by
  rw [relComplFinset_bot_top_c, sum_pair (by decide), mu_bot_a_mul_mu_a_top,
    mu_bot_b_mul_mu_b_top, add_zero]

/-- In $N_5$, $\mu_{\mathbb{Z}}(\bot, \top) = 1$, contributed entirely by the off-diagonal pair
$(a, b)$ with $a < b$ in Crapo's formula. -/
theorem mu_bot_top : mu ℤ (⊥ : CrapoPentagon) ⊤ = 1 := by
  rw [mu_eq_sum_relComplFinset_filter (t := .c) (mem_Icc.2 ⟨bot_le, le_top⟩),
    relComplFinset_bot_top_c, sum_pair (by decide)]
  have hfa : ({a, b} : Finset CrapoPentagon).filter (fun y ↦ a ≤ y) = {a, b} := by decide
  have hfb : ({a, b} : Finset CrapoPentagon).filter (fun y ↦ b ≤ y) = {b} := by decide
  rw [hfa, hfb, sum_pair (by decide), sum_singleton, mu_bot_a_mul_mu_a_top,
    mu_bot_b_mul_mu_b_top, mu_bot_a, mu_b_top]
  omega

/-- Sharpness of modularity in the modular Crapo diagonal formula: on $N_5$,
$\mu_{\mathbb{Z}}(\bot, \top) \ne \sum_{x \in \mathrm{Compl}_{[\bot, \top]}(c)}
\mu_{\mathbb{Z}}(\bot, x)\,\mu_{\mathbb{Z}}(x, \top)$. -/
theorem mu_bot_top_ne_sum_diag_relComplFinset_c :
    mu ℤ (⊥ : CrapoPentagon) ⊤ ≠
      ∑ x ∈ relComplFinset (⊥ : CrapoPentagon) ⊤ .c, mu ℤ ⊥ x * mu ℤ x ⊤ := by
  rw [mu_bot_top, sum_diag_relComplFinset_c_eq_zero]
  decide

end CrapoPentagon

/-- Concrete five-element modular non-distributive diamond lattice $M_3 = \{\bot, a, b, c, \top\}$
with three pairwise incomparable atoms $a, b, c$. -/
inductive CrapoDiamond : Type
  /-- Least element $\bot$ of $M_3$. -/
  | bot : CrapoDiamond
  /-- First atom $a$ of $M_3$. -/
  | a : CrapoDiamond
  /-- Second atom $b$ of $M_3$. -/
  | b : CrapoDiamond
  /-- Third atom $c$ of $M_3$. -/
  | c : CrapoDiamond
  /-- Greatest element $\top$ of $M_3$. -/
  | top : CrapoDiamond

/-- Computable decidable equality on `Order.CrapoDiamond`. -/
instance instDecidableEqCrapoDiamond : DecidableEq CrapoDiamond
  | .bot, .bot | .a, .a | .b, .b | .c, .c | .top, .top => isTrue rfl
  | .bot, .a | .bot, .b | .bot, .c | .bot, .top
  | .a, .bot | .a, .b | .a, .c | .a, .top
  | .b, .bot | .b, .a | .b, .c | .b, .top
  | .c, .bot | .c, .a | .c, .b | .c, .top
  | .top, .bot | .top, .a | .top, .b | .top, .c => isFalse fun h ↦ nomatch h

namespace CrapoDiamond

/-- Boolean comparison relation on `Order.CrapoDiamond`. -/
def leBool : CrapoDiamond → CrapoDiamond → Bool
  | .bot, _ | _, .top | .a, .a | .b, .b | .c, .c => true
  | _, _ => false

/-- Join operation on `Order.CrapoDiamond`. -/
def sup : CrapoDiamond → CrapoDiamond → CrapoDiamond
  | .bot, y => y | x, .bot => x | x, y => if x = y then x else .top

/-- Meet operation on `Order.CrapoDiamond`. -/
def inf : CrapoDiamond → CrapoDiamond → CrapoDiamond
  | .top, y => y | x, .top => x | x, y => if x = y then x else .bot

/-- Lattice structure on the five-element modular diamond $M_3$. -/
instance instLattice : Lattice CrapoDiamond where
  le x y := leBool x y = true
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  le_antisymm x y := by cases x <;> cases y <;> decide
  sup := sup
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf := inf
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Computable decidability of `≤` on `Order.CrapoDiamond`. -/
instance instDecidableLE : DecidableRel (· ≤ · : CrapoDiamond → CrapoDiamond → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Computable decidability of `<` on `Order.CrapoDiamond`. -/
instance instDecidableLT : DecidableRel (· < · : CrapoDiamond → CrapoDiamond → Prop) :=
  fun _ _ ↦ instDecidableAnd

/-- Bounded order structure on `Order.CrapoDiamond`. -/
instance instBoundedOrder : BoundedOrder CrapoDiamond where
  top := .top
  bot := .bot
  le_top x := by cases x <;> rfl
  bot_le x := by cases x <;> rfl

/-- `Order.CrapoDiamond` is nontrivial ($\bot \ne \top$). -/
instance instNontrivial : Nontrivial CrapoDiamond := ⟨⟨.bot, .top, by decide⟩⟩

/-- Finite enumeration of `Order.CrapoDiamond`. -/
instance instFintype : Fintype CrapoDiamond where
  elems := {.bot, .a, .b, .c, .top}
  complete x := by cases x <;> decide

/-- Locally finite order structure on `Order.CrapoDiamond`. -/
instance instLocallyFiniteOrder : LocallyFiniteOrder CrapoDiamond :=
  Fintype.toLocallyFiniteOrder

/-- `Order.CrapoDiamond` ($M_3$) is a modular lattice. -/
instance instIsModularLattice : IsModularLattice CrapoDiamond where
  sup_inf_le_assoc_of_le {x} y {z} hxz := by
    revert hxz; cases x <;> cases y <;> cases z <;> decide

/-- `Order.CrapoDiamond` ($M_3$) fails the distributive law:
$a \sqcap (b \sqcup c) = a \ne \bot = (a \sqcap b) \sqcup (a \sqcap c)$. -/
theorem not_distrib :
    ∃ x y z : CrapoDiamond, x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z) :=
  ⟨.a, .b, .c, by decide⟩

/-- In $M_3$, the relative complement set of the atom $a$ in $[\bot, \top]$ is $\{b, c\}$. -/
theorem relComplFinset_bot_top_a :
    relComplFinset (⊥ : CrapoDiamond) ⊤ .a = {.b, .c} := by decide

/-- In $M_3$, $|\mathrm{Compl}_{[\bot, \top]}(a)| = 2$, showing sharpness of
`Finset.card_relComplFinset_le_one` without distributivity. -/
theorem card_relComplFinset_bot_top_a :
    #(relComplFinset (⊥ : CrapoDiamond) ⊤ .a) = 2 := by decide

private lemma mu_bot_b : mu ℤ (⊥ : CrapoDiamond) .b = -1 :=
  IncidenceAlgebra.mu_of_Ico_singleton (by decide) (by decide)

private lemma mu_b_top : mu ℤ (.b : CrapoDiamond) ⊤ = -1 :=
  IncidenceAlgebra.mu_of_Ico_singleton (by decide) (by decide)

private lemma mu_bot_c : mu ℤ (⊥ : CrapoDiamond) .c = -1 :=
  IncidenceAlgebra.mu_of_Ico_singleton (by decide) (by decide)

private lemma mu_c_top : mu ℤ (.c : CrapoDiamond) ⊤ = -1 :=
  IncidenceAlgebra.mu_of_Ico_singleton (by decide) (by decide)

/-- In $M_3$, $\mu_{\mathbb{Z}}(\bot, \top) = 2$ via the modular Crapo diagonal formula at
$t = a$. -/
theorem mu_bot_top : mu ℤ (⊥ : CrapoDiamond) ⊤ = 2 := by
  rw [mu_bot_top_eq_sum_relComplFinset_of_isModularLattice .a, relComplFinset_bot_top_a,
    sum_pair (by decide), mu_bot_b, mu_b_top, mu_bot_c, mu_c_top]
  omega

/-- Sharpness of distributivity in Rota's Möbius dichotomy: on the modular diamond $M_3$,
$\mu_{\mathbb{Z}}(\bot, \top) = 2 \notin \{-1, 0, 1\}$. -/
theorem mu_bot_top_notMem_trichotomy :
    mu ℤ (⊥ : CrapoDiamond) ⊤ ∉ ({-1, 0, 1} : Set ℤ) := by
  rw [mu_bot_top]
  simp

end CrapoDiamond

end Order
