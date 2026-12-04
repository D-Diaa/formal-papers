module

public import PaperLib.Algebra.Lie.BoundedEngel.Defs
public import Mathlib.Algebra.Free

import Mathlib.GroupTheory.Perm.Sign

/-!
# Multilinear Polarization and Kostrikin's Commutator Reduction

This module develops characteristic-free multilinear polarization of the $n$-Engel identity and
Kostrikin's commutator reduction for $n$-Engel Lie algebras under standard Lean axioms:

1. **Multilinear polarization** (`LieRing.sum_perm_leftNormedBracket_eq_zero`): in any $n$-Engel
   Lie ring ($n \ge 1$), the symmetric sum over all permutations $\sigma \in S_n$ of the
   left-normed brackets $[b, a_{\sigma(0)}, \dots, a_{\sigma(n-1)}]$ vanishes identically, proved
   without dividing by $n!$ via inclusion--exclusion over subsets of $\mathrm{Fin}\,n$.
2. **Magma commutator trees and lower central series** (`FreeMagma.weight`, `FreeMagma.evalLie`,
   `FreeMagma.evalLie_mem_lowerCentralSeries`): tree weight counting leaves, Lie evaluation of
   magma trees, and membership $\mathrm{ev}_a(t) \in \gamma_{\mathrm{wt}(t) - 1}(\mathfrak{g})$
   in the zero-based lower central series.
3. **Kostrikin's commutator reduction** (`LieAlgebra.leftNormedBracket_mem_span_commutatorTrees`):
   when $n! \in R^\times$ and $\mathfrak{g}$ is an $n$-Engel $R$-Lie algebra, every left-normed
   bracket $[b, a_0, \dots, a_{k-1}]$ of length $k \ge n$ lies in the $R$-span of length-$(n - 1)$
   brackets $[b, \mathrm{ev}_a(t_0), \dots, \mathrm{ev}_a(t_{n-2})]$ whose commutator trees have
   total weight $\sum_{j=0}^{n-2} \mathrm{wt}(t_j) = k$.

## Main declarations

* `LieRing.sum_perm_leftNormedBracket_eq_zero`.
* `FreeMagma.weight`, `FreeMagma.weight_of`, `FreeMagma.weight_mul`, `FreeMagma.one_le_weight`.
* `FreeMagma.evalLie`, `FreeMagma.evalLie_of`, `FreeMagma.evalLie_mul`,
  `FreeMagma.evalLie_mem_lowerCentralSeries`.
* `LieAlgebra.leftNormedBracket_mem_span_commutatorTrees`.
-/

@[expose] public section

namespace LieRing

section Polarization

private theorem leftNormedBracket_sum_cons {ι L : Type*} [LieRing L]
    (s : Finset ι) (u : ι → L) (ys : List L) :
    leftNormedBracket ((∑ i ∈ s, u i) :: ys) =
      ∑ i ∈ s, leftNormedBracket (u i :: ys) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [leftNormedBracket_zero_cons]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, leftNormedBracket_add_cons, ih, Finset.sum_insert ha]

private theorem leftNormedBracket_replicate_sum {n : ℕ} {L : Type*} [LieRing L]
    (a : Fin n → L) (s : Finset (Fin n)) (m : ℕ) (b : L) :
    leftNormedBracket (b :: List.replicate m (∑ i ∈ s, a i)) =
      ∑ f : Fin m → s, leftNormedBracket (b :: List.ofFn (fun j ↦ a (f j))) := by
  induction m generalizing b with
  | zero =>
    simp only [List.replicate_zero, List.ofFn_zero]
    rw [Finset.univ_unique, Finset.sum_singleton]
  | succ m ih =>
    rw [List.replicate_succ, leftNormedBracket_cons_cons,
      ← leftNormedBracket_cons_cons b (∑ i ∈ s, a i) (List.replicate m (∑ i ∈ s, a i))]
    have hhead : leftNormedBracket (b :: (∑ i ∈ s, a i) :: List.replicate m (∑ i ∈ s, a i)) =
        leftNormedBracket (⁅b, ∑ i ∈ s, a i⁆ :: List.replicate m (∑ i ∈ s, a i)) := rfl
    rw [hhead, lie_sum, leftNormedBracket_sum_cons]
    simp_rw [ih]
    rw [← Finset.sum_coe_sort, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) ↦ s)) _ _ fun ⟨i, g⟩ ↦ ?_
    simp only [List.ofFn_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rfl

private theorem sum_subset_neg_one_pow {n : ℕ} (R : Finset (Fin n)) :
    (∑ s : Finset (Fin n), if R ⊆ s then (-1 : ℤ) ^ (n - s.card) else 0) =
      if R = Finset.univ then 1 else 0 := by
  split_ifs with hR
  · subst hR
    rw [Finset.sum_eq_single Finset.univ]
    · simp
    · intro s _ hs
      refine ite_eq_right_iff.mpr fun huniv ↦ ?_
      exact False.elim (hs (Finset.eq_univ_of_forall fun x ↦ huniv (Finset.mem_univ x)))
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · have hex : ∃ x : Fin n, x ∉ R := by
      by_contra hall
      push Not at hall
      exact hR (Finset.eq_univ_of_forall hall)
    obtain ⟨x, hxR⟩ := hex
    let τ : Finset (Fin n) → Finset (Fin n) := fun s ↦ if x ∈ s then s.erase x else insert x s
    have hτ_inv : ∀ s : Finset (Fin n), τ (τ s) = s := by
      intro s
      dsimp only [τ]
      by_cases hxs : x ∈ s
      · simp [hxs]
      · simp [hxs]
    have hτ_ne : ∀ s : Finset (Fin n), τ s ≠ s := by
      intro s hEq
      dsimp only [τ] at hEq
      by_cases hxs : x ∈ s
      · simp only [hxs, ↓reduceIte] at hEq
        have hxerase : x ∈ s.erase x := hEq.symm ▸ hxs
        exact Finset.notMem_erase x s hxerase
      · simp only [hxs, ↓reduceIte] at hEq
        have hxmem : x ∈ s := hEq.symm ▸ Finset.mem_insert_self x s
        exact hxs hxmem
    have hτ_sub : ∀ s : Finset (Fin n), R ⊆ τ s ↔ R ⊆ s := by
      intro s
      dsimp only [τ]
      by_cases hxs : x ∈ s
      · simp only [hxs, ↓reduceIte]
        refine ⟨fun h ↦ h.trans (Finset.erase_subset x s), fun h y hy ↦ ?_⟩
        exact Finset.mem_erase.mpr ⟨fun hyx ↦ hxR (hyx ▸ hy), h hy⟩
      · simp only [hxs, ↓reduceIte]
        refine ⟨fun h y hy ↦ ?_, fun h ↦ h.trans (Finset.subset_insert x s)⟩
        rcases Finset.mem_insert.mp (h hy) with rfl | hys
        · exact False.elim (hxR hy)
        · exact hys
    have hτ_term : ∀ s : Finset (Fin n),
        (if R ⊆ s then (-1 : ℤ) ^ (n - s.card) else 0) +
          (if R ⊆ τ s then (-1 : ℤ) ^ (n - (τ s).card) else 0) = 0 := by
      intro s
      by_cases hRs : R ⊆ s
      · have hRτ : R ⊆ τ s := (hτ_sub s).mpr hRs
        simp only [hRs, hRτ, ↓reduceIte, τ]
        by_cases hxs : x ∈ s
        · simp only [hxs, ↓reduceIte, Finset.card_erase_of_mem hxs]
          have hcard : 1 ≤ s.card := Finset.card_pos.mpr ⟨x, hxs⟩
          have hle : s.card ≤ n := by simpa using Finset.card_le_univ s
          have hexp : n - (s.card - 1) = (n - s.card) + 1 := by omega
          rw [hexp, pow_succ]
          ring
        · simp only [hxs, ↓reduceIte, Finset.card_insert_of_notMem hxs]
          have hcard : s.card + 1 ≤ n := by
            have hlt : s.card < (Finset.univ : Finset (Fin n)).card :=
              Finset.card_lt_card
                ⟨Finset.subset_univ s, fun huniv ↦ hxs (huniv (Finset.mem_univ x))⟩
            simpa using hlt
          have hexp : n - s.card = (n - (s.card + 1)) + 1 := by omega
          rw [hexp, pow_succ]
          ring
      · have hRτ : ¬ (R ⊆ τ s) := fun h ↦ hRs ((hτ_sub s).mp h)
        simp [hRs, hRτ]
    exact Finset.sum_involution (fun s _ ↦ τ s) (fun s _ ↦ hτ_term s)
      (fun s _ _ ↦ hτ_ne s) (fun _ _ ↦ Finset.mem_univ _) (fun s _ ↦ hτ_inv s)

/-- **Characteristic-free multilinear polarization of the $n$-Engel identity**: in any $n$-Engel
Lie ring with $1 \le n$, the sum over all permutations $\sigma \in S_n$ of the left-normed
brackets $[b, a_{\sigma(0)}, \dots, a_{\sigma(n-1)}]$ vanishes identically. -/
theorem sum_perm_leftNormedBracket_eq_zero {n : ℕ} (_hn : 1 ≤ n) {L : Type*} [LieRing L]
    [LieRing.IsBoundedEngel n L] (b : L) (a : Fin n → L) :
    ∑ σ : Equiv.Perm (Fin n), leftNormedBracket (b :: List.ofFn (fun i ↦ a (σ i))) = 0 := by
  have hzero : ∀ s : Finset (Fin n),
      ((-1 : ℤ) ^ (n - s.card)) •
        leftNormedBracket (b :: List.replicate n (∑ i ∈ s, a i)) = 0 := by
    intro s
    rw [← engelBracket_eq_leftNormedBracket, engelBracket_eq_zero, smul_zero]
  have hsum0 : (∑ s : Finset (Fin n), ((-1 : ℤ) ^ (n - s.card)) •
      leftNormedBracket (b :: List.replicate n (∑ i ∈ s, a i))) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ hzero s
  simp_rw [leftNormedBracket_replicate_sum a] at hsum0
  have hsub : ∀ s : Finset (Fin n),
      (∑ f : Fin n → s, leftNormedBracket (b :: List.ofFn (fun j ↦ a (f j)))) =
        ∑ f : Fin n → Fin n,
          if Finset.univ.image f ⊆ s then leftNormedBracket (b :: List.ofFn (fun j ↦ a (f j)))
          else 0 := by
    intro s
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (f : Fin n → s) _ (j : Fin n) ↦ (f j : Fin n)) ?_ ?_ ?_ ?_
    · intro f _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [Finset.image_subset_iff]
      intro j _
      exact (f j).2
    · intro f₁ _ f₂ _ hEq
      funext j
      exact Subtype.ext (congrFun hEq j)
    · intro f hf
      rw [Finset.mem_filter, Finset.image_subset_iff] at hf
      refine ⟨fun j ↦ ⟨f j, hf.2 j (Finset.mem_univ j)⟩, Finset.mem_univ _, rfl⟩
    · intro _ _
      rfl
  simp_rw [hsub, Finset.smul_sum] at hsum0
  rw [Finset.sum_comm] at hsum0
  have hinner : ∀ f : Fin n → Fin n,
      (∑ s : Finset (Fin n), ((-1 : ℤ) ^ (n - s.card)) •
        if Finset.univ.image f ⊆ s then leftNormedBracket (b :: List.ofFn (fun j ↦ a (f j)))
        else 0) =
      (if Finset.univ.image f = Finset.univ then (1 : ℤ) else 0) •
        leftNormedBracket (b :: List.ofFn (fun j ↦ a (f j))) := by
    intro f
    have hrew : ∀ s : Finset (Fin n),
        ((-1 : ℤ) ^ (n - s.card)) •
          (if Finset.univ.image f ⊆ s then leftNormedBracket (b :: List.ofFn (fun j ↦ a (f j)))
          else 0) =
        (if Finset.univ.image f ⊆ s then (-1 : ℤ) ^ (n - s.card) else 0) •
          leftNormedBracket (b :: List.ofFn (fun j ↦ a (f j))) := by
      intro s
      split_ifs <;> simp
    simp_rw [hrew, ← Finset.sum_smul, sum_subset_neg_one_pow]
  simp_rw [hinner] at hsum0
  have hbij_iff : ∀ f : Fin n → Fin n,
      Finset.univ.image f = Finset.univ ↔ Function.Bijective f := by
    intro f
    rw [Fintype.bijective_iff_surjective_and_card f, and_iff_left rfl, Function.Surjective]
    rw [Finset.eq_univ_iff_forall]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have hperm_sum : (∑ f : Fin n → Fin n,
      (if Finset.univ.image f = Finset.univ then (1 : ℤ) else 0) •
        leftNormedBracket (b :: List.ofFn (fun j ↦ a (f j)))) =
      ∑ σ : Equiv.Perm (Fin n), leftNormedBracket (b :: List.ofFn (fun j ↦ a (σ j))) := by
    have h1 : (∑ f : Fin n → Fin n,
        (if Finset.univ.image f = Finset.univ then (1 : ℤ) else 0) •
          leftNormedBracket (b :: List.ofFn (fun j ↦ a (f j)))) =
        ∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin n ↦ Function.Bijective f),
          leftNormedBracket (b :: List.ofFn (fun j ↦ a (f j))) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      split_ifs with h1 h2 h2
      · simp
      · exact False.elim (h2 ((hbij_iff f).mp h1))
      · exact False.elim (h1 ((hbij_iff f).mpr h2))
      · simp
    rw [h1]
    refine Finset.sum_bij (fun (f : Fin n → Fin n) hf ↦
        Equiv.ofBijective f (Finset.mem_filter.mp hf).2) ?_ ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro f₁ _ f₂ _ hEq
      funext j
      exact DFunLike.congr_fun hEq j
    · intro σ _
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩, ?_⟩
      ext j
      rfl
    · intro _ _
      rfl
  rwa [hperm_sum] at hsum0

end Polarization

end LieRing

namespace FreeMagma

/-- The weight (number of leaves) of a magma tree in `FreeMagma α`. -/
def weight {α : Type*} : FreeMagma α → ℕ
  | .of _ => 1
  | .mul t₁ t₂ => weight t₁ + weight t₂

@[simp]
theorem weight_of {α : Type*} (i : α) : (of i).weight = 1 := rfl

@[simp]
theorem weight_mul {α : Type*} (t₁ t₂ : FreeMagma α) :
    (t₁ * t₂).weight = t₁.weight + t₂.weight := rfl

/-- Every magma tree has weight at least `1`. -/
theorem one_le_weight {α : Type*} (t : FreeMagma α) : 1 ≤ t.weight := by
  induction t with
  | ih1 _ => exact le_rfl
  | ih2 t₁ t₂ ih₁ _ =>
    rw [weight_mul]
    omega

/-- Evaluate a magma tree in `FreeMagma α` into a Lie ring `L` along `a : α → L` by interpreting
magma multiplication as the Lie bracket `⁅·, ·⁆`. -/
def evalLie {α L : Type*} [LieRing L] (a : α → L) : FreeMagma α → L
  | .of i => a i
  | .mul t₁ t₂ => ⁅evalLie a t₁, evalLie a t₂⁆

@[simp]
theorem evalLie_of {α L : Type*} [LieRing L] (a : α → L) (i : α) :
    (of i).evalLie a = a i := rfl

@[simp]
theorem evalLie_mul {α L : Type*} [LieRing L] (a : α → L) (t₁ t₂ : FreeMagma α) :
    (t₁ * t₂).evalLie a = ⁅t₁.evalLie a, t₂.evalLie a⁆ := rfl

private theorem lie_mem_lowerCentralSeries_add {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (p q : ℕ) {x y : L}
    (hx : x ∈ LieModule.lowerCentralSeries R L L p)
    (hy : y ∈ LieModule.lowerCentralSeries R L L q) :
    ⁅x, y⁆ ∈ LieModule.lowerCentralSeries R L L (p + q + 1) := by
  induction p generalizing x y q with
  | zero =>
    rw [zero_add, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hy
  | succ p ih =>
    rw [LieModule.lowerCentralSeries_succ, ← LieSubmodule.mem_toSubmodule,
      LieSubmodule.lieIdeal_oper_eq_linear_span'] at hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨u, _, v, hv, rfl⟩ := hz
      have hjac : ⁅⁅u, v⁆, y⁆ = ⁅u, ⁅v, y⁆⁆ - ⁅v, ⁅u, y⁆⁆ := by
        rw [leibniz_lie u v y, add_sub_cancel_right]
      rw [hjac]
      have h1 : ⁅u, ⁅v, y⁆⁆ ∈ LieModule.lowerCentralSeries R L L ((p + 1) + q + 1) := by
        have hidx : (p + 1) + q + 1 = (p + q + 1) + 1 := by omega
        rw [hidx, LieModule.lowerCentralSeries_succ]
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) (ih q hv hy)
      have h2 : ⁅v, ⁅u, y⁆⁆ ∈ LieModule.lowerCentralSeries R L L ((p + 1) + q + 1) := by
        have huy : ⁅u, y⁆ ∈ LieModule.lowerCentralSeries R L L (q + 1) := by
          rw [LieModule.lowerCentralSeries_succ]
          exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top u) hy
        have hidx : (p + 1) + q + 1 = p + (q + 1) + 1 := by omega
        rw [hidx]
        exact ih (q + 1) hv huy
      exact Submodule.sub_mem _ h1 h2
    | zero =>
      rw [zero_lie]
      exact Submodule.zero_mem _
    | add z₁ z₂ _ _ hz₁ hz₂ =>
      rw [add_lie]
      exact Submodule.add_mem _ hz₁ hz₂
    | smul c z _ hz =>
      rw [smul_lie]
      exact Submodule.smul_mem _ c hz

/-- Evaluating a magma tree `t` in an `R`-Lie algebra `L` lands in the `(t.weight - 1)`-st term
of the zero-based lower central series of `L`. -/
theorem evalLie_mem_lowerCentralSeries {R α L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (a : α → L) (t : FreeMagma α) :
    t.evalLie a ∈ LieModule.lowerCentralSeries R L L (t.weight - 1) := by
  induction t with
  | ih1 _ =>
    simp
  | ih2 t₁ t₂ ih₁ ih₂ =>
    rw [evalLie_mul, weight_mul]
    have hw₁ := one_le_weight t₁
    have hw₂ := one_le_weight t₂
    have hidx : (t₁.weight + t₂.weight) - 1 = (t₁.weight - 1) + (t₂.weight - 1) + 1 := by omega
    rw [hidx]
    exact lie_mem_lowerCentralSeries_add (t₁.weight - 1) (t₂.weight - 1) ih₁ ih₂

end FreeMagma

namespace LieAlgebra

section CommutatorReduction

private def leafCount {α : Type*} [DecidableEq α] (i : α) : FreeMagma α → ℕ
  | .of j => if j = i then 1 else 0
  | .mul t₁ t₂ => leafCount i t₁ + leafCount i t₂

private theorem weight_eq_sum_leafCount {n : ℕ} (t : FreeMagma (Fin n)) :
    t.weight = ∑ i : Fin n, leafCount i t := by
  induction t with
  | ih1 j =>
    simp [leafCount]
  | ih2 t₁ t₂ ih₁ ih₂ =>
    rw [FreeMagma.weight_mul, ih₁, ih₂, ← Finset.sum_add_distrib]
    rfl

private theorem evalLie_lift {α β L : Type*} [LieRing L]
    (φ : α → FreeMagma β) (a : β → L) (t : FreeMagma α) :
    (FreeMagma.lift φ t).evalLie a = t.evalLie (fun i ↦ (φ i).evalLie a) := by
  induction t with
  | ih1 i =>
    simp
  | ih2 t₁ t₂ ih₁ ih₂ =>
    rw [map_mul, FreeMagma.evalLie_mul, FreeMagma.evalLie_mul, ih₁, ih₂]

private theorem weight_lift_eq_sum_leafCount {n : ℕ} {β : Type*}
    (φ : Fin n → FreeMagma β) (t : FreeMagma (Fin n)) :
    (FreeMagma.lift φ t).weight = ∑ i : Fin n, leafCount i t * (φ i).weight := by
  induction t with
  | ih1 j =>
    simp [leafCount]
  | ih2 t₁ t₂ ih₁ ih₂ =>
    rw [map_mul, FreeMagma.weight_mul, ih₁, ih₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [leafCount]
    ring

private theorem weight_map_eq {α β : Type*} (f : α → β) (t : FreeMagma α) :
    (FreeMagma.map f t).weight = t.weight := by
  induction t with
  | ih1 _ => rfl
  | ih2 t₁ t₂ ih₁ ih₂ =>
    rw [map_mul, FreeMagma.weight_mul, FreeMagma.weight_mul, ih₁, ih₂]

private theorem evalLie_map {α β L : Type*} [LieRing L]
    (f : α → β) (a : β → L) (t : FreeMagma α) :
    (FreeMagma.map f t).evalLie a = t.evalLie (a ∘ f) := by
  induction t with
  | ih1 _ => rfl
  | ih2 t₁ t₂ ih₁ ih₂ =>
    rw [map_mul, FreeMagma.evalLie_mul, FreeMagma.evalLie_mul, ih₁, ih₂]

private theorem list_ofFn_split_adj {L : Type*} {n : ℕ} (f : Fin n → L) {j : ℕ} (hj : j + 1 < n) :
    List.ofFn f =
      List.ofFn (fun r : Fin j ↦ f ⟨r, by omega⟩) ++
        f ⟨j, by omega⟩ :: f ⟨j + 1, hj⟩ ::
          List.ofFn (fun r : Fin (n - (j + 2)) ↦ f ⟨j + 2 + r, by omega⟩) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_cons]
    omega
  · intro idx h1 h2
    simp only [List.getElem_ofFn]
    by_cases hlt1 : idx < j
    · rw [List.getElem_append_left (by simpa using hlt1)]
      simp
    · rw [List.getElem_append_right (by simpa using hlt1)]
      simp only [List.length_ofFn]
      rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hlt1) with rfl | hgt1
      · simp
      · have hsub1 : idx - j = (idx - (j + 1)) + 1 := by omega
        simp only [hsub1, List.getElem_cons_succ]
        rcases Nat.eq_or_lt_of_le (by omega : j + 1 ≤ idx) with rfl | hgt2
        · simp
        · have hsub2 : idx - (j + 1) = (idx - (j + 2)) + 1 := by omega
          simp only [hsub2, List.getElem_cons_succ, List.getElem_ofFn]
          congr 1
          ext
          dsimp
          omega

private theorem list_ofFn_insert_single {L : Type*} {n : ℕ} (f : Fin (n - 1) → L)
    {j : ℕ} (hj : j + 1 < n) :
    List.ofFn f =
      List.ofFn (fun r : Fin j ↦ f ⟨r, by omega⟩) ++
        f ⟨j, by omega⟩ :: List.ofFn (fun r : Fin (n - (j + 2)) ↦ f ⟨j + 1 + r, by omega⟩) := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_append, List.length_cons]
    omega
  · intro idx h1 h2
    simp only [List.getElem_ofFn]
    by_cases hlt1 : idx < j
    · rw [List.getElem_append_left (by simpa using hlt1)]
      simp
    · rw [List.getElem_append_right (by simpa using hlt1)]
      simp only [List.length_ofFn]
      rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hlt1) with rfl | hgt1
      · simp
      · have hsub1 : idx - j = (idx - (j + 1)) + 1 := by omega
        simp only [hsub1, List.getElem_cons_succ, List.getElem_ofFn]
        congr 1
        ext
        dsimp
        omega

private def multilinearTreeSpan (R : Type*) {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (n : ℕ) (b : L) (c : Fin n → L) : Submodule R L :=
  Submodule.span R {z : L | ∃ (us : Fin (n - 1) → FreeMagma (Fin n)),
    (∀ i : Fin n, ∑ r : Fin (n - 1), leafCount i (us r) = 1) ∧
      z = LieRing.leftNormedBracket (b :: List.ofFn (fun r ↦ (us r).evalLie c))}

private theorem adj_swap_diff_mem_multilinearTreeSpan {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {n : ℕ} (hn2 : 2 ≤ n) (b : L) (c : Fin n → L)
    (σ : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    LieRing.leftNormedBracket (b :: List.ofFn (fun i ↦ c (σ i))) -
      LieRing.leftNormedBracket
        (b :: List.ofFn (fun i ↦ c ((σ * Equiv.swap (⟨(j : ℕ), by omega⟩ : Fin n)
          (⟨(j : ℕ) + 1, by omega⟩ : Fin n)) i))) ∈
      multilinearTreeSpan R n b c := by
  have hj : (j : ℕ) + 1 < n := by omega
  let s : Equiv.Perm (Fin n) := Equiv.swap ⟨(j : ℕ), by omega⟩ ⟨(j : ℕ) + 1, hj⟩
  let xs : List L := b :: List.ofFn (fun r : Fin j ↦ c (σ ⟨r, by omega⟩))
  let ys : List L := List.ofFn (fun r : Fin (n - (j + 2)) ↦ c (σ ⟨j + 2 + r, by omega⟩))
  let u : L := c (σ ⟨(j : ℕ), by omega⟩)
  let v : L := c (σ ⟨(j : ℕ) + 1, hj⟩)
  have hL1 : b :: List.ofFn (fun i ↦ c (σ i)) = xs ++ u :: v :: ys := by
    rw [list_ofFn_split_adj (fun i ↦ c (σ i)) hj]
    rfl
  have hL2 : b :: List.ofFn (fun i ↦ c ((σ * s) i)) = xs ++ v :: u :: ys := by
    rw [list_ofFn_split_adj (fun i ↦ c ((σ * s) i)) hj]
    dsimp only [xs, ys, u, v, List.cons_append]
    refine congrArg (b :: ·) ?_
    congr 1
    · apply congrArg List.ofFn
      funext r
      have hne1 : (⟨r, by omega⟩ : Fin n) ≠ ⟨(j : ℕ), by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : (⟨r, by omega⟩ : Fin n) ≠ ⟨(j : ℕ) + 1, hj⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [Equiv.Perm.mul_apply, s, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    · congr 1
      · simp [Equiv.Perm.mul_apply, s]
      · congr 1
        · simp [Equiv.Perm.mul_apply, s]
        · apply congrArg List.ofFn
          funext r
          have hne1 : (⟨(j : ℕ) + 2 + r, by omega⟩ : Fin n) ≠ ⟨(j : ℕ), by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : (⟨(j : ℕ) + 2 + r, by omega⟩ : Fin n) ≠ ⟨(j : ℕ) + 1, hj⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          simp [Equiv.Perm.mul_apply, s, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  rw [hL1, hL2, LieRing.leftNormedBracket_swap_adj (List.cons_ne_nil _ _) u v]
  apply Submodule.subset_span
  let us : Fin (n - 1) → FreeMagma (Fin n) := fun r ↦
    if r < j then FreeMagma.of (σ ⟨r, by omega⟩)
    else if r = j then
      FreeMagma.of (σ ⟨(j : ℕ), by omega⟩) * FreeMagma.of (σ ⟨(j : ℕ) + 1, hj⟩)
    else FreeMagma.of (σ ⟨r + 1, by omega⟩)
  refine ⟨us, ?_, ?_⟩
  · intro i
    have hsplit := Finset.add_sum_erase Finset.univ (fun r : Fin (n - 1) ↦ leafCount i (us r))
      (Finset.mem_univ j)
    rw [← hsplit]
    have husj : leafCount i (us j) =
        (if σ ⟨(j : ℕ), by omega⟩ = i then 1 else 0) +
          (if σ ⟨(j : ℕ) + 1, hj⟩ = i then 1 else 0) := by
      simp [us, leafCount]
    rw [husj]
    let embFn : Fin (n - 1) → Fin n := fun r ↦ if r < j then ⟨r, by omega⟩ else ⟨r + 1, by omega⟩
    let emb : Fin (n - 1) ↪ Fin n :=
      ⟨embFn, by
        intro r₁ r₂ hEq
        ext
        dsimp only [embFn] at hEq
        by_cases h1 : r₁ < j <;> by_cases h2 : r₂ < j <;>
          simp only [h1, h2, ↓reduceIte, Fin.mk.injEq] at hEq <;> omega⟩
    have herase_sum : (∑ r ∈ Finset.univ.erase j, leafCount i (us r)) =
        ∑ r ∈ Finset.univ.erase j, if σ (emb r) = i then 1 else 0 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrne : r ≠ j := Finset.ne_of_mem_erase hr
      change leafCount i (us r) = if σ (embFn r) = i then 1 else 0
      by_cases hlt : r < j
      · simp [us, embFn, hlt, leafCount]
      · simp [us, embFn, hlt, hrne, leafCount]
    rw [herase_sum, ← Finset.sum_map (s := Finset.univ.erase j) (e := emb)
      (f := fun p ↦ if σ p = i then 1 else 0)]
    have hmap_eq : (Finset.univ.erase j).map emb =
        (Finset.univ.erase ⟨(j : ℕ), by omega⟩).erase ⟨(j : ℕ) + 1, hj⟩ := by
      ext p
      simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨r, hrne, rfl⟩
        change (embFn r ≠ ⟨(j : ℕ) + 1, hj⟩ ∧ embFn r ≠ ⟨(j : ℕ), by omega⟩)
        dsimp only [embFn]
        by_cases hlt : r < j
        · simp only [hlt, ↓reduceIte]
          refine ⟨?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
        · simp only [hlt, ↓reduceIte]
          have hrne' : (r : ℕ) ≠ j := fun h ↦ hrne (Fin.ext h)
          refine ⟨?_, ?_⟩ <;> intro h <;> have := congrArg Fin.val h <;> dsimp at this <;> omega
      · rintro ⟨hp2, hp1⟩
        have hv1 : (p : ℕ) ≠ j := fun h ↦ hp1 (Fin.ext h)
        have hv2 : (p : ℕ) ≠ j + 1 := fun h ↦ hp2 (Fin.ext h)
        by_cases hlt : (p : ℕ) < j
        · refine ⟨⟨p, by omega⟩, ?_, ?_⟩
          · intro h; have := congrArg Fin.val h; dsimp at this; omega
          · change embFn ⟨p, by omega⟩ = p
            have hfin : (⟨p, by omega⟩ : Fin (n - 1)) < j := hlt
            simp [embFn, hfin]
        · refine ⟨⟨p - 1, by omega⟩, ?_, ?_⟩
          · intro h; have := congrArg Fin.val h; dsimp at this; omega
          · change embFn ⟨p - 1, by omega⟩ = p
            have hnotlt : ¬ ((⟨p - 1, by omega⟩ : Fin (n - 1)) < j) := by
              change ¬ ((p : ℕ) - 1 < (j : ℕ))
              omega
            simp only [embFn, hnotlt, ↓reduceIte]
            ext; dsimp; omega
    rw [hmap_eq]
    have hne12 : (⟨(j : ℕ) + 1, hj⟩ : Fin n) ≠ ⟨(j : ℕ), by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have htotal : (∑ p : Fin n, if σ p = i then 1 else 0) = 1 := by
      rw [Finset.sum_boole, Nat.cast_id, Finset.card_eq_one]
      refine ⟨σ.symm i, ?_⟩
      ext p
      simp [Equiv.eq_symm_apply]
    have h1 := Finset.add_sum_erase Finset.univ (fun p : Fin n ↦ if σ p = i then 1 else 0)
      (Finset.mem_univ (⟨(j : ℕ), by omega⟩ : Fin n))
    have h2 := Finset.add_sum_erase (Finset.univ.erase (⟨(j : ℕ), by omega⟩ : Fin n))
      (fun p : Fin n ↦ if σ p = i then 1 else 0)
      (Finset.mem_erase.mpr ⟨hne12, Finset.mem_univ _⟩)
    omega
  · congr 1
    rw [list_ofFn_insert_single (fun r ↦ (us r).evalLie c) hj]
    dsimp only [xs, ys, u, v, List.cons_append]
    refine congrArg (b :: ·) ?_
    congr 1
    · apply congrArg List.ofFn
      funext r
      have hlt : (⟨r, by omega⟩ : Fin (n - 1)) < j := r.2
      simp [us, hlt]
    · congr 1
      · simp [us]
      · apply congrArg List.ofFn
        funext r
        have hnotlt : ¬ ((⟨(j : ℕ) + 1 + (r : ℕ), by omega⟩ : Fin (n - 1)) < j) := by
          change ¬ ((j : ℕ) + 1 + (r : ℕ) < (j : ℕ))
          omega
        have hne : (⟨(j : ℕ) + 1 + (r : ℕ), by omega⟩ : Fin (n - 1)) ≠ j := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        simp only [us, hnotlt, hne, ↓reduceIte, FreeMagma.evalLie_of]
        congr 2
        ext
        dsimp
        omega

private theorem base_mem_multilinearTreeSpan {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {n : ℕ} (hn2 : 2 ≤ n) (hfact : IsUnit ((n.factorial : ℕ) : R))
    [LieRing.IsBoundedEngel n L] (b : L) (c : Fin n → L) :
    LieRing.leftNormedBracket (b :: List.ofFn c) ∈ multilinearTreeSpan R n b c := by
  let W : Submodule R L := multilinearTreeSpan R n b c
  let P : Equiv.Perm (Fin n) → L := fun σ ↦
    LieRing.leftNormedBracket (b :: List.ofFn (fun i ↦ c (σ i)))
  have hperm : ∀ σ : Equiv.Perm (Fin n), P 1 - P σ ∈ W := by
    let m := n - 1
    have hmn : m + 1 = n := by omega
    let e : Fin (m + 1) ≃ Fin n := finCongr hmn
    have hgen : ∀ τ : Equiv.Perm (Fin n), ∀ j : Fin m,
        P τ - P (τ * Equiv.swap (e j.castSucc) (e j.succ)) ∈ W := by
      intro τ j
      have hj' : (j : ℕ) < n - 1 := by omega
      have hswap_eq : Equiv.swap (e j.castSucc) (e j.succ) =
          Equiv.swap (⟨((⟨j, hj'⟩ : Fin (n - 1)) : ℕ), by omega⟩ : Fin n)
            (⟨((⟨j, hj'⟩ : Fin (n - 1)) : ℕ) + 1, by omega⟩ : Fin n) := rfl
      rw [hswap_eq]
      exact adj_swap_diff_mem_multilinearTreeSpan (R := R) hn2 b c τ ⟨j, hj'⟩
    suffices hall : ∀ π : Equiv.Perm (Fin (m + 1)),
        ∀ τ : Equiv.Perm (Fin n), P τ - P (τ * Equiv.permCongrHom e π) ∈ W by
      intro σ
      have h1 := hall ((Equiv.permCongrHom e).symm σ) 1
      rw [MulEquiv.apply_symm_apply, one_mul] at h1
      exact h1
    intro π
    have hmem : π ∈ Submonoid.closure
        (Set.range fun j : Fin m ↦ Equiv.swap j.castSucc j.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ m]
      exact Submonoid.mem_top π
    refine Submonoid.closure_induction
      (motive := fun π _ ↦ ∀ τ : Equiv.Perm (Fin n), P τ - P (τ * Equiv.permCongrHom e π) ∈ W)
      ?_ ?_ ?_ hmem
    · rintro _ ⟨j, rfl⟩ τ
      have hcongr_swap : Equiv.permCongrHom e (Equiv.swap j.castSucc j.succ) =
          Equiv.swap (e j.castSucc) (e j.succ) := by
        ext i
        rw [Equiv.permCongrHom_coe, Equiv.permCongr_apply]
        by_cases h1 : i = e j.castSucc
        · subst h1
          simp
        · by_cases h2 : i = e j.succ
          · subst h2
            simp
          · have h1' : e.symm i ≠ j.castSucc := fun h ↦ h1 (e.symm_apply_eq.mp h)
            have h2' : e.symm i ≠ j.succ := fun h ↦ h2 (e.symm_apply_eq.mp h)
            rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.apply_symm_apply,
              Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hcongr_swap]
      exact hgen τ j
    · intro τ
      rw [map_one, mul_one, sub_self]
      exact W.zero_mem
    · intro π₁ π₂ _ _ ih₁ ih₂ τ
      have h1 := ih₁ τ
      have h2 := ih₂ (τ * Equiv.permCongrHom e π₁)
      have hsum := W.add_mem h1 h2
      rw [sub_add_sub_cancel] at hsum
      rwa [map_mul, ← mul_assoc]
  have hsum_mem : (∑ σ : Equiv.Perm (Fin n), (P 1 - P σ)) ∈ W :=
    W.sum_mem fun σ _ ↦ hperm σ
  rw [Finset.sum_sub_distrib,
    LieRing.sum_perm_leftNormedBracket_eq_zero (by omega : 1 ≤ n) b c, sub_zero,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul R] at hsum_mem
  obtain ⟨u, hu⟩ := hfact
  rw [← hu] at hsum_mem
  have hsm := W.smul_mem (u⁻¹ : Units R) hsum_mem
  rw [← mul_smul, Units.inv_mul, one_smul] at hsm
  exact hsm

/-- **Kostrikin's commutator reduction**: over a commutative ring `R` in which `n!` is a unit,
every left-normed bracket `[b, a_0, …, a_{k-1}]` of length `k ≥ n` in an `n`-Engel `R`-Lie
algebra (`1 ≤ n`) lies in the `R`-span of length-`(n - 1)` brackets
`[b, ev_a(t_0), …, ev_a(t_{n-2})]` whose magma trees have total weight `k`. -/
theorem leftNormedBracket_mem_span_commutatorTrees {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {n : ℕ} (hn : 1 ≤ n) (hfact : IsUnit ((n.factorial : ℕ) : R))
    [LieRing.IsBoundedEngel n L] {k : ℕ} (hk : n ≤ k) (b : L) (a : Fin k → L) :
    LieRing.leftNormedBracket (b :: List.ofFn a) ∈
      Submodule.span R {z : L | ∃ (ts : Fin (n - 1) → FreeMagma (Fin k)),
        (∑ j, (ts j).weight) = k ∧
          z = LieRing.leftNormedBracket (b :: List.ofFn (fun j ↦ (ts j).evalLie a))} := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hgt
  · have hab : IsLieAbelian L := LieRing.isBoundedEngel_one_iff_isLieAbelian.mp inferInstance
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [List.ofFn_succ, LieRing.leftNormedBracket_cons_cons, trivial_lie_zero L L b (a 0)]
    have hzero : List.foldl (fun acc z ↦ ⁅acc, z⁆) (0 : L) (List.ofFn (fun i : Fin m ↦ a i.succ)) =
        LieRing.leftNormedBracket ((0 : L) :: List.ofFn (fun i : Fin m ↦ a i.succ)) := rfl
    rw [hzero, LieRing.leftNormedBracket_zero_cons]
    exact Submodule.zero_mem _
  · have hn2 : 2 ≤ n := hgt
    induction k, hk using Nat.le_induction generalizing b with
    | base =>
      have hbase := base_mem_multilinearTreeSpan (R := R) hn2 hfact b a
      refine Submodule.span_mono ?_ hbase
      rintro z ⟨us, hcnt, rfl⟩
      refine ⟨us, ?_, rfl⟩
      simp_rw [weight_eq_sum_leafCount]
      rw [Finset.sum_comm]
      simp [hcnt]
    | succ k hk ih =>
      rw [List.ofFn_succ', List.concat_eq_append, LieRing.leftNormedBracket_cons_concat]
      let a' : Fin k → L := fun i ↦ a i.castSucc
      have hih : LieRing.leftNormedBracket (b :: List.ofFn a') ∈
          Submodule.span R {z : L | ∃ (ts : Fin (n - 1) → FreeMagma (Fin k)),
            (∑ j, (ts j).weight) = k ∧
              z = LieRing.leftNormedBracket (b :: List.ofFn (fun j ↦ (ts j).evalLie a'))} :=
        ih b a'
      let adR : L →ₗ[R] L :=
        { toFun := fun x ↦ ⁅x, a (Fin.last k)⁆
          map_add' := fun x y ↦ add_lie x y _
          map_smul' := fun r x ↦ smul_lie r x _ }
      change adR (LieRing.leftNormedBracket (b :: List.ofFn a')) ∈ _
      rw [← Submodule.mem_comap]
      refine Submodule.span_le.mpr ?_ hih
      rintro _ ⟨ts, hwt, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, adR, LinearMap.coe_mk, AddHom.coe_mk,
        ← LieRing.leftNormedBracket_cons_concat]
      let m := n - 1
      have hmn : m + 1 = n := by omega
      let c_m : Fin (m + 1) → L := Fin.snoc (fun j : Fin m ↦ (ts j).evalLie a') (a (Fin.last k))
      have hlist : b :: (List.ofFn (fun j ↦ (ts j).evalLie a') ++ [a (Fin.last k)]) =
          b :: List.ofFn c_m := by
        congr 1
        rw [List.ofFn_succ', List.concat_eq_append]
        simp [c_m]
        rfl
      rw [hlist]
      let e : Fin n ≃ Fin (m + 1) := finCongr hmn.symm
      let c_n : Fin n → L := c_m ∘ e
      have hofFn_c : List.ofFn c_m = List.ofFn c_n := by
        apply List.ext_getElem
        · simp [m, hmn]
        · intro idx h1 h2
          simp only [List.getElem_ofFn, c_n, Function.comp_apply]
          congr 1
      rw [hofFn_c]
      have hstep := base_mem_multilinearTreeSpan (R := R) hn2 hfact b c_n
      refine Submodule.span_mono ?_ hstep
      rintro z ⟨us, hcnt, rfl⟩
      let φ : Fin n → FreeMagma (Fin (k + 1)) := fun i ↦
        Fin.lastCases (FreeMagma.of (Fin.last k))
          (fun j : Fin m ↦ FreeMagma.map Fin.castSucc (ts j)) (e i)
      have hφ_eval : ∀ i : Fin n, (φ i).evalLie a = c_n i := by
        intro i
        dsimp only [φ, c_n, c_m, Function.comp_apply]
        refine Fin.lastCases ?_ ?_ (e i)
        · simp
        · intro j
          simp [evalLie_map, a', Function.comp_def]
      have hφ_wt : ∀ i : Fin n, (φ i).weight =
          Fin.lastCases 1 (fun j : Fin m ↦ (ts j).weight) (e i) := by
        intro i
        dsimp only [φ]
        refine Fin.lastCases ?_ ?_ (e i)
        · simp
        · intro j
          simp [weight_map_eq]
      refine ⟨fun r ↦ FreeMagma.lift φ (us r), ?_, ?_⟩
      · simp_rw [weight_lift_eq_sum_leafCount]
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, hcnt, one_mul, hφ_wt]
        rw [Equiv.sum_comp e (Fin.lastCases 1 (fun j : Fin m ↦ (ts j).weight)),
          Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
        dsimp only [m]
        omega
      · congr 1
        refine congrArg (b :: ·) ?_
        apply congrArg List.ofFn
        funext r
        rw [evalLie_lift]
        congr 1
        funext i
        exact (hφ_eval i).symm

end CommutatorReduction

end LieAlgebra
