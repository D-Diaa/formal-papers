module

public import PaperLib.Combinatorics.OrderPolytope.EhrhartPolynomial

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Positivity

/-!
# Topological Interior, Strict $P$-Partitions, and Ehrhart–Macdonald Reciprocity for Order Polytopes

This module characterizes the topological interior of the order polytope $\mathcal{O}(P)$ of a
finite partially ordered set $P$, establishes Stanley's strict $P$-partition decomposition for
interior integer lattice points, and proves Ehrhart–Macdonald reciprocity and its Gorenstein
reflection corollary under standard Lean axioms (Stanley, *Discrete Comput. Geom.* 1 (1986), 9–23;
Beck and Robins, *Computing the Continuous Discretely*, 2nd ed., 2015):

1. **Topological interior and interior lattice points**: proves that
   `interior (Order.orderPolytope P)` is cut out by strict box bounds $0 < x_a < 1$ and strict
   comparability inequalities $a < b \implies x_a < x_b$, defines the $t$-th interior lattice set
   `Order.orderPolytopeInteriorLatticeSet P t` and count
   `Order.orderPolytopeInteriorLatticeCount P t`, and proves finiteness and vanishing at $t = 1$
   for nonempty posets.
2. **Strict Stanley $P$-partition decomposition and Ehrhart–Macdonald reciprocity**: decomposes
   strict poset maps $P \to \mathrm{Fin}\, (t - 1)$ over the Jordan–Hölder set
   `Order.jordanHolderSet P ω` via stable sorting, proves
   `Order.orderPolytopeInteriorLatticeCount_eq_sum_jordanHolderSet_choose`, and deduces
   $L_{\mathcal{O}(P)}(-t) = (-1)^{|P|} |(t \mathcal{O}(P)^{\circ}) \cap \mathbb{Z}^P|$ for all
   integers $t \ge 1$ (`Order.orderPolytope_ehrhartReciprocity`), together with `OrderIso` and
   `OrderDual` invariance of interior lattice counts, negative-integer root characterization, and
   the Gorenstein reflection principle.
3. **Diamond poset benchmark**: evaluates interior lattice counts and negative-integer Ehrhart
   values on $\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2$ at $t = 3$ and $t = 4$.

## Main declarations

- `Order.mem_interior_orderPolytope`, `Order.interior_orderPolytope`: characterization of the
  topological interior $\mathcal{O}(P)^{\circ}$ by strict inequalities.
- `Order.orderPolytopeInteriorLatticeSet`, `Order.mem_orderPolytopeInteriorLatticeSet_iff`,
  `Order.finite_orderPolytopeInteriorLatticeSet`, `Order.orderPolytopeInteriorLatticeCount`,
  `Order.orderPolytopeInteriorLatticeCount_one`: interior dilation lattice sets and counts.
- `Order.orderPolytopeInteriorLatticeCount_eq_sum_jordanHolderSet_choose`: strict Stanley
  $P$-partition binomial decomposition over `Order.jordanHolderSet P ω`.
- `Order.orderPolytope_ehrhartReciprocity`,
  `OrderIso.orderPolytopeInteriorLatticeCount_eq`,
  `Order.orderPolytopeInteriorLatticeCount_orderDual`,
  `Order.eval_neg_nat_orderPolytopeEhrhartPoly_eq_zero_iff`,
  `Order.eval_neg_sub_orderPolytopeEhrhartPoly_of_interiorLatticeCount_eq`: Ehrhart–Macdonald
  reciprocity, invariance of interior counts, negative-integer root criterion, and Gorenstein
  functional equation.
- `Order.eval_neg_three_orderPolytopeEhrhartPoly_fin_two_prod`,
  `Order.orderPolytopeInteriorLatticeCount_fin_two_prod_three`,
  `Order.eval_neg_four_orderPolytopeEhrhartPoly_fin_two_prod`,
  `Order.orderPolytopeInteriorLatticeCount_fin_two_prod_four`: concrete reciprocity evaluations on
  $\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2$.
-/

public section

open scoped Pointwise Polynomial

namespace Order

/-! ### Topological interior and interior dilation lattice points -/

section Interior

/-- Membership characterization of `interior (Order.orderPolytope P)` for any finite poset $P$:
a vector $x : P \to \mathbb{R}$ lies in the interior of $\mathcal{O}(P)$ if and only if
$0 < x_a < 1$ for every $a \in P$ and $x_a < x_b$ whenever $a < b$ in $P$. -/
theorem mem_interior_orderPolytope {P : Type*} [PartialOrder P] [Finite P] {x : P → ℝ} :
    x ∈ interior (orderPolytope P) ↔
      (∀ a : P, 0 < x a ∧ x a < 1) ∧ ∀ ⦃a b : P⦄, a < b → x a < x b := by
  classical
  constructor
  · intro hx
    have hpert : ∀ v : P → ℝ, ∃ δ : ℝ, 0 < δ ∧ x + δ • v ∈ orderPolytope P := fun v ↦ by
      have hcont : Continuous (fun r : ℝ ↦ x + r • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hnhds : {r : ℝ | x + r • v ∈ interior (orderPolytope P)} ∈ nhds (0 : ℝ) :=
        hcont.continuousAt.preimage_mem_nhds
          (isOpen_interior.mem_nhds (by simpa using hx))
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
      refine ⟨ε / 2, half_pos hε, interior_subset (hball ?_)⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    refine ⟨fun a ↦ ⟨?_, ?_⟩, fun a b hab ↦ ?_⟩
    · let v : P → ℝ := fun c ↦ if c = a then -1 else 0
      obtain ⟨δ, hδ, hy⟩ := hpert v
      have h0 : 0 ≤ (x + δ • v) a := ((mem_orderPolytope.mp hy).1 a).1
      simp only [v, Pi.add_apply, Pi.smul_apply, ↓reduceIte, smul_eq_mul, mul_neg, mul_one] at h0
      linarith
    · let v : P → ℝ := fun c ↦ if c = a then 1 else 0
      obtain ⟨δ, hδ, hy⟩ := hpert v
      have h1 : (x + δ • v) a ≤ 1 := ((mem_orderPolytope.mp hy).1 a).2
      simp only [v, Pi.add_apply, Pi.smul_apply, ↓reduceIte, smul_eq_mul, mul_one] at h1
      linarith
    · let v : P → ℝ := fun c ↦ if c = a then 1 else 0
      obtain ⟨δ, hδ, hy⟩ := hpert v
      have hle : (x + δ • v) a ≤ (x + δ • v) b := (mem_orderPolytope.mp hy).2 hab.le
      simp only [v, Pi.add_apply, Pi.smul_apply, ↓reduceIte, hab.ne', smul_eq_mul,
        mul_one, mul_zero, add_zero] at hle
      linarith
  · intro ⟨h01, hlt⟩
    let U₁ : Set (P → ℝ) := ⋂ a : P, {y : P → ℝ | 0 < y a} ∩ {y : P → ℝ | y a < 1}
    let U₂ : Set (P → ℝ) := ⋂ p : {p : P × P // p.1 < p.2}, {y : P → ℝ | y p.1.1 < y p.1.2}
    have hU₁ : IsOpen U₁ := isOpen_iInter_of_finite fun a ↦
      (isOpen_lt continuous_const (continuous_apply a)).inter
        (isOpen_lt (continuous_apply a) continuous_const)
    have hU₂ : IsOpen U₂ := isOpen_iInter_of_finite fun p ↦
      isOpen_lt (continuous_apply p.1.1) (continuous_apply p.1.2)
    refine mem_interior.mpr ⟨U₁ ∩ U₂, fun y ⟨hy₁, hy₂⟩ ↦ mem_orderPolytope.mpr ⟨fun a ↦ ?_, ?_⟩,
      hU₁.inter hU₂, Set.mem_iInter.mpr h01, Set.mem_iInter.mpr fun p ↦ hlt p.2⟩
    · have ha := Set.mem_iInter.mp hy₁ a
      exact ⟨ha.1.le, ha.2.le⟩
    · intro a b hab
      rcases eq_or_lt_of_le hab with rfl | hab'
      · exact le_rfl
      · exact (Set.mem_iInter.mp hy₂ ⟨(a, b), hab'⟩).le

/-- Explicit set description of `interior (Order.orderPolytope P)` for a finite poset $P$. -/
theorem interior_orderPolytope (P : Type*) [PartialOrder P] [Finite P] :
    interior (orderPolytope P) =
      {x : P → ℝ | (∀ a : P, 0 < x a ∧ x a < 1) ∧ ∀ ⦃a b : P⦄, a < b → x a < x b} :=
  Set.ext fun _ ↦ mem_interior_orderPolytope

/-- The set of integer lattice points in the $t$-th dilation of the open interior
$\mathcal{O}(P)^{\circ}$ of the order polytope of $P$. -/
@[expose]
def orderPolytopeInteriorLatticeSet (P : Type*) [PartialOrder P] (t : ℕ) : Set (P → ℤ) :=
  {z : P → ℤ | (fun a ↦ (z a : ℝ)) ∈ (t : ℝ) • interior (orderPolytope P)}

/-- Definitional characterization of `Order.orderPolytopeInteriorLatticeSet`. -/
theorem orderPolytopeInteriorLatticeSet_def (P : Type*) [PartialOrder P] (t : ℕ) :
    orderPolytopeInteriorLatticeSet P t =
      {z : P → ℤ | (fun a ↦ (z a : ℝ)) ∈ (t : ℝ) • interior (orderPolytope P)} := rfl

@[simp, grind =]
lemma mem_orderPolytopeInteriorLatticeSet {P : Type*} [PartialOrder P] {t : ℕ} {z : P → ℤ} :
    z ∈ orderPolytopeInteriorLatticeSet P t ↔
      (fun a ↦ (z a : ℝ)) ∈ (t : ℝ) • interior (orderPolytope P) := Iff.rfl

/-- For a finite poset $P$ and any integer dilation $t \ge 1$, an integer vector
$z : P \to \mathbb{Z}$ lies in `Order.orderPolytopeInteriorLatticeSet P t` if and only if
$0 < z_a < t$ for all $a \in P$ and $z_a < z_b$ whenever $a < b$ in $P$. -/
theorem mem_orderPolytopeInteriorLatticeSet_iff {P : Type*} [PartialOrder P] [Finite P] {t : ℕ}
    (ht : 1 ≤ t) {z : P → ℤ} :
    z ∈ orderPolytopeInteriorLatticeSet P t ↔
      (∀ a : P, 0 < z a ∧ z a < (t : ℤ)) ∧ ∀ ⦃a b : P⦄, a < b → z a < z b := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  rw [mem_orderPolytopeInteriorLatticeSet, Set.mem_smul_set]
  constructor
  · rintro ⟨x, hx, htx⟩
    have hx' := mem_interior_orderPolytope.mp hx
    have hval : ∀ a, (z a : ℝ) = (t : ℝ) * x a := fun a ↦ (congrFun htx a).symm
    refine ⟨fun a ↦ ⟨?_, ?_⟩, fun a b hab ↦ ?_⟩
    · have h0 : (0 : ℝ) < (z a : ℝ) := by rw [hval a]; exact mul_pos ht_pos (hx'.1 a).1
      exact_mod_cast h0
    · have h1 : (z a : ℝ) < (t : ℝ) := by
        rw [hval a]
        calc
          (t : ℝ) * x a < (t : ℝ) * 1 := mul_lt_mul_of_pos_left (hx'.1 a).2 ht_pos
          _ = (t : ℝ) := mul_one _
      exact_mod_cast h1
    · have hlt : (z a : ℝ) < (z b : ℝ) := by
        rw [hval a, hval b]
        exact mul_lt_mul_of_pos_left (hx'.2 hab) ht_pos
      exact_mod_cast hlt
  · intro ⟨h0t, hlt⟩
    refine ⟨fun a ↦ (z a : ℝ) / (t : ℝ), mem_interior_orderPolytope.mpr ⟨fun a ↦ ⟨?_, ?_⟩, ?_⟩,
      funext fun a ↦ mul_div_cancel₀ _ ht_pos.ne'⟩
    · exact div_pos (by exact_mod_cast (h0t a).1) ht_pos
    · rw [div_lt_one ht_pos]
      exact_mod_cast (h0t a).2
    · intro a b hab
      exact div_lt_div_of_pos_right (by exact_mod_cast hlt hab) ht_pos

/-- For any finite poset $P$ and any $t \in \mathbb{N}$,
`Order.orderPolytopeInteriorLatticeSet P t` is finite. -/
theorem finite_orderPolytopeInteriorLatticeSet (P : Type*) [PartialOrder P] [Finite P] (t : ℕ) :
    (orderPolytopeInteriorLatticeSet P t).Finite := by
  have := finite_orderPolytopeLatticeSet P t
  refine (Set.toFinite (orderPolytopeLatticeSet P t)).subset fun z hz ↦ ?_
  rw [mem_orderPolytopeLatticeSet_iff_mem_smul]
  exact Set.smul_set_mono interior_subset hz

/-- The number $|(t \mathcal{O}(P)^{\circ}) \cap \mathbb{Z}^P|$ of interior integer lattice points
in the $t$-th dilation of $\mathcal{O}(P)$. -/
@[expose]
noncomputable def orderPolytopeInteriorLatticeCount (P : Type*) [PartialOrder P] (t : ℕ) : ℕ :=
  Set.ncard (orderPolytopeInteriorLatticeSet P t)

/-- Definitional characterization of `Order.orderPolytopeInteriorLatticeCount`. -/
theorem orderPolytopeInteriorLatticeCount_def (P : Type*) [PartialOrder P] (t : ℕ) :
    orderPolytopeInteriorLatticeCount P t = Set.ncard (orderPolytopeInteriorLatticeSet P t) := rfl

/-- For any nonempty finite poset $P$, the open order polytope $\mathcal{O}(P)^{\circ}$ contains
no integer lattice points. -/
@[simp, grind =]
theorem orderPolytopeInteriorLatticeCount_one (P : Type*) [PartialOrder P] [Finite P]
    [Nonempty P] :
    orderPolytopeInteriorLatticeCount P 1 = 0 := by
  have hempty : orderPolytopeInteriorLatticeSet P 1 = ∅ := by
    ext z
    rw [mem_orderPolytopeInteriorLatticeSet_iff le_rfl]
    simp only [Nat.cast_one, Set.mem_empty_iff_false, iff_false, not_and]
    intro h01
    obtain ⟨a⟩ := ‹Nonempty P›
    have ha := h01 a
    omega
  rw [orderPolytopeInteriorLatticeCount_def, hempty, Set.ncard_empty]

end Interior

/-! ### Strict $P$-partition decomposition and Ehrhart–Macdonald reciprocity -/

section Reciprocity

private def strictPosetMapEquivInteriorLatticeSet {P : Type*} [PartialOrder P] [Finite P]
    {t : ℕ} (ht : 1 ≤ t) :
    {g : P → Fin (t - 1) // ∀ ⦃a b : P⦄, a < b → g a < g b} ≃
      orderPolytopeInteriorLatticeSet P t where
  toFun g :=
    ⟨fun a ↦ ((g.1 a : ℕ) : ℤ) + 1,
      (mem_orderPolytopeInteriorLatticeSet_iff ht).mpr
        ⟨fun a ↦ by
          have ha := (g.1 a).isLt
          exact ⟨by omega, by omega⟩,
        fun a b hab ↦ by
          have hlt : (g.1 a : ℕ) < (g.1 b : ℕ) := g.2 hab
          omega⟩⟩
  invFun z :=
    ⟨fun a ↦
      have hz := ((mem_orderPolytopeInteriorLatticeSet_iff ht).mp z.2).1 a
      ⟨(z.1 a - 1).toNat, by omega⟩,
      fun a b hab ↦ by
        have hza := (((mem_orderPolytopeInteriorLatticeSet_iff ht).mp z.2).1 a).1
        have hzb := (((mem_orderPolytopeInteriorLatticeSet_iff ht).mp z.2).1 b).1
        have hlt := ((mem_orderPolytopeInteriorLatticeSet_iff ht).mp z.2).2 hab
        simp only [Fin.lt_def]
        omega⟩
  left_inv g := by
    ext a
    simp only [add_sub_cancel_right, Int.toNat_natCast]
  right_inv z := by
    ext a
    have hza := (((mem_orderPolytopeInteriorLatticeSet_iff ht).mp z.2).1 a).1
    dsimp only
    omega

private def IsStrictSigmaCompatible {n s : ℕ} (σ : Equiv.Perm (Fin n)) (h : Fin n → Fin s) :
    Prop :=
  Monotone h ∧
    ∀ (i : Fin n) (hi : (i : ℕ) + 1 < n), σ i < σ ⟨(i : ℕ) + 1, hi⟩ → h i < h ⟨(i : ℕ) + 1, hi⟩

private lemma ge_of_eq_of_isStrictSigmaCompatible {n s : ℕ} {σ : Equiv.Perm (Fin n)}
    {h : Fin n → Fin s} (hcompat : IsStrictSigmaCompatible σ h) {a b : Fin n} (hab : a ≤ b)
    (heq : h a = h b) : σ b ≤ σ a := by
  have haux : ∀ d (j : Fin n), (j : ℕ) = (a : ℕ) + d → j ≤ b → σ j ≤ σ a := by
    intro d
    induction d with
    | zero => intro j hj _; exact (Fin.ext (by omega) : j = a) ▸ le_rfl
    | succ d ih =>
      intro j hj hjb
      let prev : Fin n := ⟨(a : ℕ) + d, by omega⟩
      have h1 : σ prev ≤ σ a := ih prev rfl (Fin.le_def.mpr (by simp [prev]; omega))
      have hval_eq : h prev = h j := le_antisymm
        (hcompat.1 (Fin.le_def.mpr (by simp [prev]; omega)))
        ((hcompat.1 hjb).trans (heq.symm.le.trans (hcompat.1 (Fin.le_def.mpr (by simp [prev])))))
      have h2 : σ j ≤ σ prev := by
        by_contra hgt
        have hprev_lt : (prev : ℕ) + 1 < n := by simp [prev]; omega
        have hj' : j = ⟨(prev : ℕ) + 1, hprev_lt⟩ := Fin.ext (by simp [prev]; omega)
        exact (hj' ▸ hcompat.2 prev hprev_lt (hj' ▸ lt_of_not_ge hgt)).ne hval_eq
      exact h2.trans h1
  exact haux ((b : ℕ) - (a : ℕ)) b (by omega) le_rfl

private def strictPosetMapEquivStrictSigmaCompatible {P : Type*} [PartialOrder P] {n s : ℕ}
    {ω : P ≃ Fin n} (hω : IsNaturalLabeling ω) :
    {g : P → Fin s // ∀ ⦃a b : P⦄, a < b → g a < g b} ≃
      Σ σ : jordanHolderSet P ω, {h : Fin n → Fin s // IsStrictSigmaCompatible σ.1 h} where
  toFun g :=
    let u : Fin n → Fin s := g.1 ∘ ω.symm
    let v : Fin n → Fin s := u ∘ Fin.revPerm
    let τ : Equiv.Perm (Fin n) := Tuple.sort v
    let σ : Equiv.Perm (Fin n) := Fin.revPerm * τ
    ⟨⟨σ, mem_jordanHolderSet.mpr fun x y hxy ↦ by
        have hlt : u (ω x) < u (ω y) := by
          simpa only [u, Function.comp_apply, Equiv.symm_apply_apply] using g.2 hxy
        by_contra hge
        have hmono : (v ∘ τ) (σ.symm (ω y)) ≤ (v ∘ τ) (σ.symm (ω x)) :=
          Tuple.monotone_sort v (le_of_not_gt hge)
        have hEq_u : v ∘ τ = u ∘ σ := funext fun _ ↦ rfl
        rw [hEq_u] at hmono
        have hge' : u (ω y) ≤ u (ω x) := by
          simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hmono
        exact not_lt_of_ge hge' hlt⟩,
      ⟨u ∘ σ,
        ⟨by
          have heq : u ∘ σ = v ∘ τ := funext fun _ ↦ rfl
          rw [heq]; exact Tuple.monotone_sort v,
        fun i hi hasc ↦ by
          have hτdes : τ ⟨(i : ℕ) + 1, hi⟩ < τ i := by
            simpa only [σ, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_lt_rev] using hasc
          have hle : (v ∘ τ) i ≤ (v ∘ τ) ⟨(i : ℕ) + 1, hi⟩ :=
            Tuple.monotone_sort v (Fin.le_def.mpr (Nat.le_succ (i : ℕ)))
          refine lt_of_le_of_ne hle fun heq ↦
            not_lt_of_ge
              (Tuple.isStable_sort v (Fin.le_def.mpr (Nat.le_succ (i : ℕ))) heq) hτdes⟩⟩⟩
  invFun p :=
    ⟨fun x ↦ p.2.1 (p.1.1.symm (ω x)), fun x y hxy ↦ by
      have hij : p.1.1.symm (ω x) < p.1.1.symm (ω y) := mem_jordanHolderSet.mp p.1.2 hxy
      have hωxy : p.1.1 (p.1.1.symm (ω x)) < p.1.1 (p.1.1.symm (ω y)) := by
        simpa only [Equiv.apply_symm_apply] using hω hxy
      exact lt_of_le_of_ne (p.2.2.1 hij.le) fun heq ↦
        not_lt_of_ge (ge_of_eq_of_isStrictSigmaCompatible p.2.2 hij.le heq) hωxy⟩
  left_inv g := Subtype.ext (funext fun x ↦ by
    let u : Fin n → Fin s := g.1 ∘ ω.symm
    let τ : Equiv.Perm (Fin n) := Tuple.sort (u ∘ Fin.revPerm)
    let σ : Equiv.Perm (Fin n) := Fin.revPerm * τ
    change (u ∘ σ) (σ.symm (ω x)) = g.1 x
    simp [u])
  right_inv p := by
    rcases p with ⟨⟨σ, hσ⟩, ⟨h, hcompat⟩⟩
    let τ : Equiv.Perm (Fin n) := Fin.revPerm * σ
    have hcomp : ((fun x ↦ h (σ.symm (ω x))) ∘ ω.symm) ∘ Fin.revPerm = h ∘ τ.symm := by
      funext k
      simp [τ, Equiv.Perm.mul_def, Fin.revPerm_apply]
    have hsort : Tuple.sort (h ∘ τ.symm) = τ := by
      symm
      refine Tuple.eq_sort_iff.mpr ⟨?_, fun a b hab heq ↦ ?_⟩
      · simpa only [show (h ∘ τ.symm) ∘ τ = h from funext fun _ ↦ by simp] using hcompat.1
      · have hEq : h a = h b := by
          simpa only [Function.comp_apply, Equiv.symm_apply_apply] using heq
        have hσge : σ b ≤ σ a := ge_of_eq_of_isStrictSigmaCompatible hcompat hab hEq
        simpa only [τ, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_le_rev] using hσge
    let σ_out : Equiv.Perm (Fin n) :=
      Fin.revPerm * Tuple.sort (((fun x ↦ h (σ.symm (ω x))) ∘ ω.symm) ∘ Fin.revPerm)
    have hσ_eq : σ_out = σ := by
      dsimp only [σ_out]
      rw [hcomp, hsort]
      ext k
      simp [τ, Fin.revPerm_apply]
    have hmk : ∀ (σ' : Equiv.Perm (Fin n)) (hσ' : σ' ∈ jordanHolderSet P ω)
        (h' : Fin n → Fin s) (hh' : IsStrictSigmaCompatible σ' h'), σ' = σ → h' = h →
        (⟨⟨σ', hσ'⟩, ⟨h', hh'⟩⟩ :
          Σ q : jordanHolderSet P ω, {f : Fin n → Fin s // IsStrictSigmaCompatible q.1 f}) =
          ⟨⟨σ, hσ⟩, ⟨h, hcompat⟩⟩ := by
      rintro _ _ _ _ rfl rfl; rfl
    refine hmk _ _ _ _ hσ_eq (funext fun i ↦ ?_)
    change ((fun x ↦ h (σ.symm (ω x))) ∘ ω.symm) (σ_out i) = h i
    rw [hσ_eq]; simp

private lemma orderEmbedding_id_le {n m : ℕ} (e : Fin n ↪o Fin m) (i : Fin n) :
    (i : ℕ) ≤ (e i : ℕ) := by
  have haux : ∀ (k : ℕ) (hk : k < n), k ≤ (e ⟨k, hk⟩ : ℕ) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.lt_of_succ_lt hk)
      have h2 : (e ⟨k, Nat.lt_of_succ_lt hk⟩ : ℕ) < (e ⟨k + 1, hk⟩ : ℕ) :=
        Fin.lt_def.mp (e.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self k)))
      omega
  exact haux (i : ℕ) i.isLt

private def strictSigmaCompatiblePref {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (i : Fin (m + 1)) : ℕ :=
  let _ := σ.instDecidablePredIsDescentAt
  (σ.descentSet.filter (· < i)).card

private lemma strictSigmaCompatiblePref_le_val {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (i : Fin (m + 1)) :
    strictSigmaCompatiblePref σ i ≤ (i : ℕ) := by
  let _ := σ.instDecidablePredIsDescentAt
  have hsub : (σ.descentSet.filter (· < i)).image Fin.val ⊆ Finset.range (i : ℕ) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨j, hj, rfl⟩
    exact Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hj).2)
  calc
    strictSigmaCompatiblePref σ i = ((σ.descentSet.filter (· < i)).image Fin.val).card :=
      (Finset.card_image_of_injective _ Fin.val_injective).symm
    _ ≤ (Finset.range (i : ℕ)).card := Finset.card_le_card hsub
    _ = (i : ℕ) := Finset.card_range _

private lemma strictSigmaCompatiblePref_le_descentCount {m : ℕ} (σ : Equiv.Perm (Fin (m + 1)))
    (i : Fin (m + 1)) :
    strictSigmaCompatiblePref σ i ≤ σ.descentCount := by
  rw [strictSigmaCompatiblePref, Equiv.Perm.descentCount_def]
  exact Finset.card_filter_le _ _

private lemma strictSigmaCompatiblePref_last {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) :
    strictSigmaCompatiblePref σ (Fin.last m) = σ.descentCount := by
  let _ := σ.instDecidablePredIsDescentAt
  rw [strictSigmaCompatiblePref, Equiv.Perm.descentCount_def]
  congr 1
  ext j
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro hj
  rcases (Equiv.Perm.isDescentAt_iff σ j).mp ((Equiv.Perm.mem_descentSet_iff σ j).mp hj) with
    ⟨h, _⟩
  exact Fin.lt_def.mpr (Nat.lt_of_succ_lt_succ h)

private lemma strictSigmaCompatiblePref_succ {m : ℕ} (σ : Equiv.Perm (Fin (m + 1))) (j : Fin m) :
    strictSigmaCompatiblePref σ j.succ =
      strictSigmaCompatiblePref σ j.castSucc + if σ j.succ < σ j.castSucc then 1 else 0 := by
  let _ := σ.instDecidablePredIsDescentAt
  have hlt : ∀ k : Fin (m + 1), k < j.succ ↔ k < j.castSucc ∨ k = j.castSucc := fun k ↦ by
    simp only [Fin.lt_def, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]; omega
  change (σ.descentSet.filter (· < j.succ)).card = _
  split_ifs with hdes
  · have hmem : j.castSucc ∈ σ.descentSet :=
      (Equiv.Perm.castSucc_mem_descentSet_iff σ j).mpr hdes
    have hset : σ.descentSet.filter (· < j.succ) =
        insert j.castSucc (σ.descentSet.filter (· < j.castSucc)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_insert, hlt]
      exact ⟨fun ⟨hk, hkj⟩ ↦ hkj.elim (fun h ↦ Or.inr ⟨hk, h⟩) Or.inl,
        fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ hmem, Or.inr heq⟩) fun ⟨hk, hkj⟩ ↦ ⟨hk, Or.inl hkj⟩⟩
    rw [hset, Finset.card_insert_of_notMem (by simp)]; rfl
  · have hnotmem : j.castSucc ∉ σ.descentSet :=
      mt (Equiv.Perm.castSucc_mem_descentSet_iff σ j).mp hdes
    have hset : σ.descentSet.filter (· < j.succ) = σ.descentSet.filter (· < j.castSucc) := by
      ext k; simp only [Finset.mem_filter, hlt]
      exact ⟨fun ⟨hk, hkj⟩ ↦ ⟨hk, hkj.resolve_right fun h ↦ hnotmem (h ▸ hk)⟩,
        fun ⟨hk, hkj⟩ ↦ ⟨hk, Or.inl hkj⟩⟩
    rw [hset, add_zero]; rfl

private def strictSigmaCompatibleSuccEquivOrderEmbedding {m s : ℕ}
    (σ : Equiv.Perm (Fin (m + 1))) :
    {h : Fin (m + 1) → Fin s // IsStrictSigmaCompatible σ h} ≃
      (Fin (m + 1) ↪o Fin (s + σ.descentCount)) where
  toFun h :=
    OrderEmbedding.ofStrictMono
      (fun i ↦ ⟨(h.1 i : ℕ) + strictSigmaCompatiblePref σ i,
        Nat.add_lt_add_of_lt_of_le (h.1 i).isLt (strictSigmaCompatiblePref_le_descentCount σ i)⟩)
      (Fin.strictMono_iff_lt_succ.mpr fun j ↦ by
        simp only [Fin.lt_def]
        rw [strictSigmaCompatiblePref_succ σ j]
        split_ifs with hdes
        · have hle : (h.1 j.castSucc : ℕ) ≤ (h.1 j.succ : ℕ) :=
            h.2.1 (Fin.castSucc_le_succ j)
          omega
        · have hasc : σ j.castSucc < σ j.succ :=
            lt_of_le_of_ne (not_lt.mp hdes) fun hEq ↦
              Fin.castSucc_lt_succ.ne (σ.injective hEq)
          have hlt : (h.1 j.castSucc : ℕ) < (h.1 j.succ : ℕ) :=
            h.2.2 j.castSucc (Nat.succ_lt_succ j.isLt) hasc
          omega)
  invFun e :=
    let hVal : Fin (m + 1) → ℕ := fun i ↦ (e i : ℕ) - strictSigmaCompatiblePref σ i
    have hadd : ∀ i, hVal i + strictSigmaCompatiblePref σ i = (e i : ℕ) := fun i ↦
      Nat.sub_add_cancel ((strictSigmaCompatiblePref_le_val σ i).trans (orderEmbedding_id_le e i))
    have hstep : ∀ j : Fin m,
        hVal j.castSucc + (if σ j.succ < σ j.castSucc then 0 else 1) ≤ hVal j.succ := fun j ↦ by
      have hlt : (e j.castSucc : ℕ) < (e j.succ : ℕ) :=
        Fin.lt_def.mp (e.strictMono Fin.castSucc_lt_succ)
      have h1 := hadd j.castSucc
      have h2 := hadd j.succ
      have h3 := strictSigmaCompatiblePref_succ σ j
      split_ifs at h3 ⊢ <;> omega
    have hmono : Monotone hVal :=
      Fin.monotone_iff_le_succ.mpr fun j ↦ (Nat.le_add_right _ _).trans (hstep j)
    have hlt_s : ∀ i, hVal i < s := fun i ↦ by
      have hle_last : hVal i ≤ hVal (Fin.last m) := hmono (Fin.le_last i)
      have hlast_add := hadd (Fin.last m)
      rw [strictSigmaCompatiblePref_last] at hlast_add
      have he_lt : (e (Fin.last m) : ℕ) < s + σ.descentCount := (e (Fin.last m)).isLt
      omega
    ⟨fun i ↦ ⟨hVal i, hlt_s i⟩,
      ⟨fun a b hab ↦ Fin.le_def.mpr (hmono hab),
      fun i hi hasc ↦ by
        let j : Fin m := ⟨(i : ℕ), Nat.lt_of_succ_lt_succ hi⟩
        have hasc' : σ j.castSucc < σ j.succ := hasc
        have hnotdes : ¬ (σ j.succ < σ j.castSucc) := not_lt_of_gt hasc'
        have hst := hstep j
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnotdes] at hst
        exact Fin.lt_def.mpr hst⟩⟩
  left_inv h := by ext i; simp
  right_inv e := by
    ext i
    simp only [OrderEmbedding.coe_ofStrictMono]
    exact Nat.sub_add_cancel
      ((strictSigmaCompatiblePref_le_val σ i).trans (orderEmbedding_id_le e i))

private lemma natCard_strictSigmaCompatible {n s : ℕ} (σ : Equiv.Perm (Fin n)) :
    Nat.card {h : Fin n → Fin s // IsStrictSigmaCompatible σ h} =
      (s + σ.descentCount).choose n := by
  rcases n with _ | m
  · have : Unique {h : Fin 0 → Fin s // IsStrictSigmaCompatible σ h} :=
      { default := ⟨Fin.elim0, Subsingleton.monotone _, fun i ↦ i.elim0⟩
        uniq := fun h ↦ by ext i; exact i.elim0 }
    rw [Nat.card_unique, Nat.choose_zero_right]
  · let embEquiv : (Fin (m + 1) ↪o Fin (s + σ.descentCount)) ≃
        {A : Finset (Fin (s + σ.descentCount)) //
          A ∈ (Finset.univ : Finset (Fin (s + σ.descentCount))).powersetCard (m + 1)} :=
      { toFun := fun e ↦
          ⟨Finset.univ.map e.toEmbedding,
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩⟩
        invFun := fun A ↦ A.1.orderEmbOfFin (Finset.mem_powersetCard.mp A.2).2
        left_inv := fun e ↦
          (Finset.orderEmbOfFin_unique' _ fun i ↦
            Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩).symm
        right_inv := fun A ↦ by ext x; simp [Finset.map_orderEmbOfFin_univ] }
    rw [Nat.card_congr ((strictSigmaCompatibleSuccEquivOrderEmbedding σ).trans embEquiv),
      Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]

/-- Strict Stanley $P$-partition decomposition for interior lattice points: for any poset $P$, any
natural labeling $\omega : P \simeq \mathrm{Fin}\, n$, and any integer dilation $t \ge 1$,
$|(t \mathcal{O}(P)^{\circ}) \cap \mathbb{Z}^P| =
\sum_{\sigma \in \mathcal{L}(P, \omega)} \binom{t - 1 + \mathrm{des}(\sigma)}{n}$. -/
theorem orderPolytopeInteriorLatticeCount_eq_sum_jordanHolderSet_choose {P : Type*}
    [PartialOrder P] {n : ℕ} {ω : P ≃ Fin n} (hω : IsNaturalLabeling ω) {t : ℕ}
    (ht : 1 ≤ t) :
    orderPolytopeInteriorLatticeCount P t =
      ∑ σ ∈ jordanHolderSet P ω, (t - 1 + σ.descentCount).choose n := by
  classical
  have : Finite P := Finite.of_equiv (Fin n) ω.symm
  rw [orderPolytopeInteriorLatticeCount_def, ← Nat.card_coe_set_eq,
    ← Nat.card_congr (strictPosetMapEquivInteriorLatticeSet ht),
    Nat.card_congr (strictPosetMapEquivStrictSigmaCompatible hω),
    Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.univ_eq_attach,
    ← Finset.sum_attach (jordanHolderSet P ω) (fun σ ↦ (t - 1 + σ.descentCount).choose n)]
  exact Finset.sum_congr rfl fun σ _ ↦ by
    rw [← Nat.card_eq_fintype_card, natCard_strictSigmaCompatible]

private lemma preHilbertPoly_eval_neg_of_pos (d j : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (Polynomial.preHilbertPoly ℝ d j).eval (-(t : ℝ)) =
      (-1 : ℝ) ^ d * ((t - 1 + j).choose d : ℝ) := by
  have hd_ne : (Nat.factorial d : ℝ) ≠ 0 := by positivity
  rw [Polynomial.preHilbertPoly, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_one]
  have harg : -(t : ℝ) - (j : ℝ) + 1 = -(((t - 1 + j : ℕ) : ℝ)) := by
    rw [Nat.cast_add, Nat.cast_sub ht, Nat.cast_one]; ring
  rw [harg, ascPochhammer_eval_neg_eq_descPochhammer,
    descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul]
  field_simp [hd_ne]

/-- Ehrhart–Macdonald reciprocity for order polytopes: for every finite poset $P$ and every
integer dilation $t \ge 1$,
$L_{\mathcal{O}(P)}(-t) = (-1)^{|P|} |(t \mathcal{O}(P)^{\circ}) \cap \mathbb{Z}^P|$. -/
theorem orderPolytope_ehrhartReciprocity (P : Type*) [PartialOrder P] [Fintype P] {t : ℕ}
    (ht : 1 ≤ t) :
    (orderPolytopeEhrhartPoly P).eval (-(t : ℝ)) =
      (-1 : ℝ) ^ Fintype.card P * (orderPolytopeInteriorLatticeCount P t : ℝ) := by
  have hω := isNaturalLabeling_naturalLabeling P
  rw [orderPolytopeEhrhartPoly_eq_sum_jordanHolderSet_preHilbertPoly hω,
    orderPolytopeInteriorLatticeCount_eq_sum_jordanHolderSet_choose hω ht,
    Polynomial.eval_finsetSum, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  exact preHilbertPoly_eval_neg_of_pos (Fintype.card P) σ.descentCount ht

/-- Order-dual invariance of `Order.orderPolytopeInteriorLatticeCount` at every positive integer
dilation $t \ge 1$. -/
theorem orderPolytopeInteriorLatticeCount_orderDual (P : Type*) [PartialOrder P] [Finite P]
    {t : ℕ} (ht : 1 ≤ t) :
    orderPolytopeInteriorLatticeCount Pᵒᵈ t = orderPolytopeInteriorLatticeCount P t := by
  let _ : Fintype P := Fintype.ofFinite P
  have hrec₁ := orderPolytope_ehrhartReciprocity Pᵒᵈ ht
  have hrec₂ := orderPolytope_ehrhartReciprocity P ht
  rw [orderPolytopeEhrhartPoly_orderDual, Fintype.card_orderDual] at hrec₁
  have hne : (-1 : ℝ) ^ Fintype.card P ≠ 0 := pow_ne_zero _ (by norm_num)
  exact Nat.cast_injective (R := ℝ) (mul_left_cancel₀ hne (hrec₁.symm.trans hrec₂))

/-- For $t \ge 1$, $-t$ is a root of `Order.orderPolytopeEhrhartPoly P` if and only if the $t$-th
dilation of $\mathcal{O}(P)^{\circ}$ contains no integer lattice points. -/
theorem eval_neg_nat_orderPolytopeEhrhartPoly_eq_zero_iff (P : Type*) [PartialOrder P] [Fintype P]
    {t : ℕ} (ht : 1 ≤ t) :
    (orderPolytopeEhrhartPoly P).eval (-(t : ℝ)) = 0 ↔
      orderPolytopeInteriorLatticeCount P t = 0 := by
  rw [orderPolytope_ehrhartReciprocity P ht, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)), Nat.cast_eq_zero]

/-- Gorenstein reflection principle for order polytopes: if $k \ge 1$ and the $t$-th lattice count
of $\mathcal{O}(P)$ agrees with the $(t + k)$-th interior lattice count of $\mathcal{O}(P)$ for
all $t \in \mathbb{N}$, then $L_{\mathcal{O}(P)}(-k - x) = (-1)^{|P|} L_{\mathcal{O}(P)}(x)$ for
all $x \in \mathbb{R}$. -/
theorem eval_neg_sub_orderPolytopeEhrhartPoly_of_interiorLatticeCount_eq {P : Type*}
    [PartialOrder P] [Fintype P] {k : ℕ} (hk : 1 ≤ k)
    (hgor : ∀ t : ℕ, orderPolytopeLatticeCount P t = orderPolytopeInteriorLatticeCount P (t + k))
    (x : ℝ) :
    (orderPolytopeEhrhartPoly P).eval (-(k : ℝ) - x) =
      (-1 : ℝ) ^ Fintype.card P * (orderPolytopeEhrhartPoly P).eval x := by
  let q : ℝ[X] :=
    (-1 : ℝ) ^ Fintype.card P •
      (orderPolytopeEhrhartPoly P).comp (-Polynomial.X - Polynomial.C (k : ℝ))
  have hq : q = orderPolytopeEhrhartPoly P := by
    refine eq_orderPolytopeEhrhartPoly_of_eval_nat fun t ↦ ?_
    have htk : 1 ≤ t + k := le_trans hk (Nat.le_add_left k t)
    simp only [q, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_comp, Polynomial.eval_sub,
      Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_C]
    rw [show -(t : ℝ) - (k : ℝ) = -(((t + k : ℕ) : ℝ)) by push_cast; ring,
      orderPolytope_ehrhartReciprocity P htk, ← hgor t, ← mul_assoc, ← pow_add, ← two_mul,
      even_two.mul_right (Fintype.card P) |>.neg_one_pow, one_mul]
  have hev := congrArg (Polynomial.eval x) hq
  simp only [q, Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_comp, Polynomial.eval_sub,
    Polynomial.eval_neg, Polynomial.eval_X, Polynomial.eval_C] at hev
  rw [show -(k : ℝ) - x = -x - (k : ℝ) by ring, ← hev, ← mul_assoc, ← pow_add, ← two_mul,
    even_two.mul_right (Fintype.card P) |>.neg_one_pow, one_mul]

end Reciprocity

end Order

namespace OrderIso

/-- Order-isomorphic finite posets have equal interior lattice-point counts in every positive
integer dilation $t \ge 1$. -/
theorem orderPolytopeInteriorLatticeCount_eq {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q] (e : P ≃o Q) {t : ℕ} (ht : 1 ≤ t) :
    Order.orderPolytopeInteriorLatticeCount P t =
      Order.orderPolytopeInteriorLatticeCount Q t := by
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype Q := Fintype.ofFinite Q
  have hrec₁ := Order.orderPolytope_ehrhartReciprocity P ht
  have hrec₂ := Order.orderPolytope_ehrhartReciprocity Q ht
  rw [e.orderPolytopeEhrhartPoly_eq, Fintype.card_congr e.toEquiv] at hrec₁
  have hne : (-1 : ℝ) ^ Fintype.card Q ≠ 0 := pow_ne_zero _ (by norm_num)
  exact Nat.cast_injective (R := ℝ) (mul_left_cancel₀ hne (hrec₁.symm.trans hrec₂))

end OrderIso

namespace Order

/-! ### Benchmark on the four-element diamond poset $\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2$ -/

section Benchmark

/-- At $x = -3$, the Ehrhart polynomial of the diamond poset
$\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2$ vanishes. -/
theorem eval_neg_three_orderPolytopeEhrhartPoly_fin_two_prod :
    (orderPolytopeEhrhartPoly (Fin 2 × Fin 2)).eval (-3 : ℝ) = 0 := by
  rw [orderPolytopeEhrhartPoly_fin_two_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  norm_num

/-- The third dilation of the open diamond order polytope
$\mathcal{O}(\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2)^{\circ}$ contains $0$ integer lattice
points (since maximal chains have $3$ elements and $\{1, 2\}$ has cardinality $2$). -/
theorem orderPolytopeInteriorLatticeCount_fin_two_prod_three :
    orderPolytopeInteriorLatticeCount (Fin 2 × Fin 2) 3 = 0 := by
  refine (eval_neg_nat_orderPolytopeEhrhartPoly_eq_zero_iff (Fin 2 × Fin 2)
    (by decide : 1 ≤ 3)).mp ?_
  simpa using eval_neg_three_orderPolytopeEhrhartPoly_fin_two_prod

/-- At $x = -4$, the Ehrhart polynomial of the diamond poset
$\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2$ evaluates to $1$. -/
theorem eval_neg_four_orderPolytopeEhrhartPoly_fin_two_prod :
    (orderPolytopeEhrhartPoly (Fin 2 × Fin 2)).eval (-4 : ℝ) = 1 := by
  rw [orderPolytopeEhrhartPoly_fin_two_prod]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  norm_num

/-- The fourth dilation of the open diamond order polytope
$\mathcal{O}(\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 2)^{\circ}$ contains a unique integer lattice
point. -/
theorem orderPolytopeInteriorLatticeCount_fin_two_prod_four :
    orderPolytopeInteriorLatticeCount (Fin 2 × Fin 2) 4 = 1 := by
  have hrec := orderPolytope_ehrhartReciprocity (Fin 2 × Fin 2) (by decide : 1 ≤ 4)
  have hcard : Fintype.card (Fin 2 × Fin 2) = 4 := by decide
  rw [show -(((4 : ℕ) : ℝ)) = (-4 : ℝ) by norm_num,
    eval_neg_four_orderPolytopeEhrhartPoly_fin_two_prod, hcard] at hrec
  norm_num at hrec
  exact Nat.cast_injective (R := ℝ) (by simpa using hrec.symm)

end Benchmark

end Order
