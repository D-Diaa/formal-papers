/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.DoubleSchubert.FinitaryPerm

/-!
# Nil-Coxeter Algebra on the Finitary Symmetric Group

Constructs the universe-polymorphic nil-Coxeter algebra `NilCoxeter R` over a semiring (or ring)
`R` on the finitary symmetric group `SymmInf`, with standard basis `{T_w : w ∈ S_∞}` and
length-additive multiplication $T_u T_v = T_{u v}$ if $\ell(u v) = \ell(u) + \ell(v)$ and $0$
otherwise. All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Combinatorics.DoubleSchubert.NilCoxeter`: carrier type wrapping `SymmInf →₀ R`,
  equipped with `Semiring`, `Ring`, and `Algebra R` instances.
* `PaperLib.Combinatorics.DoubleSchubert.NilCoxeter.coeff`: basis-coefficient extraction `[T_w] x`.
* `PaperLib.Combinatorics.DoubleSchubert.NilCoxeter.basis`: standard basis element `T_w`.
* `PaperLib.Combinatorics.DoubleSchubert.NilCoxeter.gen`: simple-reflection generator
  `u_i = T_{s_i}`.
* `PaperLib.Combinatorics.DoubleSchubert.NilCoxeter.mapRingHom`: functorial base-change ring
  homomorphism `NilCoxeter R →+* NilCoxeter S` induced by `φ : R →+* S`.

## Main results

* `PaperLib.Combinatorics.DoubleSchubert.NilCoxeter.eq_sum_smul_basis`: finite expansion of every
  element in the standard basis `{T_w}`.
* `PaperLib.Combinatorics.DoubleSchubert.NilCoxeter.coeff_mul`,
  `PaperLib.Combinatorics.DoubleSchubert.NilCoxeter.basis_mul_basis`,
  `PaperLib.Combinatorics.DoubleSchubert.NilCoxeter.coeff_mul_basis`,
  `PaperLib.Combinatorics.DoubleSchubert.NilCoxeter.coeff_mul_gen`: length-filtered multiplication
  formulas and right-descent action by `gen i`.
* `PaperLib.Combinatorics.DoubleSchubert.NilCoxeter.gen_mul_self`,
  `PaperLib.Combinatorics.DoubleSchubert.NilCoxeter.gen_mul_comm`,
  `PaperLib.Combinatorics.DoubleSchubert.NilCoxeter.gen_braid`: defining nilpotency, far
  commutation, and braid relations.
* `PaperLib.Combinatorics.DoubleSchubert.NilCoxeter.prod_map_gen_eq_ite`,
  `PaperLib.Combinatorics.DoubleSchubert.NilCoxeter.prod_map_gen_of_reduced`,
  `PaperLib.Combinatorics.DoubleSchubert.NilCoxeter.prod_map_gen_of_not_reduced`: reduced-word
  product characterization.
* `PaperLib.Combinatorics.DoubleSchubert.NilCoxeter.basis_ne_zero`,
  `PaperLib.Combinatorics.DoubleSchubert.NilCoxeter.gen_ne_zero`,
  `PaperLib.Combinatorics.DoubleSchubert.NilCoxeter.gen_zero_mul_gen_one_ne_comm`,
  `PaperLib.Combinatorics.DoubleSchubert.NilCoxeter.gen_zero_mul_one_mul_zero_eq_basis`,
  `PaperLib.Combinatorics.DoubleSchubert.NilCoxeter.add_gen_sq`: non-degeneracy and concrete
  witnesses in `NilCoxeter R` and `NilCoxeter ℤ`.

## References

* S. Fomin and R. P. Stanley, *Schubert polynomials and the nilCoxeter algebra*, Adv. Math. 103
  (1994), no. 2, 196–207.
* [A. Björner and F. Brenti, *Combinatorics of Coxeter groups*][bjorner2005] (2005), Graduate Texts
  in Mathematics, vol. 231, Springer, New York, Chapters 1–2, ISBN 3-540-44238-3, MR2133266.

## Tags

nil-Coxeter algebra, finitary symmetric group, Coxeter length, reduced word, braid relation
-/

public section

open _root_.Combinatorics.DoubleSchubert (SymmInf coe_simpleReflection coe_swapPerm coxeterLength
  coxeterLength_mul_le coxeterLength_mul_simpleReflection_add_one_of_gt
  coxeterLength_mul_simpleReflection_lt_iff coxeterLength_mul_simpleReflection_of_lt
  coxeterLength_one coxeterLength_simpleReflection coxeterLength_wordProd_le simpleReflection
  simpleReflection_braid simpleReflection_comm simpleReflection_inv simpleReflection_mul_self
  swapPerm wordProd wordProd_cons wordProd_nil wordProd_singleton)

namespace PaperLib.Combinatorics.DoubleSchubert

/-- The nil-Coxeter algebra $\mathrm{NC}(R)$ over a semiring (or ring) $R$ on the finitary
symmetric group $S_\infty$, with basis $\{T_w : w \in S_\infty\}$ and length-additive
multiplication $T_u T_v = T_{u v}$ if $\ell(u v) = \ell(u) + \ell(v)$ and $0$ otherwise. -/
structure NilCoxeter (R : Type*) [Zero R] where
  /-- The underlying finitely supported coefficient map `SymmInf →₀ R`. -/
  toFinsupp : SymmInf →₀ R

namespace NilCoxeter

section Basic

variable {R : Type*}

/-- The coefficient of $T_w$ in an element of `NilCoxeter R`. -/
def coeff [Zero R] (x : NilCoxeter R) (w : SymmInf) : R :=
  x.toFinsupp w

/-- Definitional unfolding of `NilCoxeter.coeff`. -/
theorem coeff_def [Zero R] (x : NilCoxeter R) (w : SymmInf) :
    x.coeff w = x.toFinsupp w := by
  rfl

/-- Extensionality for `NilCoxeter R` in terms of basis coefficients `coeff`. -/
@[ext] theorem ext [Zero R] {x y : NilCoxeter R} (h : ∀ w : SymmInf, x.coeff w = y.coeff w) :
    x = y := by
  cases x; cases y; congr 1; exact Finsupp.ext h

/-- Injectivity of `NilCoxeter.toFinsupp`. -/
theorem toFinsupp_injective [Zero R] :
    Function.Injective (toFinsupp : NilCoxeter R → SymmInf →₀ R) :=
  fun x y h ↦ by cases x; cases y; congr 1

noncomputable instance instZero [Zero R] : Zero (NilCoxeter R) := ⟨⟨0⟩⟩

noncomputable instance instAdd [AddCommMonoid R] : Add (NilCoxeter R) :=
  ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩

noncomputable instance instNeg [AddCommGroup R] : Neg (NilCoxeter R) :=
  ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩

noncomputable instance instSub [AddCommGroup R] : Sub (NilCoxeter R) :=
  ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩

noncomputable instance instSMulNat [AddCommMonoid R] : SMul ℕ (NilCoxeter R) :=
  ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩

noncomputable instance instSMulInt [AddCommGroup R] : SMul ℤ (NilCoxeter R) :=
  ⟨fun n x ↦ ⟨n • x.toFinsupp⟩⟩

noncomputable instance instSMul [Semiring R] : SMul R (NilCoxeter R) :=
  ⟨fun r x ↦ ⟨x.toFinsupp.mapRange (r * ·) (mul_zero r)⟩⟩

noncomputable instance instAddCommMonoid [AddCommMonoid R] : AddCommMonoid (NilCoxeter R) :=
  toFinsupp_injective.addCommMonoid toFinsupp (by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

noncomputable instance instAddCommGroup [AddCommGroup R] : AddCommGroup (NilCoxeter R) :=
  toFinsupp_injective.addCommGroup toFinsupp (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

/-- Every basis coefficient of `0 : NilCoxeter R` is `0`. -/
@[simp, grind =] theorem coeff_zero [Zero R] (w : SymmInf) :
    (0 : NilCoxeter R).coeff w = 0 := by
  rfl

/-- Addition in `NilCoxeter R` acts coefficientwise. -/
@[simp, grind =] theorem coeff_add [AddCommMonoid R] (x y : NilCoxeter R) (w : SymmInf) :
    (x + y).coeff w = x.coeff w + y.coeff w := by
  rfl

/-- Negation in `NilCoxeter R` acts coefficientwise. -/
@[simp, grind =] theorem coeff_neg [AddCommGroup R] (x : NilCoxeter R) (w : SymmInf) :
    (-x).coeff w = -x.coeff w := by
  rfl

/-- Subtraction in `NilCoxeter R` acts coefficientwise. -/
@[simp, grind =] theorem coeff_sub [AddCommGroup R] (x y : NilCoxeter R) (w : SymmInf) :
    (x - y).coeff w = x.coeff w - y.coeff w := by
  rfl

/-- Scalar multiplication in `NilCoxeter R` acts coefficientwise. -/
@[simp, grind =] theorem coeff_smul [Semiring R] (r : R) (x : NilCoxeter R) (w : SymmInf) :
    (r • x).coeff w = r * x.coeff w := by
  change (x.toFinsupp.mapRange (r * ·) (mul_zero r)) w = r * x.toFinsupp w
  simp

noncomputable instance instModule [Semiring R] : Module R (NilCoxeter R) where
  smul := instSMul.smul
  one_smul x := by ext w; simp
  mul_smul r s x := by ext w; simp [mul_assoc]
  smul_zero r := by ext w; simp
  smul_add r x y := by ext w; simp [mul_add]
  add_smul r s x := by ext w; simp [add_mul]
  zero_smul x := by ext w; simp

private lemma coeff_finset_sum [AddCommMonoid R] {ι : Type*} (s : Finset ι)
    (f : ι → NilCoxeter R) (u : SymmInf) :
    (∑ i ∈ s, f i).coeff u = ∑ i ∈ s, (f i).coeff u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The standard basis element $T_w \in \mathrm{NilCoxeter}(R)$ for $w \in S_\infty$. -/
noncomputable def basis [Zero R] [One R] (w : SymmInf) : NilCoxeter R :=
  ⟨Finsupp.single w 1⟩

/-- Definitional unfolding of `NilCoxeter.basis`. -/
theorem basis_def [Zero R] [One R] (w : SymmInf) :
    (basis w : NilCoxeter R) = ⟨Finsupp.single w 1⟩ := by
  rfl

/-- Diagonal coefficient of a standard basis element `basis w`. -/
@[simp] theorem coeff_basis_self [Zero R] [One R] (w : SymmInf) :
    (basis w : NilCoxeter R).coeff w = 1 := by
  simp [basis_def, coeff_def]

/-- Off-diagonal coefficient of a standard basis element `basis w`. -/
theorem coeff_basis_of_ne [Zero R] [One R] {w u : SymmInf} (h : u ≠ w) :
    (basis w : NilCoxeter R).coeff u = 0 := by
  simp [basis_def, coeff_def, Finsupp.single_eq_of_ne h]

/-- Coefficient of `basis w` at an arbitrary element `u`. -/
theorem coeff_basis [Zero R] [One R] (w u : SymmInf) [Decidable (u = w)] :
    (basis w : NilCoxeter R).coeff u = if u = w then 1 else 0 := by
  split_ifs with h
  · subst h; exact coeff_basis_self u
  · exact coeff_basis_of_ne h

/-- The simple-reflection generator $u_i := T_{s_i} \in \mathrm{NilCoxeter}(R)$. -/
noncomputable def gen [Zero R] [One R] (i : ℕ) : NilCoxeter R :=
  basis (simpleReflection i)

/-- Definitional unfolding of `NilCoxeter.gen`. -/
theorem gen_def [Zero R] [One R] (i : ℕ) :
    (gen i : NilCoxeter R) = basis (simpleReflection i) := by
  rfl

/-- Every element of `NilCoxeter R` is a finite $R$-linear combination of `basis w`. -/
theorem eq_sum_smul_basis [Semiring R] (x : NilCoxeter R) :
    x = ∑ w ∈ x.toFinsupp.support, x.coeff w • basis w := by
  classical
  ext u
  rw [coeff_finset_sum]
  simp only [coeff_smul]
  by_cases hu : u ∈ x.toFinsupp.support
  · rw [Finset.sum_eq_single u (fun w _ hwu ↦ by simp [coeff_basis_of_ne (Ne.symm hwu)])
      (fun h ↦ absurd hu h), coeff_basis_self, mul_one]
  · rw [coeff_def, Finsupp.notMem_support_iff.mp hu, Finset.sum_eq_zero]
    intro w hw
    have hwu : u ≠ w := fun h ↦ hu (h ▸ hw)
    simp [coeff_basis_of_ne hwu]

noncomputable instance instOne [Zero R] [One R] : One (NilCoxeter R) := ⟨basis 1⟩

noncomputable instance instMul [Semiring R] : Mul (NilCoxeter R) :=
  ⟨fun x y ↦ ⟨x.toFinsupp.sum fun u a ↦ y.toFinsupp.sum fun v b ↦
    if coxeterLength (u * v) = coxeterLength u + coxeterLength v then
      Finsupp.single (u * v) (a * b)
    else 0⟩⟩

private lemma finsupp_sum_length_ite_single_apply [Semiring R]
    (f : SymmInf →₀ R) (g gInv : SymmInf → SymmInf)
    (hlg : ∀ z, gInv (g z) = z) (hrg : ∀ w, g (gInv w) = w)
    (lhs : SymmInf → ℕ) (c : R → R) (hc0 : c 0 = 0) (w : SymmInf) :
    (∑ z ∈ f.support,
        if coxeterLength (g z) = lhs z then Finsupp.single (g z) (c (f z)) else 0) w =
      if coxeterLength w = lhs (gInv w) then c (f (gInv w)) else 0 := by
  classical
  rw [Finset.sum_apply']
  by_cases hw : gInv w ∈ f.support
  · rw [Finset.sum_eq_single (gInv w) ?_ (fun h ↦ absurd hw h), hrg w]
    · split_ifs <;> simp
    · intro z _ hne
      have hne' : g z ≠ w := fun h ↦ hne (by rw [← h, hlg z])
      split_ifs <;> simp [Finsupp.single_eq_of_ne hne'.symm]
  · rw [Finsupp.notMem_support_iff.mp hw, hc0, ite_self]
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hne' : g z ≠ w := fun h ↦ hw (by rw [← h, hlg z]; exact hz)
    split_ifs <;> simp [Finsupp.single_eq_of_ne hne'.symm]

/-- Left-indexed coefficient formula for multiplication in `NilCoxeter R`. -/
theorem coeff_mul [Semiring R] (x y : NilCoxeter R) (w : SymmInf) :
    (x * y).coeff w =
      x.toFinsupp.sum fun u a ↦
        if coxeterLength w = coxeterLength u + coxeterLength (u⁻¹ * w) then
          a * y.coeff (u⁻¹ * w)
        else 0 := by
  classical
  rw [coeff_def]
  change (x.toFinsupp.sum fun u a ↦ y.toFinsupp.sum fun v b ↦
    if coxeterLength (u * v) = coxeterLength u + coxeterLength v then
      Finsupp.single (u * v) (a * b)
    else 0) w = _
  rw [Finsupp.sum_apply, Finsupp.sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simpa only [Finsupp.sum, coeff_def] using
    finsupp_sum_length_ite_single_apply y.toFinsupp (u * ·) (u⁻¹ * ·)
      (inv_mul_cancel_left u) (mul_inv_cancel_left u)
      (fun v ↦ coxeterLength u + coxeterLength v) (fun b ↦ x.toFinsupp u * b)
      (mul_zero (x.toFinsupp u)) w

private lemma coeff_mul_right [Semiring R] (x y : NilCoxeter R) (w : SymmInf) :
    (x * y).coeff w =
      y.toFinsupp.sum fun v b ↦
        if coxeterLength w = coxeterLength (w * v⁻¹) + coxeterLength v then
          x.coeff (w * v⁻¹) * b
        else 0 := by
  classical
  rw [coeff_def]
  change (x.toFinsupp.sum fun u a ↦ y.toFinsupp.sum fun v b ↦
    if coxeterLength (u * v) = coxeterLength u + coxeterLength v then
      Finsupp.single (u * v) (a * b)
    else 0) w = _
  rw [Finsupp.sum_apply, Finsupp.sum]
  simp_rw [Finsupp.sum_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_apply']
  simpa only [coeff_def] using
    finsupp_sum_length_ite_single_apply x.toFinsupp (· * v) (· * v⁻¹)
      (fun u ↦ mul_inv_cancel_right u v) (fun w' ↦ inv_mul_cancel_right w' v)
      (fun u ↦ coxeterLength u + coxeterLength v) (fun a ↦ a * y.toFinsupp v)
      (zero_mul (y.toFinsupp v)) w

private lemma mul_zero_raw [Semiring R] (x : NilCoxeter R) : x * 0 = 0 := by
  ext w; simp [coeff_mul]

private lemma zero_mul_raw [Semiring R] (x : NilCoxeter R) : 0 * x = 0 := by
  ext w
  rw [coeff_mul, show (0 : NilCoxeter R).toFinsupp = 0 from rfl, Finsupp.sum_zero_index,
    coeff_zero]

private lemma add_mul_raw [Semiring R] (x y z : NilCoxeter R) :
    (x + y) * z = x * z + y * z := by
  ext w
  simp only [coeff_add, coeff_mul]
  change (x.toFinsupp + y.toFinsupp).sum _ = _
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> simp [add_mul])]

private lemma mul_add_raw [Semiring R] (x y z : NilCoxeter R) :
    x * (y + z) = x * y + x * z := by
  ext w
  simp only [coeff_add, coeff_mul_right]
  change (y.toFinsupp + z.toFinsupp).sum _ = _
  rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by split_ifs <;> simp [mul_add])]

private lemma sum_mul_raw [Semiring R] (a : NilCoxeter R) (s : Finset SymmInf)
    (f : SymmInf → NilCoxeter R) :
    (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, zero_mul_raw]
  | @insert i s hi ih => rw [Finset.sum_insert hi, add_mul_raw, ih, Finset.sum_insert hi]

private lemma mul_sum_raw [Semiring R] (a : NilCoxeter R) (s : Finset SymmInf)
    (f : SymmInf → NilCoxeter R) :
    a * (∑ i ∈ s, f i) = ∑ i ∈ s, a * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, mul_zero_raw]
  | @insert i s hi ih => rw [Finset.sum_insert hi, mul_add_raw, ih, Finset.sum_insert hi]

private lemma sum_mul_sum_raw [Semiring R] (s₁ s₂ : Finset SymmInf)
    (f₁ f₂ : SymmInf → NilCoxeter R) :
    (∑ i ∈ s₁, f₁ i) * (∑ j ∈ s₂, f₂ j) = ∑ i ∈ s₁, ∑ j ∈ s₂, f₁ i * f₂ j := by
  rw [sum_mul_raw]
  exact Finset.sum_congr rfl fun i _ ↦ mul_sum_raw _ _ _

private lemma smul_basis_toFinsupp [Semiring R] (a : R) (u : SymmInf) :
    (a • basis u : NilCoxeter R).toFinsupp = Finsupp.single u a := by
  classical
  ext v
  rw [← coeff_def, coeff_smul]
  by_cases hv : v = u
  · subst hv; simp
  · simp [coeff_basis_of_ne hv, Finsupp.single_eq_of_ne hv]

private lemma smul_basis_mul_smul_basis [Semiring R] (a b : R) (u v : SymmInf) :
    (a • basis u : NilCoxeter R) * (b • basis v) =
      if coxeterLength (u * v) = coxeterLength u + coxeterLength v then
        (a * b) • basis (u * v)
      else 0 := by
  ext w
  rw [coeff_mul, smul_basis_toFinsupp, Finsupp.sum_single_index (by simp)]
  by_cases hw : w = u * v
  · subst hw
    simp only [inv_mul_cancel_left, coeff_smul, coeff_basis_self, mul_one]
    split_ifs <;> simp [coeff_smul, coeff_basis_self]
  · have hne : u⁻¹ * w ≠ v := fun h ↦ hw (by rw [← h, mul_inv_cancel_left])
    rw [coeff_smul, coeff_basis_of_ne hne, mul_zero, mul_zero, ite_self]
    split_ifs <;> simp [coeff_smul, coeff_basis_of_ne hw]

private lemma mul_assoc_raw [Semiring R] (x y z : NilCoxeter R) :
    (x * y) * z = x * (y * z) := by
  classical
  -- Step 1: Expand all three factors in the standard basis and distribute sums in `(u, v, t)`.
  have hx : x = ∑ u ∈ x.toFinsupp.support, x.coeff u • basis u := eq_sum_smul_basis x
  have hy : y = ∑ v ∈ y.toFinsupp.support, y.coeff v • basis v := eq_sum_smul_basis y
  have hz : z = ∑ t ∈ z.toFinsupp.support, z.coeff t • basis t := eq_sum_smul_basis z
  rw [hx, hy, hz]
  conv_lhs =>
    rw [sum_mul_sum_raw, sum_mul_raw]
    arg 2; ext u
    rw [sum_mul_raw]
    arg 2; ext v
    rw [mul_sum_raw]
  conv_rhs =>
    arg 2
    rw [sum_mul_sum_raw]
  conv_rhs =>
    rw [sum_mul_sum_raw]
    arg 2; ext u
    arg 2; ext v
    rw [mul_sum_raw]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦
    Finset.sum_congr rfl fun t _ ↦ ?_
  -- Step 2: Match triple length-additivity on basis triples `(u, v, t)` via subadditivity.
  rw [smul_basis_mul_smul_basis, smul_basis_mul_smul_basis]
  have huv := coxeterLength_mul_le u v
  have hvt := coxeterLength_mul_le v t
  have huvt₁ := coxeterLength_mul_le (u * v) t
  have huvt₂ := coxeterLength_mul_le u (v * t)
  rw [mul_assoc] at huvt₁
  by_cases h : coxeterLength (u * (v * t)) = coxeterLength u + coxeterLength v + coxeterLength t
  · have h1 : coxeterLength (u * v) = coxeterLength u + coxeterLength v := by omega
    have h2 : coxeterLength (v * t) = coxeterLength v + coxeterLength t := by omega
    have h3 : coxeterLength ((u * v) * t) = coxeterLength (u * v) + coxeterLength t := by
      rw [mul_assoc]; omega
    have h4 : coxeterLength (u * (v * t)) = coxeterLength u + coxeterLength (v * t) := by omega
    rw [ite_eq_left h1, ite_eq_left h2, smul_basis_mul_smul_basis,
      smul_basis_mul_smul_basis, ite_eq_left h3, ite_eq_left h4, mul_assoc, mul_assoc]
  · split_ifs with h1 h2
    · have ha : coxeterLength ((u * v) * t) ≠ coxeterLength (u * v) + coxeterLength t := by
        rw [mul_assoc]; omega
      have hb : coxeterLength (u * (v * t)) ≠ coxeterLength u + coxeterLength (v * t) := by omega
      rw [smul_basis_mul_smul_basis, ite_eq_right ha, smul_basis_mul_smul_basis,
        ite_eq_right hb]
    · have ha : coxeterLength ((u * v) * t) ≠ coxeterLength (u * v) + coxeterLength t := by
        rw [mul_assoc]; omega
      rw [smul_basis_mul_smul_basis, ite_eq_right ha, mul_zero_raw]
    · have hb : coxeterLength (u * (v * t)) ≠ coxeterLength u + coxeterLength (v * t) := by omega
      rw [zero_mul_raw, smul_basis_mul_smul_basis, ite_eq_right hb]
    · rw [zero_mul_raw, mul_zero_raw]

private lemma one_mul_raw [Semiring R] (x : NilCoxeter R) : basis 1 * x = x := by
  ext w
  rw [coeff_mul]
  change (Finsupp.single (1 : SymmInf) (1 : R)).sum _ = _
  simp [Finsupp.sum_single_index]

private lemma mul_one_raw [Semiring R] (x : NilCoxeter R) : x * basis 1 = x := by
  ext w
  rw [coeff_mul_right]
  change (Finsupp.single (1 : SymmInf) (1 : R)).sum _ = _
  simp [Finsupp.sum_single_index]

noncomputable instance instSemiring [Semiring R] : Semiring (NilCoxeter R) where
  toAddCommMonoid := instAddCommMonoid
  one := instOne.one
  mul := instMul.mul
  npow := @npowRec _ instOne instMul
  npow_zero _ := by rfl
  npow_succ _ _ := by rfl
  mul_assoc x y z := by exact mul_assoc_raw x y z
  one_mul x := by exact one_mul_raw x
  mul_one x := by exact mul_one_raw x
  zero_mul x := by exact zero_mul_raw x
  mul_zero x := by exact mul_zero_raw x
  left_distrib x y z := by exact mul_add_raw x y z
  right_distrib x y z := by exact add_mul_raw x y z
  natCast := @Nat.unaryCast _ instOne instZero instAdd
  natCast_zero := by simp [Nat.unaryCast]
  natCast_succ _ := by simp [Nat.unaryCast]

noncomputable instance instRing [Ring R] : Ring (NilCoxeter R) where
  toSemiring := instSemiring
  neg := instAddCommGroup.neg
  sub := instAddCommGroup.sub
  zsmul := instAddCommGroup.zsmul
  sub_eq_add_neg := instAddCommGroup.sub_eq_add_neg
  zsmul_zero' := instAddCommGroup.zsmul_zero'
  zsmul_succ' := instAddCommGroup.zsmul_succ'
  zsmul_neg' := instAddCommGroup.zsmul_neg'
  neg_add_cancel := instAddCommGroup.neg_add_cancel
  intCast := @Int.castDef _ ⟨instSemiring.natCast⟩ instNeg
  intCast_ofNat _ := by simp [Int.castDef]
  intCast_negSucc _ := by simp [Int.castDef]

noncomputable instance instAlgebra [CommSemiring R] : Algebra R (NilCoxeter R) :=
  Algebra.ofModule'
    (fun r x ↦ by
      ext w
      rw [coeff_mul, coeff_smul, show r • (1 : NilCoxeter R) = r • basis 1 from rfl,
        smul_basis_toFinsupp, Finsupp.sum_single_index (by simp)]
      simp [coxeterLength_one])
    (fun r x ↦ by
      ext w
      rw [coeff_mul_right, coeff_smul, show r • (1 : NilCoxeter R) = r • basis 1 from rfl,
        smul_basis_toFinsupp, Finsupp.sum_single_index (by simp)]
      simp [coxeterLength_one, mul_comm])

/-- Scalar multiplication characterization of `algebraMap R (NilCoxeter R)`. -/
theorem algebraMap_apply [CommSemiring R] (r : R) :
    algebraMap R (NilCoxeter R) r = r • (1 : NilCoxeter R) :=
  Algebra.algebraMap_eq_smul_one r

/-- Basis identity $T_1 = 1$. -/
@[simp] theorem basis_one [Zero R] [One R] : (basis (1 : SymmInf) : NilCoxeter R) = 1 := by
  rfl

/-- Simple-reflection identification $T_{s_i} = u_i$. -/
theorem basis_simpleReflection [Zero R] [One R] (i : ℕ) :
    (basis (simpleReflection i) : NilCoxeter R) = gen i :=
  (gen_def i).symm

/-- Identity coefficient of `1 : NilCoxeter R` at `1`. -/
@[simp] theorem coeff_one_one [Zero R] [One R] : (1 : NilCoxeter R).coeff 1 = 1 := by
  rw [← basis_one]; exact coeff_basis_self 1

/-- Off-diagonal coefficient of `1 : NilCoxeter R`. -/
theorem coeff_one_of_ne [Zero R] [One R] {w : SymmInf} (hw : w ≠ 1) :
    (1 : NilCoxeter R).coeff w = 0 := by
  rw [← basis_one]; exact coeff_basis_of_ne hw

/-- Coefficient of `1 : NilCoxeter R` at an arbitrary element `w`. -/
theorem coeff_one [Zero R] [One R] (w : SymmInf) [Decidable (w = 1)] :
    (1 : NilCoxeter R).coeff w = if w = 1 then 1 else 0 := by
  rw [← basis_one]; exact coeff_basis 1 w

/-- Coefficient of a simple-reflection generator `gen i` at `w`. -/
theorem coeff_gen [Zero R] [One R] (i : ℕ) (w : SymmInf) [Decidable (w = simpleReflection i)] :
    (gen i : NilCoxeter R).coeff w = if w = simpleReflection i then 1 else 0 :=
  coeff_basis (simpleReflection i) w

/-- Multiplication law for basis elements: $T_u T_v = T_{u v}$ when length adds, else $0$. -/
theorem basis_mul_basis [Semiring R] (u v : SymmInf) :
    (basis u : NilCoxeter R) * basis v =
      if coxeterLength (u * v) = coxeterLength u + coxeterLength v then basis (u * v) else 0 := by
  have h := smul_basis_mul_smul_basis (1 : R) 1 u v
  simpa only [one_smul, mul_one] using h

/-- Right-multiplication coefficient formula for `x * basis v`. -/
theorem coeff_mul_basis [Semiring R] (x : NilCoxeter R) (v w : SymmInf) :
    (x * basis v).coeff w =
      if coxeterLength w = coxeterLength (w * v⁻¹) + coxeterLength v then
        x.coeff (w * v⁻¹)
      else 0 := by
  rw [coeff_mul_right]
  change (Finsupp.single v (1 : R)).sum _ = _
  rw [Finsupp.sum_single_index (by simp)]
  simp

/-- Right-multiplication by a simple generator $u_i$ picks up right descents:
$(x u_i)_w = x_{w s_i}$ if $\ell(w s_i) < \ell(w)$ and $0$ otherwise. -/
theorem coeff_mul_gen [Semiring R] (x : NilCoxeter R) (i : ℕ) (w : SymmInf) :
    (x * gen i).coeff w =
      if coxeterLength (w * simpleReflection i) < coxeterLength w then
        x.coeff (w * simpleReflection i)
      else 0 := by
  rw [gen_def, coeff_mul_basis, simpleReflection_inv, coxeterLength_simpleReflection]
  by_cases h : coxeterLength (w * simpleReflection i) < coxeterLength w
  · have hlen := coxeterLength_mul_simpleReflection_add_one_of_gt
      (coxeterLength_mul_simpleReflection_lt_iff.mp h)
    rw [ite_eq_left hlen.symm, ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h]

private lemma coxeterLength_simpleReflection_mul_of_ne {i j : ℕ} (hij : i ≠ j) :
    coxeterLength (simpleReflection i * simpleReflection j) = 2 := by
  rw [coxeterLength_mul_simpleReflection_of_lt]
  · rw [coxeterLength_simpleReflection]
  · simp only [coe_simpleReflection, Equiv.swap_apply_def]; split_ifs <;> omega

private lemma coxeterLength_simpleReflection_braid (i : ℕ) :
    coxeterLength (simpleReflection i * simpleReflection (i + 1) * simpleReflection i) = 3 := by
  rw [coxeterLength_mul_simpleReflection_of_lt]
  · rw [coxeterLength_simpleReflection_mul_of_ne (by omega)]
  · simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
      coe_simpleReflection, Equiv.swap_apply_def]; split_ifs <;> omega

/-- Nilpotency relation $u_i^2 = 0$ in `NilCoxeter R`. -/
@[simp] theorem gen_mul_self [Semiring R] (i : ℕ) : (gen i : NilCoxeter R) * gen i = 0 := by
  rw [gen_def, basis_mul_basis, simpleReflection_mul_self, coxeterLength_one,
    coxeterLength_simpleReflection]
  simp

/-- Far commutation relation $u_i u_j = u_j u_i$ for $|i - j| \ge 2$. -/
theorem gen_mul_comm [Semiring R] {i j : ℕ} (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    (gen i : NilCoxeter R) * gen j = gen j * gen i := by
  have hij : coxeterLength (simpleReflection i * simpleReflection j) = 2 :=
    coxeterLength_simpleReflection_mul_of_ne (by omega)
  have hji : coxeterLength (simpleReflection j * simpleReflection i) = 2 := by
    rw [← simpleReflection_comm h]; exact hij
  rw [gen_def, gen_def, basis_mul_basis, basis_mul_basis,
    coxeterLength_simpleReflection, coxeterLength_simpleReflection, hij, hji,
    ite_eq_left rfl, ite_eq_left rfl, simpleReflection_comm h]

/-- Braid relation $u_i u_{i+1} u_i = u_{i+1} u_i u_{i+1}$ in `NilCoxeter R`. -/
theorem gen_braid [Semiring R] (i : ℕ) :
    (gen i : NilCoxeter R) * gen (i + 1) * gen i = gen (i + 1) * gen i * gen (i + 1) := by
  have h12 := coxeterLength_simpleReflection_mul_of_ne (i := i) (j := i + 1) (by omega)
  have h21 := coxeterLength_simpleReflection_mul_of_ne (i := i + 1) (j := i) (by omega)
  have h121 := coxeterLength_simpleReflection_braid i
  have h212 :
      coxeterLength (simpleReflection (i + 1) * simpleReflection i * simpleReflection (i + 1)) =
        3 := by
    rw [← simpleReflection_braid i]; exact h121
  rw [gen_def, gen_def, basis_mul_basis, coxeterLength_simpleReflection,
    coxeterLength_simpleReflection, h12, ite_eq_left rfl, basis_mul_basis, h121, h12,
    coxeterLength_simpleReflection, ite_eq_left rfl]
  symm
  rw [basis_mul_basis, coxeterLength_simpleReflection, coxeterLength_simpleReflection, h21,
    ite_eq_left rfl, basis_mul_basis, h212, h21, coxeterLength_simpleReflection, ite_eq_left rfl,
    simpleReflection_braid i]

/-- Product of `gen` over a word `L`: equals `basis (wordProd L)` if `L` is reduced and `0`
otherwise. -/
theorem prod_map_gen_eq_ite [Semiring R] (L : List ℕ) :
    (L.map (gen : ℕ → NilCoxeter R)).prod =
      if L.length = coxeterLength (wordProd L) then basis (wordProd L) else 0 := by
  induction L with
  | nil => simp [coxeterLength_one]
  | cons i M ih =>
    rw [List.map_cons, List.prod_cons, ih, List.length_cons, wordProd_cons]
    by_cases hM : M.length = coxeterLength (wordProd M)
    · rw [ite_eq_left hM, gen_def, basis_mul_basis, coxeterLength_simpleReflection, ← hM,
        add_comm 1 M.length]
      simp only [eq_comm (a := M.length + 1)]
    · have hlt : coxeterLength (wordProd M) < M.length :=
        lt_of_le_of_ne (coxeterLength_wordProd_le M) (Ne.symm hM)
      have hbd := coxeterLength_mul_le (simpleReflection i) (wordProd M)
      rw [coxeterLength_simpleReflection] at hbd
      rw [ite_eq_right hM, mul_zero, ite_eq_right (by omega)]

/-- Product of `gen` along a reduced word of $w$ equals `basis w`. -/
theorem prod_map_gen_of_reduced [Semiring R] {L : List ℕ} {w : SymmInf}
    (hprod : wordProd L = w) (hlen : L.length = coxeterLength w) :
    (L.map (gen : ℕ → NilCoxeter R)).prod = basis w := by
  rw [prod_map_gen_eq_ite, hprod, ite_eq_left hlen]

/-- Product of `gen` along any non-reduced word vanishes. -/
theorem prod_map_gen_of_not_reduced [Semiring R] {L : List ℕ}
    (hlen : L.length ≠ coxeterLength (wordProd L)) :
    (L.map (gen : ℕ → NilCoxeter R)).prod = 0 := by
  rw [prod_map_gen_eq_ite, ite_eq_right hlen]

/-- Functorial ring homomorphism `NilCoxeter R →+* NilCoxeter S` induced by `φ : R →+* S`. -/
noncomputable def mapRingHom {S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    NilCoxeter R →+* NilCoxeter S where
  toFun x := ⟨x.toFinsupp.mapRange φ (map_zero φ)⟩
  map_one' := by
    ext w
    change (Finsupp.single (1 : SymmInf) (1 : R)).mapRange φ (map_zero φ) w =
      (basis (1 : SymmInf) : NilCoxeter S).coeff w
    simp [coeff_def, basis_def, Finsupp.mapRange_single]
  map_mul' x y := by
    ext w
    have hL : (⟨(x * y).toFinsupp.mapRange φ (map_zero φ)⟩ : NilCoxeter S).coeff w =
        φ ((x * y).coeff w) := by
      simp [coeff_def]
    change (⟨(x * y).toFinsupp.mapRange φ (map_zero φ)⟩ : NilCoxeter S).coeff w =
      (⟨x.toFinsupp.mapRange φ (map_zero φ)⟩ *
        ⟨y.toFinsupp.mapRange φ (map_zero φ)⟩ : NilCoxeter S).coeff w
    rw [hL, coeff_mul, coeff_mul, map_finsuppSum]
    change x.toFinsupp.sum (fun u a ↦ φ (if coxeterLength w = coxeterLength u +
      coxeterLength (u⁻¹ * w) then a * y.coeff (u⁻¹ * w) else 0)) =
      (x.toFinsupp.mapRange φ (map_zero φ)).sum (fun u b ↦
        if coxeterLength w = coxeterLength u + coxeterLength (u⁻¹ * w) then
          b * φ (y.coeff (u⁻¹ * w))
        else 0)
    rw [Finsupp.sum_mapRange_index (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only
    split_ifs <;> simp [map_mul]
  map_zero' := by
    ext w
    simp only [coeff_def]
    rw [show (0 : NilCoxeter R).toFinsupp = 0 from rfl,
      show (0 : NilCoxeter S).toFinsupp = 0 from rfl]
    simp
  map_add' x y := by
    ext w
    change ((x.toFinsupp + y.toFinsupp).mapRange φ (map_zero φ)) w = _
    rw [Finsupp.mapRange_add (map_add φ)]
    rfl

/-- `mapRingHom φ` acts coefficientwise by applying `φ`. -/
@[simp] theorem coeff_mapRingHom {S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (x : NilCoxeter R) (w : SymmInf) : (mapRingHom φ x).coeff w = φ (x.coeff w) := by
  change (x.toFinsupp.mapRange φ (map_zero φ)) w = φ (x.toFinsupp w)
  simp

/-- `mapRingHom φ` fixes every standard basis element `basis w`. -/
@[simp] theorem mapRingHom_basis {S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (w : SymmInf) : mapRingHom φ (basis w) = basis w := by
  ext u
  rw [coeff_mapRingHom]
  by_cases h : u = w
  · subst h; simp
  · simp [coeff_basis_of_ne h]

/-- `mapRingHom φ` fixes every simple-reflection generator `gen i`. -/
@[simp] theorem mapRingHom_gen {S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (i : ℕ) :
    mapRingHom φ (gen i) = gen i :=
  mapRingHom_basis φ (simpleReflection i)

/-- Compatibility of `mapRingHom` with scalar multiplication. -/
theorem mapRingHom_smul {S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (r : R)
    (x : NilCoxeter R) : mapRingHom φ (r • x) = φ r • mapRingHom φ x := by
  ext w; simp

end Basic

section Witnesses

variable {R : Type*}

/-- Every basis element $T_w$ is nonzero over a nontrivial semiring. -/
theorem basis_ne_zero [Semiring R] [Nontrivial R] (w : SymmInf) :
    (basis w : NilCoxeter R) ≠ 0 := by
  intro h
  have hc := congrArg (fun x : NilCoxeter R ↦ x.coeff w) h
  rw [coeff_basis_self, coeff_zero] at hc
  exact one_ne_zero hc

/-- Every generator $u_i$ is nonzero over a nontrivial semiring. -/
theorem gen_ne_zero [Semiring R] [Nontrivial R] (i : ℕ) :
    (gen i : NilCoxeter R) ≠ 0 :=
  basis_ne_zero (simpleReflection i)

/-- Non-commutativity witness in `NilCoxeter ℤ`: $u_0 u_1 \neq u_1 u_0$. -/
theorem gen_zero_mul_gen_one_ne_comm :
    (gen 0 : NilCoxeter ℤ) * gen 1 ≠ gen 1 * gen 0 := by
  have h01 := coxeterLength_simpleReflection_mul_of_ne (i := 0) (j := 1) (by decide)
  have h10 := coxeterLength_simpleReflection_mul_of_ne (i := 1) (j := 0) (by decide)
  have hne : simpleReflection 0 * simpleReflection 1 ≠
      simpleReflection 1 * simpleReflection 0 := fun h ↦ by
    have h0 := congrArg (fun w : SymmInf ↦ (w : Equiv.Perm ℕ) 0) h
    simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply,
      coe_simpleReflection] at h0
    revert h0; decide
  intro h
  have hc := congrArg (fun x : NilCoxeter ℤ ↦ x.coeff (simpleReflection 0 * simpleReflection 1)) h
  rw [gen_def, gen_def, basis_mul_basis, basis_mul_basis, coxeterLength_simpleReflection,
    coxeterLength_simpleReflection, h01, h10, ite_eq_left rfl, ite_eq_left rfl,
    coeff_basis_self, coeff_basis_of_ne hne] at hc
  omega

/-- Concrete braid product witness in `NilCoxeter ℤ`: $u_0 u_1 u_0 = T_{t_{0,2}}$. -/
theorem gen_zero_mul_one_mul_zero_eq_basis :
    (gen 0 : NilCoxeter ℤ) * gen 1 * gen 0 = basis (swapPerm 0 2) := by
  have hswap : wordProd [0, 1, 0] = swapPerm 0 2 := by
    ext x
    simp only [wordProd_cons, wordProd_nil, mul_one, Subgroup.coe_mul, Equiv.Perm.coe_mul,
      Function.comp_apply, coe_simpleReflection, coe_swapPerm]
    rcases x with _ | _ | _ | x
    · decide
    · decide
    · decide
    · have hs0 : Equiv.swap 0 (0 + 1) (x + 3) = x + 3 :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      have hs1 : Equiv.swap 1 (1 + 1) (x + 3) = x + 3 :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      have h02 : Equiv.swap 0 2 (x + 3) = x + 3 :=
        Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
      rw [hs0, hs1, hs0, h02]
  have hlen : coxeterLength (swapPerm 0 2) = 3 := by
    rw [← hswap, wordProd_cons, wordProd_cons, wordProd_singleton, ← mul_assoc]
    exact coxeterLength_simpleReflection_braid 0
  have hprod := prod_map_gen_of_reduced (R := ℤ) (L := [0, 1, 0]) hswap (by simp [hlen])
  simpa [List.map_cons, List.prod_cons, mul_assoc] using hprod

/-- Concrete nilpotency + commutation calculation in `NilCoxeter ℤ`:
$(u_0 + u_2)^2 = 2\, u_0 u_2$. -/
theorem add_gen_sq :
    ((gen 0 : NilCoxeter ℤ) + gen 2) ^ 2 = (2 : ℤ) • (gen 0 * gen 2) := by
  rw [sq, add_mul, mul_add, mul_add, gen_mul_self, gen_mul_self, zero_add, add_zero,
    ← gen_mul_comm (i := 0) (j := 2) (by decide), two_zsmul]

end Witnesses

end NilCoxeter

end PaperLib.Combinatorics.DoubleSchubert
