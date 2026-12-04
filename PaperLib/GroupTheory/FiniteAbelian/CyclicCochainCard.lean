module

public import Mathlib.Algebra.Module.Torsion.Basic

import Mathlib.Data.Sym.Card

/-!
# Cyclic Homomorphisms, Pointed Normalized Cochains, and Symmetric Trivial-Action Cohomology

Explicit structural equivalences and exact finite cardinality formulas for homomorphisms out of
cyclic groups $\mathbb{Z}/n\mathbb{Z}$, pointed normalized $1$- and $2$-cochains, the
trivial-action $1$-coboundary differential, pointed symmetric $2$-cochains, and the quotient
of pointed symmetric $2$-cochains modulo trivial-action $1$-coboundaries.

## Main declarations

* `ZMod.addMonoidHomEquivTorsionBy`, `ZMod.natCard_torsionBy`,
  `ZMod.natCard_addMonoidHom_eq_torsionBy`, `ZMod.natCard_addMonoidHom`, `ZMod.gcd_dvd_pow_sub_one`.
* `AddGroup.pointedOneCochains`, `AddGroup.pointedOneCochainsAddEquiv`,
  `AddGroup.natCard_pointedOneCochains`, `AddGroup.natCard_pointedOneCochains_zmod`,
  `AddGroup.pointedTwoCochains`, `AddGroup.pointedTwoCochainsAddEquiv`,
  `AddGroup.natCard_pointedTwoCochains`, `AddGroup.natCard_pointedTwoCochains_zmod`.
* `AddGroup.trivialCoboundary₁`, `AddGroup.kerTrivialCoboundary₁AddEquiv`,
  `AddGroup.natCard_range_trivialCoboundary₁_mul_natCard_hom`,
  `AddGroup.natCard_range_trivialCoboundary₁_zmod`.
* `AddGroup.pointedSymmTwoCochains`, `AddGroup.pointedSymmTwoCochainsAddEquivSym2`,
  `AddGroup.natCard_pointedSymmTwoCochains`, `AddGroup.natCard_pointedSymmTwoCochains_zmod`,
  `AddGroup.trivialCoboundary₁ToSymm`, `AddGroup.ker_trivialCoboundary₁ToSymm_eq`,
  `AddGroup.natCard_range_trivialCoboundary₁ToSymm_mul_natCard_hom`,
  `AddGroup.natCard_range_trivialCoboundary₁ToSymm_zmod`, `AddGroup.SymmTrivialCohomologyTwo`,
  `AddGroup.SymmTrivialCohomologyTwo.mk`, `AddGroup.natCard_symmTrivialCohomologyTwo`,
  `AddGroup.natCard_symmTrivialCohomologyTwo_zmod`.
* `AddGroup.natCard_symmTrivialCohomologyTwo_zmod_four_two`,
  `AddGroup.nontrivial_symmTrivialCohomologyTwo_zmod_four_two`,
  `AddGroup.exists_pointedSymmTwoCochain_not_mem_range_trivialCoboundary₁ToSymm`,
  `AddGroup.exists_not_mem_pointedOneCochains`,
  `AddGroup.exists_pointedTwoCochain_not_mem_pointedSymmTwoCochains`.
-/

@[expose] public section

/-! ### 1. Cyclic `AddMonoidHom` classification and cardinality -/

namespace ZMod

section CyclicHom

/-- Evaluation at $1 \in \mathbb{Z}/n\mathbb{Z}$ identifies additive homomorphisms
$\mathbb{Z}/n\mathbb{Z} \to_+ A$ with the $n$-torsion subgroup $A[n]$ of an additive commutative
group $A$ (for every $n \in \mathbb{N}$, including $n = 0$). -/
def addMonoidHomEquivTorsionBy (n : ℕ) (A : Type*) [AddCommGroup A] :
    (ZMod n →+ A) ≃+ AddSubgroup.torsionBy A (n : ℤ) where
  toFun φ := ⟨φ 1, AddSubgroup.torsionBy.nsmul_iff.mpr <| by
    rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero]⟩
  invFun a := ZMod.lift n ⟨zmultiplesHom A a.1, by simp [zmultiplesHom_apply]⟩
  left_inv φ := AddMonoidHom.ext fun x ↦ by
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    rw [ZMod.lift_coe, zmultiplesHom_apply, ← map_zsmul, zsmul_eq_mul, mul_one]
  right_inv a := Subtype.ext <| by
    change ZMod.lift n ⟨zmultiplesHom A a.1, _⟩ 1 = a.1
    rw [← Int.cast_one (R := ZMod n), ZMod.lift_coe, zmultiplesHom_apply, one_zsmul]
  map_add' _ _ := rfl

section CyclicHomApi

variable {n : ℕ} {A : Type*} [AddCommGroup A]

@[simp, grind =]
theorem addMonoidHomEquivTorsionBy_apply (φ : ZMod n →+ A) :
    (addMonoidHomEquivTorsionBy n A φ : A) = φ 1 := rfl

@[simp, grind =]
theorem addMonoidHomEquivTorsionBy_symm_apply_intCast (a : AddSubgroup.torsionBy A (n : ℤ))
    (k : ℤ) : (addMonoidHomEquivTorsionBy n A).symm a (k : ZMod n) = k • (a : A) := by
  change ZMod.lift n ⟨zmultiplesHom A a.1, _⟩ (k : ZMod n) = k • (a : A)
  rw [ZMod.lift_coe, zmultiplesHom_apply]

@[simp, grind =]
theorem addMonoidHomEquivTorsionBy_symm_apply_natCast (a : AddSubgroup.torsionBy A (n : ℤ))
    (k : ℕ) : (addMonoidHomEquivTorsionBy n A).symm a (k : ZMod n) = k • (a : A) := by
  simpa [Int.cast_natCast, natCast_zsmul] using
    addMonoidHomEquivTorsionBy_symm_apply_intCast a (k : ℤ)

@[simp, grind =]
theorem addMonoidHomEquivTorsionBy_symm_apply_one (a : AddSubgroup.torsionBy A (n : ℤ)) :
    (addMonoidHomEquivTorsionBy n A).symm a 1 = (a : A) := by
  simpa using addMonoidHomEquivTorsionBy_symm_apply_intCast a 1

/-- Evaluation of `(ZMod.addMonoidHomEquivTorsionBy n A).symm` via `ZMod.val` for $n \neq 0$. -/
theorem addMonoidHomEquivTorsionBy_symm_apply [NeZero n] (a : AddSubgroup.torsionBy A (n : ℤ))
    (x : ZMod n) : (addMonoidHomEquivTorsionBy n A).symm a x = x.val • (a : A) := by
  rw [← addMonoidHomEquivTorsionBy_symm_apply_natCast a x.val, ZMod.natCast_zmod_val]

end CyclicHomApi

/-- The cardinality of $\mathrm{Hom}(\mathbb{Z}/n\mathbb{Z}, A)$ equals $|A[n]|$. -/
theorem natCard_addMonoidHom_eq_torsionBy (n : ℕ) (A : Type*) [AddCommGroup A] :
    Nat.card (ZMod n →+ A) = Nat.card (AddSubgroup.torsionBy A (n : ℤ)) :=
  Nat.card_congr (addMonoidHomEquivTorsionBy n A).toEquiv

/-- For $m \neq 0$, the $n$-torsion subgroup of $\mathbb{Z}/m\mathbb{Z}$ has order $\gcd(n, m)$. -/
theorem natCard_torsionBy (n m : ℕ) [NeZero m] :
    Nat.card (AddSubgroup.torsionBy (ZMod m) (n : ℤ)) = Nat.gcd n m := by
  have hker : AddSubgroup.torsionBy (ZMod m) (n : ℤ) = (nsmulAddMonoidHom n).ker := by ext x; simp
  rw [hker, IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod, Nat.gcd_comm]

/-- For $m \neq 0$, $|\mathrm{Hom}(\mathbb{Z}/n\mathbb{Z}, \mathbb{Z}/m\mathbb{Z})| =
\gcd(n, m)$. -/
theorem natCard_addMonoidHom (n m : ℕ) [NeZero m] :
    Nat.card (ZMod n →+ ZMod m) = Nat.gcd n m := by
  rw [natCard_addMonoidHom_eq_torsionBy, natCard_torsionBy]

/-- For $n \neq 0$, $\gcd(n, m)$ divides $m^{n-1}$. -/
theorem gcd_dvd_pow_sub_one (n m : ℕ) [NeZero n] : Nat.gcd n m ∣ m ^ (n - 1) := by
  rcases n with _ | (_ | j)
  · exact absurd rfl (NeZero.ne 0)
  · simp
  · exact dvd_trans (Nat.gcd_dvd_right _ _) (dvd_pow_self m (Nat.succ_ne_zero j))

end CyclicHom

end ZMod

/-! ### 2. Pointed normalized 1- and 2-cochain subgroups -/

namespace AddGroup

private lemma natCard_ne_zero (G : Type*) [Zero G] [Finite G] :
    Nat.card {x : G // x ≠ 0} = Nat.card G - 1 := by
  classical
  cases nonempty_fintype G
  have hzero : Fintype.card {x : G // x = 0} = 1 := Fintype.card_unique
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun x : G ↦ x = 0), hzero]

private lemma natCard_sym2_ne_zero (G : Type*) [Zero G] [Finite G] :
    Nat.card (Sym2 {x : G // x ≠ 0}) = Nat.card G * (Nat.card G - 1) / 2 := by
  classical
  cases nonempty_fintype G
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Sym2.card,
    Fintype.card_subtype_compl (fun x : G ↦ x = 0),
    Fintype.card_unique (α := {x : G // x = 0}),
    Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨0⟩), Nat.choose_two_right]

private lemma triangular_eq_add_prev (n : ℕ) :
    n * (n - 1) / 2 = (n - 1) + (n - 1) * (n - 2) / 2 := by
  rcases n with _ | (_ | j)
  · rfl
  · rfl
  · simp only [Nat.add_sub_cancel]
    rw [show j + 1 + 1 - 2 = j by omega,
      show (j + 1 + 1) * (j + 1) = (j + 1) * j + (j + 1) * 2 by ring,
      Nat.add_mul_div_right _ _ (by decide : 0 < 2), add_comm]

section PointedCochains

variable (G A : Type*) [Zero G] [AddGroup A]

/-- The additive subgroup of *pointed (normalized) $1$-cochains* $h : G \to A$ with $h(0) = 0$. -/
def pointedOneCochains : AddSubgroup (G → A) where
  carrier := {h | h 0 = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a 0 + b 0 = 0; rw [Set.mem_ofPred_eq.mp ha, Set.mem_ofPred_eq.mp hb, add_zero]
  neg_mem' {a} ha := by change -a 0 = 0; rw [Set.mem_ofPred_eq.mp ha, neg_zero]

/-- Restriction to $G \setminus \{0\}$ identifies pointed $1$-cochains with arbitrary functions
$\{x : G \mid x \neq 0\} \to A$. -/
noncomputable def pointedOneCochainsAddEquiv :
    pointedOneCochains G A ≃+ ({x : G // x ≠ 0} → A) := by
  classical
  exact
    { toFun := fun h x ↦ h.1 x.1
      invFun := fun f ↦ ⟨fun x ↦ if hx : x = 0 then 0 else f ⟨x, hx⟩, by
        change (if h : (0 : G) = 0 then 0 else _) = 0; simp⟩
      left_inv := fun h ↦ Subtype.ext <| funext fun x ↦ by
        by_cases hx : x = 0
        · subst hx; have h0 : h.1 0 = 0 := h.2; simp [h0]
        · simp [hx]
      right_inv := fun f ↦ funext fun x ↦ by simp [x.2]
      map_add' := fun _ _ ↦ rfl }

/-- For finite $G$, $|C^1_*(G, A)| = |A|^{|G| - 1}$ (in `Nat.card`). -/
theorem natCard_pointedOneCochains [Finite G] :
    Nat.card (pointedOneCochains G A) = Nat.card A ^ (Nat.card G - 1) := by
  rw [Nat.card_congr (pointedOneCochainsAddEquiv G A).toEquiv, Nat.card_fun, natCard_ne_zero]

/-- The additive subgroup of *pointed (normalized) $2$-cochains* $f : G \times G \to A$ satisfying
$f(0, x) = 0$ and $f(x, 0) = 0$ for all $x \in G$. -/
def pointedTwoCochains : AddSubgroup (G × G → A) where
  carrier := {f | ∀ x, f (0, x) = 0 ∧ f (x, 0) = 0}
  zero_mem' _ := ⟨rfl, rfl⟩
  add_mem' ha hb x := ⟨by simp [(ha x).1, (hb x).1], by simp [(ha x).2, (hb x).2]⟩
  neg_mem' ha x := ⟨by simp [(ha x).1], by simp [(ha x).2]⟩

/-- Restriction to $(G \setminus \{0\})^2$ identifies pointed $2$-cochains with arbitrary
functions on pairs of nonzero elements. -/
noncomputable def pointedTwoCochainsAddEquiv :
    pointedTwoCochains G A ≃+ ({x : G // x ≠ 0} × {x : G // x ≠ 0} → A) := by
  classical
  exact
    { toFun := fun f p ↦ f.1 (p.1.1, p.2.1)
      invFun := fun g ↦
        ⟨fun p ↦ if h₁ : p.1 = 0 then 0 else if h₂ : p.2 = 0 then 0 else g (⟨p.1, h₁⟩, ⟨p.2, h₂⟩),
          fun x ↦ ⟨by simp, by by_cases hx : x = 0 <;> simp [hx]⟩⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun ⟨x, y⟩ ↦ by
        by_cases hx : x = 0
        · simp [hx, (f.2 y).1]
        · by_cases hy : y = 0 <;> simp [hx, hy, (f.2 x).2]
      right_inv := fun g ↦ funext fun ⟨x, y⟩ ↦ by simp [x.2, y.2]
      map_add' := fun _ _ ↦ rfl }

/-- For finite $G$, $|C^2_*(G, A)| = |A|^{(|G| - 1)^2}$ (in `Nat.card`). -/
theorem natCard_pointedTwoCochains [Finite G] :
    Nat.card (pointedTwoCochains G A) = Nat.card A ^ (Nat.card G - 1) ^ 2 := by
  rw [Nat.card_congr (pointedTwoCochainsAddEquiv G A).toEquiv, Nat.card_fun, Nat.card_prod,
    natCard_ne_zero, sq]

variable {G A}

@[simp, grind =]
theorem mem_pointedOneCochains_iff {h : G → A} : h ∈ pointedOneCochains G A ↔ h 0 = 0 := Iff.rfl

@[simp, grind =]
theorem pointedOneCochainsAddEquiv_apply (h : pointedOneCochains G A) (x : {x : G // x ≠ 0}) :
    pointedOneCochainsAddEquiv G A h x = h.1 x.1 := by classical rfl

@[simp, grind =]
theorem pointedOneCochainsAddEquiv_symm_apply_zero (f : {x : G // x ≠ 0} → A) :
    ((pointedOneCochainsAddEquiv G A).symm f : G → A) 0 = 0 :=
  ((pointedOneCochainsAddEquiv G A).symm f).2

@[simp, grind =]
theorem pointedOneCochainsAddEquiv_symm_apply_of_ne (f : {x : G // x ≠ 0} → A) {x : G}
    (hx : x ≠ 0) : ((pointedOneCochainsAddEquiv G A).symm f : G → A) x = f ⟨x, hx⟩ := by
  classical simp [pointedOneCochainsAddEquiv, hx]

@[simp, grind =]
theorem mem_pointedTwoCochains_iff {f : G × G → A} :
    f ∈ pointedTwoCochains G A ↔ ∀ x, f (0, x) = 0 ∧ f (x, 0) = 0 := Iff.rfl

@[simp, grind =]
theorem pointedTwoCochainsAddEquiv_apply (f : pointedTwoCochains G A)
    (p : {x : G // x ≠ 0} × {x : G // x ≠ 0}) :
    pointedTwoCochainsAddEquiv G A f p = f.1 (p.1.1, p.2.1) := by classical rfl

@[simp, grind =]
theorem pointedTwoCochainsAddEquiv_symm_apply_zero_left
    (g : {x : G // x ≠ 0} × {x : G // x ≠ 0} → A) (x : G) :
    ((pointedTwoCochainsAddEquiv G A).symm g : G × G → A) (0, x) = 0 :=
  (((pointedTwoCochainsAddEquiv G A).symm g).2 x).1

@[simp, grind =]
theorem pointedTwoCochainsAddEquiv_symm_apply_zero_right
    (g : {x : G // x ≠ 0} × {x : G // x ≠ 0} → A) (x : G) :
    ((pointedTwoCochainsAddEquiv G A).symm g : G × G → A) (x, 0) = 0 :=
  (((pointedTwoCochainsAddEquiv G A).symm g).2 x).2

@[simp, grind =]
theorem pointedTwoCochainsAddEquiv_symm_apply_of_ne
    (g : {x : G // x ≠ 0} × {x : G // x ≠ 0} → A) {x y : G} (hx : x ≠ 0) (hy : y ≠ 0) :
    ((pointedTwoCochainsAddEquiv G A).symm g : G × G → A) (x, y) = g (⟨x, hx⟩, ⟨y, hy⟩) := by
  classical simp [pointedTwoCochainsAddEquiv, hx, hy]

end PointedCochains

/-- For $n \neq 0$, $|C^1_*(\mathbb{Z}/n\mathbb{Z}, \mathbb{Z}/m\mathbb{Z})| = m^{n-1}$. -/
theorem natCard_pointedOneCochains_zmod (n m : ℕ) [NeZero n] :
    Nat.card (pointedOneCochains (ZMod n) (ZMod m)) = m ^ (n - 1) := by
  rw [natCard_pointedOneCochains, Nat.card_zmod, Nat.card_zmod]

/-- For $n \neq 0$, $|C^2_*(\mathbb{Z}/n\mathbb{Z}, \mathbb{Z}/m\mathbb{Z})| =
m^{(n-1)^2}$. -/
theorem natCard_pointedTwoCochains_zmod (n m : ℕ) [NeZero n] :
    Nat.card (pointedTwoCochains (ZMod n) (ZMod m)) = m ^ (n - 1) ^ 2 := by
  rw [natCard_pointedTwoCochains, Nat.card_zmod, Nat.card_zmod]

/-! ### 3. Trivial-action additive 1-coboundary operator -/

section TrivialCoboundary

variable (G A : Type*) [AddMonoid G] [AddCommGroup A]

/-- The trivial-action $1$-coboundary $\delta_1 : C^1_*(G, A) \to_+ C^2_*(G, A)$,
$(\delta_1 h)(x, y) = h(y) - h(x + y) + h(x)$. -/
def trivialCoboundary₁ : pointedOneCochains G A →+ pointedTwoCochains G A where
  toFun h :=
    ⟨fun p ↦ h.1 p.2 - h.1 (p.1 + p.2) + h.1 p.1, fun x ↦ by
      have h0 : h.1 0 = 0 := h.2; exact ⟨by simp [h0], by simp [h0]⟩⟩
  map_zero' := Subtype.ext <| funext fun _ ↦ by simp
  map_add' h₁ h₂ := Subtype.ext <| funext fun ⟨x, y⟩ ↦ by
    change (h₁.1 y + h₂.1 y) - (h₁.1 (x + y) + h₂.1 (x + y)) + (h₁.1 x + h₂.1 x) =
      (h₁.1 y - h₁.1 (x + y) + h₁.1 x) + (h₂.1 y - h₂.1 (x + y) + h₂.1 x); abel

/-- The kernel of $\delta_1$ is canonically isomorphic to $\mathrm{Hom}(G, A)$. -/
def kerTrivialCoboundary₁AddEquiv : (trivialCoboundary₁ G A).ker ≃+ (G →+ A) where
  toFun h :=
    { toFun := h.1.1
      map_zero' := h.1.2
      map_add' := fun x y ↦ by
        have hxy : h.1.1 y - h.1.1 (x + y) + h.1.1 x = 0 := by
          simpa [trivialCoboundary₁] using congr_fun (congr_arg Subtype.val h.2) (x, y)
        exact (sub_eq_zero.mp (by rw [← hxy]; abel : h.1.1 x + h.1.1 y - h.1.1 (x + y) = 0)).symm }
  invFun φ := ⟨⟨φ, φ.map_zero⟩, Subtype.ext <| funext fun ⟨x, y⟩ ↦ by
    change φ y - φ (x + y) + φ x = 0; rw [map_add]; abel⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := AddMonoidHom.ext fun _ ↦ rfl
  map_add' _ _ := AddMonoidHom.ext fun _ ↦ rfl

/-- First-isomorphism cardinality identity:
$|\mathrm{im}(\delta_1)| \cdot |\mathrm{Hom}(G, A)| = |A|^{|G| - 1}$. -/
theorem natCard_range_trivialCoboundary₁_mul_natCard_hom [Finite G] :
    Nat.card (trivialCoboundary₁ G A).range * Nat.card (G →+ A) =
      Nat.card A ^ (Nat.card G - 1) := by
  rw [← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (trivialCoboundary₁ G A)).toEquiv,
    ← Nat.card_congr (kerTrivialCoboundary₁AddEquiv G A).toEquiv,
    ← AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (trivialCoboundary₁ G A).ker,
    natCard_pointedOneCochains]

variable {G A}

@[simp, grind =]
theorem trivialCoboundary₁_apply (h : pointedOneCochains G A) (x y : G) :
    (trivialCoboundary₁ G A h : G × G → A) (x, y) = h.1 y - h.1 (x + y) + h.1 x := rfl

@[simp, grind =]
theorem kerTrivialCoboundary₁AddEquiv_apply (h : (trivialCoboundary₁ G A).ker) (x : G) :
    kerTrivialCoboundary₁AddEquiv G A h x = h.1.1 x := rfl

@[simp, grind =]
theorem kerTrivialCoboundary₁AddEquiv_symm_apply (φ : G →+ A) (x : G) :
    ((kerTrivialCoboundary₁AddEquiv G A).symm φ : pointedOneCochains G A).1 x = φ x := rfl

end TrivialCoboundary

/-- For $n, m \neq 0$, $|\mathrm{im}(\delta_1)| = m^{n-1} / \gcd(n, m)$ on
$(\mathbb{Z}/n\mathbb{Z}, \mathbb{Z}/m\mathbb{Z})$. -/
theorem natCard_range_trivialCoboundary₁_zmod (n m : ℕ) [NeZero n] [NeZero m] :
    Nat.card (trivialCoboundary₁ (ZMod n) (ZMod m)).range = m ^ (n - 1) / Nat.gcd n m := by
  have h := natCard_range_trivialCoboundary₁_mul_natCard_hom (ZMod n) (ZMod m)
  rw [ZMod.natCard_addMonoidHom, Nat.card_zmod, Nat.card_zmod] at h
  exact Nat.eq_div_of_mul_eq_left (Nat.gcd_pos_of_pos_left m (NeZero.pos n)).ne' h

/-! ### 4. Pointed symmetric 2-cochains and symmetric trivial-action 2-cohomology -/

section PointedSymmTwoCochains

variable (G A : Type*) [Zero G] [AddGroup A]

/-- The additive subgroup of *pointed symmetric $2$-cochains* $f : G \times G \to A$ satisfying
$f(0, x) = 0 = f(x, 0)$ and $f(x, y) = f(y, x)$ for all $x, y \in G$. -/
def pointedSymmTwoCochains : AddSubgroup (G × G → A) where
  carrier := {f | (∀ x, f (0, x) = 0 ∧ f (x, 0) = 0) ∧ ∀ x y, f (x, y) = f (y, x)}
  zero_mem' := ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ rfl⟩
  add_mem' ha hb :=
    ⟨fun x ↦ ⟨by simp [(ha.1 x).1, (hb.1 x).1], by simp [(ha.1 x).2, (hb.1 x).2]⟩,
      fun x y ↦ by simp [ha.2 x y, hb.2 x y]⟩
  neg_mem' ha :=
    ⟨fun x ↦ ⟨by simp [(ha.1 x).1], by simp [(ha.1 x).2]⟩, fun x y ↦ by simp [ha.2 x y]⟩

/-- Every pointed symmetric $2$-cochain is a pointed $2$-cochain. -/
theorem pointedSymmTwoCochains_le_pointedTwoCochains :
    pointedSymmTwoCochains G A ≤ pointedTwoCochains G A := fun _ hf ↦ hf.1

/-- Restriction to unordered pairs of nonzero elements identifies pointed symmetric $2$-cochains
with functions $\mathrm{Sym}^2(G \setminus \{0\}) \to A$. -/
noncomputable def pointedSymmTwoCochainsAddEquivSym2 :
    pointedSymmTwoCochains G A ≃+ (Sym2 {x : G // x ≠ 0} → A) := by
  classical
  exact
    { toFun := fun f ↦ Sym2.lift ⟨fun x y ↦ f.1 (x.1, y.1), fun x y ↦ f.2.2 x.1 y.1⟩
      invFun := fun g ↦
        ⟨fun p ↦ if h₁ : p.1 = 0 then 0 else if h₂ : p.2 = 0 then 0 else
            g s(⟨p.1, h₁⟩, ⟨p.2, h₂⟩),
          ⟨fun x ↦ ⟨by simp, by by_cases hx : x = 0 <;> simp [hx]⟩,
            fun x y ↦ by
              by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp [hx, hy, Sym2.eq_swap]⟩⟩
      left_inv := fun f ↦ Subtype.ext <| funext fun ⟨x, y⟩ ↦ by
        by_cases hx : x = 0
        · simp [hx, (f.2.1 y).1]
        · by_cases hy : y = 0 <;> simp [hx, hy, (f.2.1 x).2]
      right_inv := fun g ↦ funext fun z ↦ by
        induction z using Sym2.ind with | _ x y => simp [x.2, y.2]
      map_add' := fun f₁ f₂ ↦ funext fun z ↦ by
        induction z using Sym2.ind with | _ x y => rfl }

/-- For finite $G$, $|C^{2,\mathrm{sym}}_*(G, A)| = |A|^{|G|(|G|-1)/2}$ (in `Nat.card`). -/
theorem natCard_pointedSymmTwoCochains [Finite G] :
    Nat.card (pointedSymmTwoCochains G A) = Nat.card A ^ (Nat.card G * (Nat.card G - 1) / 2) := by
  rw [Nat.card_congr (pointedSymmTwoCochainsAddEquivSym2 G A).toEquiv, Nat.card_fun,
    natCard_sym2_ne_zero]

variable {G A}

@[simp, grind =]
theorem mem_pointedSymmTwoCochains_iff {f : G × G → A} :
    f ∈ pointedSymmTwoCochains G A ↔
      (∀ x, f (0, x) = 0 ∧ f (x, 0) = 0) ∧ ∀ x y, f (x, y) = f (y, x) := Iff.rfl

@[simp, grind =]
theorem pointedSymmTwoCochainsAddEquivSym2_apply_mk (f : pointedSymmTwoCochains G A)
    (x y : {x : G // x ≠ 0}) :
    pointedSymmTwoCochainsAddEquivSym2 G A f s(x, y) = f.1 (x.1, y.1) := by classical rfl

@[simp, grind =]
theorem pointedSymmTwoCochainsAddEquivSym2_symm_apply_zero_left
    (g : Sym2 {x : G // x ≠ 0} → A) (x : G) :
    ((pointedSymmTwoCochainsAddEquivSym2 G A).symm g : G × G → A) (0, x) = 0 :=
  (((pointedSymmTwoCochainsAddEquivSym2 G A).symm g).2.1 x).1

@[simp, grind =]
theorem pointedSymmTwoCochainsAddEquivSym2_symm_apply_zero_right
    (g : Sym2 {x : G // x ≠ 0} → A) (x : G) :
    ((pointedSymmTwoCochainsAddEquivSym2 G A).symm g : G × G → A) (x, 0) = 0 :=
  (((pointedSymmTwoCochainsAddEquivSym2 G A).symm g).2.1 x).2

@[simp, grind =]
theorem pointedSymmTwoCochainsAddEquivSym2_symm_apply_of_ne
    (g : Sym2 {x : G // x ≠ 0} → A) {x y : G} (hx : x ≠ 0) (hy : y ≠ 0) :
    ((pointedSymmTwoCochainsAddEquivSym2 G A).symm g : G × G → A) (x, y) =
      g s(⟨x, hx⟩, ⟨y, hy⟩) := by
  classical simp [pointedSymmTwoCochainsAddEquivSym2, hx, hy]

end PointedSymmTwoCochains

/-- For $n \neq 0$, $|C^{2,\mathrm{sym}}_*(\mathbb{Z}/n\mathbb{Z}, \mathbb{Z}/m\mathbb{Z})| =
m^{n(n-1)/2}$. -/
theorem natCard_pointedSymmTwoCochains_zmod (n m : ℕ) [NeZero n] :
    Nat.card (pointedSymmTwoCochains (ZMod n) (ZMod m)) = m ^ (n * (n - 1) / 2) := by
  rw [natCard_pointedSymmTwoCochains, Nat.card_zmod, Nat.card_zmod]

section SymmTrivialCohomology

variable (G A : Type*) [AddCommMonoid G] [AddCommGroup A]

/-- When $G$ is commutative, $\delta_1$ lands in pointed symmetric $2$-cochains
$C^{2,\mathrm{sym}}_*(G, A)$. -/
def trivialCoboundary₁ToSymm : pointedOneCochains G A →+ pointedSymmTwoCochains G A where
  toFun h :=
    ⟨fun p ↦ h.1 p.2 - h.1 (p.1 + p.2) + h.1 p.1,
      ⟨fun x ↦ by have h0 : h.1 0 = 0 := h.2; exact ⟨by simp [h0], by simp [h0]⟩,
      fun x y ↦ by dsimp only; rw [add_comm x y]; abel⟩⟩
  map_zero' := Subtype.ext <| funext fun _ ↦ by simp
  map_add' h₁ h₂ := Subtype.ext <| funext fun ⟨x, y⟩ ↦ by
    change (h₁.1 y + h₂.1 y) - (h₁.1 (x + y) + h₂.1 (x + y)) + (h₁.1 x + h₂.1 x) =
      (h₁.1 y - h₁.1 (x + y) + h₁.1 x) + (h₂.1 y - h₂.1 (x + y) + h₂.1 x); abel

/-- The kernel of `trivialCoboundary₁ToSymm` equals the kernel of `trivialCoboundary₁`. -/
theorem ker_trivialCoboundary₁ToSymm_eq :
    (trivialCoboundary₁ToSymm G A).ker = (trivialCoboundary₁ G A).ker := by
  ext h
  simp only [AddMonoidHom.mem_ker, Subtype.ext_iff, funext_iff, Prod.forall,
    trivialCoboundary₁_apply]
  rfl

/-- First-isomorphism cardinality identity:
$|\mathrm{im}(\delta_1^{\mathrm{sym}})| \cdot |\mathrm{Hom}(G, A)| = |A|^{|G| - 1}$. -/
theorem natCard_range_trivialCoboundary₁ToSymm_mul_natCard_hom [Finite G] :
    Nat.card (trivialCoboundary₁ToSymm G A).range * Nat.card (G →+ A) =
      Nat.card A ^ (Nat.card G - 1) := by
  have heq := QuotientAddGroup.quotientAddEquivOfEq (ker_trivialCoboundary₁ToSymm_eq G A)
  rw [← Nat.card_congr
      (QuotientAddGroup.quotientKerEquivRange (trivialCoboundary₁ToSymm G A)).toEquiv,
    Nat.card_congr heq.toEquiv,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (trivialCoboundary₁ G A)).toEquiv,
    natCard_range_trivialCoboundary₁_mul_natCard_hom]

/-- The quotient of pointed symmetric $2$-cochains by trivial-action $1$-coboundaries:
$C^{2,\mathrm{sym}}_*(G, A) / \mathrm{im}(\delta_1)$. -/
def SymmTrivialCohomologyTwo : Type _ :=
  pointedSymmTwoCochains G A ⧸ (trivialCoboundary₁ToSymm G A).range

/-- Additive commutative group structure on `AddGroup.SymmTrivialCohomologyTwo G A`. -/
instance instAddCommGroupSymmTrivialCohomologyTwo : AddCommGroup (SymmTrivialCohomologyTwo G A) :=
  inferInstanceAs (AddCommGroup (pointedSymmTwoCochains G A ⧸ (trivialCoboundary₁ToSymm G A).range))

/-- Finiteness of `AddGroup.SymmTrivialCohomologyTwo G A` for finite $G$ and $A$. -/
instance instFiniteSymmTrivialCohomologyTwo [Finite G] [Finite A] :
    Finite (SymmTrivialCohomologyTwo G A) :=
  inferInstanceAs (Finite (pointedSymmTwoCochains G A ⧸ (trivialCoboundary₁ToSymm G A).range))

/-- Canonical quotient homomorphism
$C^{2,\mathrm{sym}}_*(G, A) \to_+ C^{2,\mathrm{sym}}_*(G, A) / \mathrm{im}(\delta_1)$. -/
def SymmTrivialCohomologyTwo.mk : pointedSymmTwoCochains G A →+ SymmTrivialCohomologyTwo G A :=
  QuotientAddGroup.mk' (trivialCoboundary₁ToSymm G A).range

/-- The canonical projection onto `SymmTrivialCohomologyTwo G A` is surjective. -/
theorem SymmTrivialCohomologyTwo.mk_surjective :
    Function.Surjective (SymmTrivialCohomologyTwo.mk G A) := QuotientAddGroup.mk'_surjective _

/-- Exact cardinality of $C^{2,\mathrm{sym}}_*(G, A) / \mathrm{im}(\delta_1)$:
$|C^{2,\mathrm{sym}}_*(G, A) / \mathrm{im}(\delta_1)| =
|\mathrm{Hom}(G, A)| \cdot |A|^{(|G|-1)(|G|-2)/2}$. -/
theorem natCard_symmTrivialCohomologyTwo [Finite G] [Finite A] :
    Nat.card (SymmTrivialCohomologyTwo G A) =
      Nat.card (G →+ A) * Nat.card A ^ ((Nat.card G - 1) * (Nat.card G - 2) / 2) := by
  have hlag := (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (trivialCoboundary₁ToSymm G A).range).symm
  rw [natCard_pointedSymmTwoCochains G A] at hlag
  have hrange := natCard_range_trivialCoboundary₁ToSymm_mul_natCard_hom G A
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := (trivialCoboundary₁ToSymm G A).range))
  calc Nat.card (SymmTrivialCohomologyTwo G A) * Nat.card (trivialCoboundary₁ToSymm G A).range
      = Nat.card A ^ ((Nat.card G - 1) + (Nat.card G - 1) * (Nat.card G - 2) / 2) :=
          hlag.trans (by rw [triangular_eq_add_prev])
    _ = Nat.card (trivialCoboundary₁ToSymm G A).range * Nat.card (G →+ A) *
          Nat.card A ^ ((Nat.card G - 1) * (Nat.card G - 2) / 2) := by rw [pow_add, hrange]
    _ = Nat.card (G →+ A) * Nat.card A ^ ((Nat.card G - 1) * (Nat.card G - 2) / 2) *
          Nat.card (trivialCoboundary₁ToSymm G A).range := by ring

variable {G A}

@[simp, grind =]
theorem trivialCoboundary₁ToSymm_apply (h : pointedOneCochains G A) (x y : G) :
    (trivialCoboundary₁ToSymm G A h : G × G → A) (x, y) = h.1 y - h.1 (x + y) + h.1 x := rfl

@[simp, grind =]
theorem SymmTrivialCohomologyTwo.mk_eq_zero_iff (f : pointedSymmTwoCochains G A) :
    SymmTrivialCohomologyTwo.mk G A f = 0 ↔ f ∈ (trivialCoboundary₁ToSymm G A).range :=
  QuotientAddGroup.eq_zero_iff f

end SymmTrivialCohomology

/-- For $n, m \neq 0$, $|\mathrm{im}(\delta_1^{\mathrm{sym}})| = m^{n-1} / \gcd(n, m)$ on
$(\mathbb{Z}/n\mathbb{Z}, \mathbb{Z}/m\mathbb{Z})$. -/
theorem natCard_range_trivialCoboundary₁ToSymm_zmod (n m : ℕ) [NeZero n] [NeZero m] :
    Nat.card (trivialCoboundary₁ToSymm (ZMod n) (ZMod m)).range = m ^ (n - 1) / Nat.gcd n m := by
  have h := natCard_range_trivialCoboundary₁ToSymm_mul_natCard_hom (ZMod n) (ZMod m)
  rw [ZMod.natCard_addMonoidHom, Nat.card_zmod, Nat.card_zmod] at h
  exact Nat.eq_div_of_mul_eq_left (Nat.gcd_pos_of_pos_left m (NeZero.pos n)).ne' h

/-- For $n, m \neq 0$,
$|C^{2,\mathrm{sym}}_*(\mathbb{Z}/n\mathbb{Z}, \mathbb{Z}/m\mathbb{Z}) / \mathrm{im}(\delta_1)|
= \gcd(n, m) \cdot m^{(n-1)(n-2)/2}$. -/
theorem natCard_symmTrivialCohomologyTwo_zmod (n m : ℕ) [NeZero n] [NeZero m] :
    Nat.card (SymmTrivialCohomologyTwo (ZMod n) (ZMod m)) =
      Nat.gcd n m * m ^ ((n - 1) * (n - 2) / 2) := by
  rw [natCard_symmTrivialCohomologyTwo, ZMod.natCard_addMonoidHom, Nat.card_zmod, Nat.card_zmod]

/-! ### 5. Positive and negative nontrivial witnesses -/

section Witnesses

/-- Concrete evaluation: $|C^{2,\mathrm{sym}}_*(\mathbb{Z}/4\mathbb{Z}, \mathbb{Z}/2\mathbb{Z}) /
\mathrm{im}(\delta_1)| = 16$. -/
theorem natCard_symmTrivialCohomologyTwo_zmod_four_two :
    Nat.card (SymmTrivialCohomologyTwo (ZMod 4) (ZMod 2)) = 16 := by
  rw [natCard_symmTrivialCohomologyTwo_zmod]; decide

/-- The quotient `SymmTrivialCohomologyTwo (ZMod 4) (ZMod 2)` is nontrivial. -/
theorem nontrivial_symmTrivialCohomologyTwo_zmod_four_two :
    Nontrivial (SymmTrivialCohomologyTwo (ZMod 4) (ZMod 2)) := by
  rw [← Finite.one_lt_card_iff_nontrivial, natCard_symmTrivialCohomologyTwo_zmod_four_two]; decide

/-- Some pointed symmetric $2$-cochain on $(\mathbb{Z}/4\mathbb{Z}, \mathbb{Z}/2\mathbb{Z})$ lies
outside $\mathrm{im}(\delta_1)$. -/
theorem exists_pointedSymmTwoCochain_not_mem_range_trivialCoboundary₁ToSymm :
    ∃ f : pointedSymmTwoCochains (ZMod 4) (ZMod 2),
      f ∉ (trivialCoboundary₁ToSymm (ZMod 4) (ZMod 2)).range := by
  have := nontrivial_symmTrivialCohomologyTwo_zmod_four_two
  obtain ⟨q, hq⟩ := exists_ne (0 : SymmTrivialCohomologyTwo (ZMod 4) (ZMod 2))
  obtain ⟨f, rfl⟩ := SymmTrivialCohomologyTwo.mk_surjective (ZMod 4) (ZMod 2) q
  exact ⟨f, by simpa [SymmTrivialCohomologyTwo.mk_eq_zero_iff] using hq⟩

/-- Non-tautology witness: on $\mathbb{Z}/3\mathbb{Z}$, the constant-$1$ map is not pointed. -/
theorem exists_not_mem_pointedOneCochains :
    ∃ h : ZMod 3 → ZMod 3, h ∉ pointedOneCochains (ZMod 3) (ZMod 3) := ⟨fun _ ↦ 1, by simp⟩

/-- Separation witness: on $\mathbb{Z}/3\mathbb{Z}$, some pointed $2$-cochain is not symmetric. -/
theorem exists_pointedTwoCochain_not_mem_pointedSymmTwoCochains :
    ∃ f : ZMod 3 × ZMod 3 → ZMod 3,
      f ∈ pointedTwoCochains (ZMod 3) (ZMod 3) ∧
        f ∉ pointedSymmTwoCochains (ZMod 3) (ZMod 3) := by
  refine ⟨fun p ↦ if p.1 = 1 ∧ p.2 = 2 then 1 else 0,
    fun x ↦ ⟨by simp, by simp [show (0 : ZMod 3) ≠ 2 by decide]⟩, fun hf ↦ ?_⟩
  have hsym := hf.2 1 2; simp [show (2 : ZMod 3) ≠ 1 by decide] at hsym

end Witnesses

end AddGroup
