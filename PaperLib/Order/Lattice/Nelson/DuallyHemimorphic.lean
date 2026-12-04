/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Lattice.Nelson.SemiNelson

/-!
# Dually Hemimorphic Semi-Nelson Algebras, Centers, and Quotients

This module formalizes Cornejo–San Martín's variety $\mathcal{DSN}$ of dually hemimorphic
semi-Nelson algebras (`PaperLib.DuallyHemimorphicSemiNelson`), their raw-operation constructor
`PaperLib.DuallyHemimorphicSemiNelson.ofAxioms`, congruence compatibility of
`PaperLib.SemiNelsonAlgebra.equiv` with `PaperLib.DuallyHemimorphicSemiNelson.dhPrime`,
canonical centeredness (`PaperLib.DuallyHemimorphicSemiNelson.isCentered_dhPrime_top`,
`PaperLib.DuallyHemimorphicSemiNelson.eq_dhPrime_top_of_isCentered`), the quotient dually
hemimorphic semi-Heyting algebra $\mathbf{dsH}(A)$
(`PaperLib.SemiNelsonAlgebra.Quotient.instDuallyHemimorphicSemiHeyting`), homomorphisms and
isomorphisms (`PaperLib.DuallyHemimorphicSemiNelsonHom`,
`PaperLib.DuallyHemimorphicSemiNelsonHomClass`, `PaperLib.DuallyHemimorphicSemiNelsonEquiv`) with
the quotient functor
`PaperLib.DuallyHemimorphicSemiNelsonHom.toQuotientDuallyHemimorphicHom`, the sharp Boolean
classification (`PaperLib.BooleanAlgebra.toDuallyHemimorphicSemiNelson` on subsingleton Boolean
algebras, `PaperLib.BooleanAlgebra.not_exists_duallyHemimorphicSemiNelson`,
`PaperLib.DuallyHemimorphicSemiNelson.isEmpty_bool`), and the three-element non-Boolean witness on
`KleeneThreeChain`.

## Main declarations

- `PaperLib.DuallyHemimorphicSemiNelson`, `PaperLib.DuallyHemimorphicSemiNelson.dhPrime`,
  `PaperLib.DuallyHemimorphicSemiNelson.ext`, `PaperLib.DuallyHemimorphicSemiNelson.ofAxioms`,
  `PaperLib.DuallyHemimorphicSemiNelson.dhPrime_bot`: typeclass of dually hemimorphic semi-Nelson
  algebras satisfying `(DSN1)`–`(DSN7)`, extensionality on underlying order, `sImp`, and `dhPrime`,
  raw-operation constructor, and $\bot' = \top$.
- Congruence, quotient $\mathbf{dsH}(A)$, and centeredness:
  `PaperLib.DuallyHemimorphicSemiNelson.dhPrime_congr`,
  `PaperLib.DuallyHemimorphicSemiNelson.equiv_dhPrime_top_bot`,
  `PaperLib.DuallyHemimorphicSemiNelson.inv_dhPrime_equiv`,
  `PaperLib.DuallyHemimorphicSemiNelson.dhPrime_inf_equiv`,
  `PaperLib.DuallyHemimorphicSemiNelson.isCentered_dhPrime_top`,
  `PaperLib.DuallyHemimorphicSemiNelson.eq_dhPrime_top_of_isCentered`,
  `PaperLib.SemiNelsonAlgebra.Quotient.instDuallyHemimorphicSemiHeyting`,
  `PaperLib.SemiNelsonAlgebra.quotientMk_dhNeg`.
- Morphisms, equivalences, and quotient functor: `PaperLib.DuallyHemimorphicSemiNelsonHom`,
  `PaperLib.DuallyHemimorphicSemiNelsonHomClass`, `PaperLib.DuallyHemimorphicSemiNelsonEquiv`,
  `PaperLib.DuallyHemimorphicSemiNelsonHom.toQuotientDuallyHemimorphicHom`.
- Boolean characterization and non-Boolean witness:
  `PaperLib.BooleanAlgebra.toDuallyHemimorphicSemiNelson`,
  `PaperLib.BooleanAlgebra.dhPrime_toDuallyHemimorphicSemiNelson`,
  `PaperLib.BooleanAlgebra.not_exists_duallyHemimorphicSemiNelson`,
  `PaperLib.DuallyHemimorphicSemiNelson.isEmpty_bool`,
  `PaperLib.KleeneThreeChain.instDuallyHemimorphicSemiNelson`,
  `PaperLib.DuallyHemimorphicSemiNelson.exists_nonBoolean`.

## References

- Juan Manuel Cornejo and Hanamantagouda P. Sankappanavar, *A Logic for Dually Hemimorphic
  Semi-Heyting Algebras and its Axiomatic Extensions*, Bulletin of the Section of Logic, 2022,
  `doi:10.18778/0138-0680.2022.23`.
- Juan Manuel Cornejo and Ignacio D. Viglizzo, *Semi-Nelson algebras*, Order, 2016,
  `doi:10.1007/s11083-016-9416-x`.
- Juan Manuel Cornejo, Andrés Gallardo, and Ignacio D. Viglizzo, *A categorial equivalence for
  semi-Nelson algebras*, Soft Computing, 2021, `doi:10.1007/s00500-021-06198-y`.
-/

public section

namespace PaperLib

/-! ### Dually hemimorphic semi-Nelson algebras and constructor -/

/-- A **dually hemimorphic semi-Nelson algebra** is a semi-Nelson algebra equipped with a unary
operation `dhPrime` ($x'$) satisfying axioms `(DSN1)`–`(DSN7)`. -/
class DuallyHemimorphicSemiNelson (A : Type*) extends SemiNelsonAlgebra A where
  /-- The unary operation $x \mapsto x'$ on a dually hemimorphic semi-Nelson algebra. -/
  dhPrime : A → A
  /-- Boundary axiom `(DSN1)`: $({\sim}\top)' = \top$. -/
  dhPrime_inv_top : dhPrime (InvolutionLattice.inv ⊤) = ⊤
  /-- Boundary axiom `(DSN2)`: $\top' \Rightarrow_{\mathrm{SN}} {\sim}\top = \top$. -/
  dhPrime_top_sImp_inv_top : sImp (dhPrime ⊤) (InvolutionLattice.inv ⊤) = ⊤
  /-- Congruence axiom `(DSN3)`:
  $\bigl((x \Rightarrow_{\mathrm{SN}} y) \wedge (y \Rightarrow_{\mathrm{SN}} x) \wedge x'\bigr)
  \Rightarrow_{\mathrm{N}}
  \bigl((x \Rightarrow_{\mathrm{SN}} y) \wedge (y \Rightarrow_{\mathrm{SN}} x) \wedge y\bigr)'
  = \top$.
  -/
  dhPrime_congr_aux : ∀ x y : A,
    SemiNelsonAlgebra.nImp ((sImp x y ⊓ sImp y x) ⊓ dhPrime x)
      (dhPrime ((sImp x y ⊓ sImp y x) ⊓ y)) = ⊤
  /-- Involution-implication upper bound axiom `(DSN4)`:
  ${\sim}(x') \Rightarrow_{\mathrm{SN}} ({\sim}x \wedge (x' \Rightarrow_{\mathrm{SN}} x)) = \top$.
  -/
  inv_dhPrime_sImp : ∀ x : A,
    sImp (InvolutionLattice.inv (dhPrime x)) (InvolutionLattice.inv x ⊓ sImp (dhPrime x) x) = ⊤
  /-- Involution-implication lower bound axiom `(DSN5)`:
  $({\sim}x \wedge (x' \Rightarrow_{\mathrm{SN}} x)) \Rightarrow_{\mathrm{SN}} {\sim}(x') = \top$.
  -/
  inf_sImp_dhPrime_sImp_inv : ∀ x : A,
    sImp (InvolutionLattice.inv x ⊓ sImp (dhPrime x) x) (InvolutionLattice.inv (dhPrime x)) = ⊤
  /-- Meet-to-join upper bound axiom `(DSN6)`:
  $(x \wedge y)' \Rightarrow_{\mathrm{SN}} (x' \vee y') = \top$. -/
  dhPrime_inf_sImp_sup : ∀ x y : A, sImp (dhPrime (x ⊓ y)) (dhPrime x ⊔ dhPrime y) = ⊤
  /-- Meet-to-join lower bound axiom `(DSN7)`:
  $(x' \vee y') \Rightarrow_{\mathrm{SN}} (x \wedge y)' = \top$. -/
  sup_dhPrime_sImp_inf : ∀ x y : A, sImp (dhPrime x ⊔ dhPrime y) (dhPrime (x ⊓ y)) = ⊤

namespace DuallyHemimorphicSemiNelson

/-- Two `DuallyHemimorphicSemiNelson` structures on the same carrier coincide whenever their
underlying order relations, semi-Nelson implications, and `dhPrime` operations agree pointwise. -/
@[ext]
theorem ext {A : Type*} :
    ∀ {D₁ D₂ : DuallyHemimorphicSemiNelson A},
      (∀ x y : A, @LE.le A D₁.toLE x y ↔ @LE.le A D₂.toLE x y) →
      (∀ x y : A, D₁.sImp x y = D₂.sImp x y) →
      (∀ x : A, D₁.dhPrime x = D₂.dhPrime x) → D₁ = D₂
  | { toSemiNelsonAlgebra := s₁, dhPrime := f₁,
      dhPrime_inv_top := _, dhPrime_top_sImp_inv_top := _, dhPrime_congr_aux := _,
      inv_dhPrime_sImp := _, inf_sImp_dhPrime_sImp_inv := _,
      dhPrime_inf_sImp_sup := _, sup_dhPrime_sImp_inf := _ },
    { toSemiNelsonAlgebra := s₂, dhPrime := f₂,
      dhPrime_inv_top := _, dhPrime_top_sImp_inv_top := _, dhPrime_congr_aux := _,
      inv_dhPrime_sImp := _, inf_sImp_dhPrime_sImp_inv := _,
      dhPrime_inf_sImp_sup := _, sup_dhPrime_sImp_inf := _ }, hle, hsImp, hdh => by
    have hs : s₁ = s₂ := SemiNelsonAlgebra.ext hle hsImp
    subst hs
    have hf : f₁ = f₂ := funext hdh
    subst hf
    rfl

/-- Constructor for `DuallyHemimorphicSemiNelson` from raw operations
`(inf, sup, imp, neg, dh, one)` satisfying `(SN1)`–`(SN11)` and `(DSN1)`–`(DSN7)`. -/
@[expose, instance_reducible]
def ofAxioms {A : Type*} (inf sup imp : A → A → A) (neg dh : A → A) (one : A)
    (h1 : ∀ x y, inf x (sup x y) = x)
    (h2 : ∀ x y z, inf x (sup y z) = sup (inf z x) (inf y x))
    (h3 : ∀ x, neg (neg x) = x)
    (h4 : ∀ x y, neg (inf x y) = sup (neg x) (neg y))
    (h5 : ∀ x y, inf x (neg x) = inf (inf x (neg x)) (sup y (neg y)))
    (h6 : ∀ x y, inf x (imp x (inf x y)) = inf x (sup (neg x) y))
    (h7 : ∀ x y z, imp x (inf x (imp y (inf y z))) = imp (inf x y) (inf (inf x y) z))
    (h8 : ∀ x y z,
      let h := fun u v ↦ imp u (inf u v)
      h (h x y) (h (h y x) (h (imp x z) (imp y z))) = one)
    (h9 : ∀ x y z,
      let h := fun u v ↦ imp u (inf u v)
      h (h x y) (h (h y x) (h (imp z x) (imp z y))) = one)
    (h10 : ∀ x y,
      let h := fun u v ↦ imp u (inf u v)
      h (neg (imp x y)) (inf x (neg y)) = one)
    (h11 : ∀ x y,
      let h := fun u v ↦ imp u (inf u v)
      h (inf x (neg y)) (neg (imp x y)) = one)
    (hd1 : dh (neg one) = one)
    (hd2 : imp (dh one) (neg one) = one)
    (hd3 : ∀ x y,
      let h := fun u v ↦ imp u (inf u v)
      h (inf (inf (imp x y) (imp y x)) (dh x)) (dh (inf (inf (imp x y) (imp y x)) y)) = one)
    (hd4 : ∀ x, imp (neg (dh x)) (inf (neg x) (imp (dh x) x)) = one)
    (hd5 : ∀ x, imp (inf (neg x) (imp (dh x) x)) (neg (dh x)) = one)
    (hd6 : ∀ x y, imp (dh (inf x y)) (sup (dh x) (dh y)) = one)
    (hd7 : ∀ x y, imp (sup (dh x) (dh y)) (dh (inf x y)) = one) :
    DuallyHemimorphicSemiNelson A :=
  let sn : SemiNelsonAlgebra A :=
    SemiNelsonAlgebra.ofAxioms inf sup imp neg one h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  { toSemiNelsonAlgebra := sn
    dhPrime := dh
    dhPrime_inv_top := hd1
    dhPrime_top_sImp_inv_top := hd2
    dhPrime_congr_aux := fun x y ↦ by
      change @SemiNelsonAlgebra.nImp A sn
        (inf (inf (imp x y) (imp y x)) (dh x))
        (dh (inf (inf (imp x y) (imp y x)) y)) = one
      rw [SemiNelsonAlgebra.nImp_def]
      exact hd3 x y
    inv_dhPrime_sImp := hd4
    inf_sImp_dhPrime_sImp_inv := hd5
    dhPrime_inf_sImp_sup := hd6
    sup_dhPrime_sImp_inf := hd7 }

section OfAxiomsEval

variable {A : Type*} (inf sup imp : A → A → A) (neg dh : A → A) (one : A)
  (h1 : ∀ x y, inf x (sup x y) = x)
  (h2 : ∀ x y z, inf x (sup y z) = sup (inf z x) (inf y x))
  (h3 : ∀ x, neg (neg x) = x)
  (h4 : ∀ x y, neg (inf x y) = sup (neg x) (neg y))
  (h5 : ∀ x y, inf x (neg x) = inf (inf x (neg x)) (sup y (neg y)))
  (h6 : ∀ x y, inf x (imp x (inf x y)) = inf x (sup (neg x) y))
  (h7 : ∀ x y z, imp x (inf x (imp y (inf y z))) = imp (inf x y) (inf (inf x y) z))
  (h8 : ∀ x y z, let h := fun u v ↦ imp u (inf u v)
    h (h x y) (h (h y x) (h (imp x z) (imp y z))) = one)
  (h9 : ∀ x y z, let h := fun u v ↦ imp u (inf u v)
    h (h x y) (h (h y x) (h (imp z x) (imp z y))) = one)
  (h10 : ∀ x y, let h := fun u v ↦ imp u (inf u v); h (neg (imp x y)) (inf x (neg y)) = one)
  (h11 : ∀ x y, let h := fun u v ↦ imp u (inf u v); h (inf x (neg y)) (neg (imp x y)) = one)
  (hd1 : dh (neg one) = one)
  (hd2 : imp (dh one) (neg one) = one)
  (hd3 : ∀ x y, let h := fun u v ↦ imp u (inf u v)
    h (inf (inf (imp x y) (imp y x)) (dh x)) (dh (inf (inf (imp x y) (imp y x)) y)) = one)
  (hd4 : ∀ x, imp (neg (dh x)) (inf (neg x) (imp (dh x) x)) = one)
  (hd5 : ∀ x, imp (inf (neg x) (imp (dh x) x)) (neg (dh x)) = one)
  (hd6 : ∀ x y, imp (dh (inf x y)) (sup (dh x) (dh y)) = one)
  (hd7 : ∀ x y, imp (sup (dh x) (dh y)) (dh (inf x y)) = one)

/-- Evaluation of meet in `DuallyHemimorphicSemiNelson.ofAxioms`. -/
@[simp]
theorem ofAxioms_inf (x y : A) :
    @Min.min A (ofAxioms inf sup imp neg dh one h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      hd1 hd2 hd3 hd4 hd5 hd6 hd7).toMin x y = inf x y :=
  rfl

/-- Evaluation of join in `DuallyHemimorphicSemiNelson.ofAxioms`. -/
@[simp]
theorem ofAxioms_sup (x y : A) :
    @Max.max A (ofAxioms inf sup imp neg dh one h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      hd1 hd2 hd3 hd4 hd5 hd6 hd7).toMax x y = sup x y :=
  rfl

/-- Evaluation of top element in `DuallyHemimorphicSemiNelson.ofAxioms`. -/
@[simp]
theorem ofAxioms_top :
    @Top.top A (ofAxioms inf sup imp neg dh one h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      hd1 hd2 hd3 hd4 hd5 hd6 hd7).toTop = one :=
  rfl

/-- Evaluation of bottom element in `DuallyHemimorphicSemiNelson.ofAxioms`. -/
@[simp]
theorem ofAxioms_bot :
    @Bot.bot A (ofAxioms inf sup imp neg dh one h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      hd1 hd2 hd3 hd4 hd5 hd6 hd7).toBot = neg one :=
  rfl

/-- Evaluation of involution in `DuallyHemimorphicSemiNelson.ofAxioms`. -/
@[simp]
theorem ofAxioms_inv (x : A) :
    @InvolutionLattice.inv A (ofAxioms inf sup imp neg dh one h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      hd1 hd2 hd3 hd4 hd5 hd6 hd7).toInvolutionLattice x = neg x :=
  rfl

/-- Evaluation of semi-Nelson implication in `DuallyHemimorphicSemiNelson.ofAxioms`. -/
@[simp]
theorem ofAxioms_sImp (x y : A) :
    @SemiNelsonAlgebra.sImp A (ofAxioms inf sup imp neg dh one h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      hd1 hd2 hd3 hd4 hd5 hd6 hd7).toSemiNelsonAlgebra x y = imp x y :=
  rfl

/-- Evaluation of `dhPrime` in `DuallyHemimorphicSemiNelson.ofAxioms`. -/
@[simp]
theorem ofAxioms_dhPrime (x : A) :
    @dhPrime A (ofAxioms inf sup imp neg dh one h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      hd1 hd2 hd3 hd4 hd5 hd6 hd7) x = dh x :=
  rfl

/-- Order characterization in `DuallyHemimorphicSemiNelson.ofAxioms`. -/
theorem ofAxioms_le_iff (x y : A) :
    @LE.le A (ofAxioms inf sup imp neg dh one h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      hd1 hd2 hd3 hd4 hd5 hd6 hd7).toLE x y ↔ inf x y = x :=
  Iff.rfl

end OfAxiomsEval

/-! ### Congruence compatibility, calculus, and centeredness -/

section Calculus

variable {A : Type*} [DuallyHemimorphicSemiNelson A]

/-- Value of `dhPrime` at the bottom element: $\bot' = \top$. -/
@[simp, grind =]
theorem dhPrime_bot : dhPrime (⊥ : A) = ⊤ := by
  rw [← InvolutionLattice.inv_top]
  exact dhPrime_inv_top

/-- Compatibility of `SemiNelsonAlgebra.equiv` with `dhPrime`:
$x \equiv y \implies x' \equiv y'$. -/
theorem dhPrime_congr {x y : A} (h : SemiNelsonAlgebra.equiv x y) :
    SemiNelsonAlgebra.equiv (dhPrime x) (dhPrime y) := by
  rw [SemiNelsonAlgebra.equiv_def] at h
  rw [SemiNelsonAlgebra.equiv_iff]
  have h1 := dhPrime_congr_aux x y
  rw [h.1, h.2, inf_idem, top_inf_eq, top_inf_eq] at h1
  have h2 := dhPrime_congr_aux y x
  rw [h.2, h.1, inf_idem, top_inf_eq, top_inf_eq] at h2
  exact ⟨h1, h2⟩

/-- Equivalence of `dhPrime ⊤` with bottom: $\top' \equiv \bot$. -/
theorem equiv_dhPrime_top_bot : SemiNelsonAlgebra.equiv (dhPrime (⊤ : A)) ⊥ := by
  rw [SemiNelsonAlgebra.equiv_iff]
  have htop : SemiNelsonAlgebra.sImp (dhPrime (⊤ : A)) ⊥ = ⊤ := by
    rw [← InvolutionLattice.inv_top]
    exact dhPrime_top_sImp_inv_top
  exact ⟨SemiNelsonAlgebra.nImp_eq_top_of_sImp_eq_top htop,
    SemiNelsonAlgebra.bot_nImp (dhPrime (⊤ : A))⟩

/-- Congruence equivalence for involution of `dhPrime`:
${\sim}(x') \equiv {\sim}x \wedge (x' \Rightarrow_{\mathrm{SN}} x)$. -/
theorem inv_dhPrime_equiv (x : A) :
    SemiNelsonAlgebra.equiv (InvolutionLattice.inv (dhPrime x))
      (InvolutionLattice.inv x ⊓ SemiNelsonAlgebra.sImp (dhPrime x) x) :=
  (SemiNelsonAlgebra.equiv_def _ _).mpr ⟨inv_dhPrime_sImp x, inf_sImp_dhPrime_sImp_inv x⟩

/-- Congruence equivalence for `dhPrime` of a meet:
$(x \wedge y)' \equiv x' \vee y'$. -/
theorem dhPrime_inf_equiv (x y : A) :
    SemiNelsonAlgebra.equiv (dhPrime (x ⊓ y)) (dhPrime x ⊔ dhPrime y) :=
  (SemiNelsonAlgebra.equiv_def _ _).mpr ⟨dhPrime_inf_sImp_sup x y, sup_dhPrime_sImp_inf x y⟩

/-- Every dually hemimorphic semi-Nelson algebra is centered with center `dhPrime ⊤`:
${\sim}(\top') = \top'$. -/
theorem isCentered_dhPrime_top : SemiNelsonAlgebra.IsCentered (dhPrime (⊤ : A)) := by
  have h4 := inv_dhPrime_sImp (⊤ : A)
  rw [InvolutionLattice.inv_top, bot_inf_eq] at h4
  have hinv_bot : SemiNelsonAlgebra.nImp (InvolutionLattice.inv (dhPrime (⊤ : A))) ⊥ = ⊤ :=
    SemiNelsonAlgebra.nImp_eq_top_of_sImp_eq_top h4
  have h1 : SemiNelsonAlgebra.nImp (InvolutionLattice.inv (dhPrime (⊤ : A))) (dhPrime (⊤ : A)) =
      ⊤ :=
    SemiNelsonAlgebra.nImp_eq_top_trans hinv_bot (SemiNelsonAlgebra.bot_nImp _)
  have h2s : SemiNelsonAlgebra.sImp (dhPrime (⊤ : A)) ⊥ = ⊤ := by
    rw [← InvolutionLattice.inv_top]
    exact dhPrime_top_sImp_inv_top
  have htop_bot : SemiNelsonAlgebra.nImp (dhPrime (⊤ : A)) ⊥ = ⊤ :=
    SemiNelsonAlgebra.nImp_eq_top_of_sImp_eq_top h2s
  have h2 : SemiNelsonAlgebra.nImp (dhPrime (⊤ : A)) (InvolutionLattice.inv (dhPrime (⊤ : A))) =
      ⊤ :=
    SemiNelsonAlgebra.nImp_eq_top_trans htop_bot (SemiNelsonAlgebra.bot_nImp _)
  rw [SemiNelsonAlgebra.isCentered_iff]
  let _ := SemiNelsonAlgebra.toNelsonAlgebra A
  have h1' : NelsonAlgebra.nImp (InvolutionLattice.inv (dhPrime (⊤ : A))) (dhPrime (⊤ : A)) =
      ⊤ := by
    rw [SemiNelsonAlgebra.toNelsonAlgebra_nImp]
    exact h1
  have h2' : NelsonAlgebra.nImp (dhPrime (⊤ : A)) (InvolutionLattice.inv (dhPrime (⊤ : A))) =
      ⊤ := by
    rw [SemiNelsonAlgebra.toNelsonAlgebra_nImp]
    exact h2
  exact NelsonAlgebra.eq_of_nImp_eq_top h1' h2'
    (by rw [InvolutionLattice.inv_inv]; exact h2')
    (by rw [InvolutionLattice.inv_inv]; exact h1')

/-- The unique center of any dually hemimorphic semi-Nelson algebra equals `dhPrime ⊤`. -/
theorem eq_dhPrime_top_of_isCentered {c : A} (hc : SemiNelsonAlgebra.IsCentered c) :
    c = dhPrime (⊤ : A) :=
  SemiNelsonAlgebra.IsCentered.unique hc isCentered_dhPrime_top

end Calculus

end DuallyHemimorphicSemiNelson

/-! ### Quotient dually hemimorphic semi-Heyting algebra `dsH(A)` -/

namespace SemiNelsonAlgebra

/-- The quotient $\mathbf{dsH}(A) = A / {\equiv}$ of a dually hemimorphic semi-Nelson algebra
carries a canonical `DuallyHemimorphicSemiHeyting` structure with $[x]^\dagger := [x']$. -/
instance Quotient.instDuallyHemimorphicSemiHeyting {A : Type*} [DuallyHemimorphicSemiNelson A] :
    DuallyHemimorphicSemiHeyting (SemiNelsonAlgebra.Quotient A) where
  __ := Quotient.instSemiHeytingAlgebra
  dhNeg := _root_.Quotient.map DuallyHemimorphicSemiNelson.dhPrime
    (fun _ _ h ↦ DuallyHemimorphicSemiNelson.dhPrime_congr h)
  dhNeg_bot := congrArg quotientMk DuallyHemimorphicSemiNelson.dhPrime_bot
  dhNeg_top := quotientMk_eq_iff.mpr DuallyHemimorphicSemiNelson.equiv_dhPrime_top_bot
  dhNeg_inf x y :=
    _root_.Quotient.inductionOn₂ x y fun a b ↦
      quotientMk_eq_iff.mpr (DuallyHemimorphicSemiNelson.dhPrime_inf_equiv a b)

/-- The quotient projection sends `dhPrime` to `DuallyHemimorphicSemiHeyting.dhNeg`. -/
@[simp, grind =]
theorem quotientMk_dhNeg {A : Type*} [DuallyHemimorphicSemiNelson A] (a : A) :
    DuallyHemimorphicSemiHeyting.dhNeg (quotientMk a) =
      quotientMk (DuallyHemimorphicSemiNelson.dhPrime a) :=
  rfl

end SemiNelsonAlgebra

/-! ### Homomorphisms, equivalences, and quotient functor -/

section Hom

/-- A **dually hemimorphic semi-Nelson algebra homomorphism** is a semi-Nelson homomorphism
preserving `DuallyHemimorphicSemiNelson.dhPrime`. -/
structure DuallyHemimorphicSemiNelsonHom (A B : Type*)
    [DuallyHemimorphicSemiNelson A] [DuallyHemimorphicSemiNelson B] extends
    SemiNelsonHom A B where
  /-- Preservation of `DuallyHemimorphicSemiNelson.dhPrime`. -/
  protected map_dhPrime' : ∀ a : A,
    toFun (DuallyHemimorphicSemiNelson.dhPrime a) = DuallyHemimorphicSemiNelson.dhPrime (toFun a)

/-- Typeclass asserting that `F` is a type of dually hemimorphic semi-Nelson homomorphisms from
`A` to `B`. -/
class DuallyHemimorphicSemiNelsonHomClass (F A B : Type*)
    [DuallyHemimorphicSemiNelson A] [DuallyHemimorphicSemiNelson B] [FunLike F A B] :
    Prop extends SemiNelsonHomClass F A B where
  /-- Preservation of `DuallyHemimorphicSemiNelson.dhPrime`. -/
  map_dhPrime (f : F) : ∀ a : A,
    f (DuallyHemimorphicSemiNelson.dhPrime a) = DuallyHemimorphicSemiNelson.dhPrime (f a)

export DuallyHemimorphicSemiNelsonHomClass (map_dhPrime)

attribute [simp] map_dhPrime

namespace DuallyHemimorphicSemiNelsonHom

variable {A B C D : Type*} [DuallyHemimorphicSemiNelson A] [DuallyHemimorphicSemiNelson B]
  [DuallyHemimorphicSemiNelson C] [DuallyHemimorphicSemiNelson D]

/-- Coercion of a `DuallyHemimorphicSemiNelsonHom` to its underlying function. -/
instance instFunLike : FunLike (DuallyHemimorphicSemiNelsonHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _, _⟩, _, _⟩, _⟩ := f
    obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _, _⟩, _, _⟩, _⟩ := g
    congr

/-- Bundled `DuallyHemimorphicSemiNelsonHom` is a `BoundedLatticeHomClass`. -/
instance instBoundedLatticeHomClass :
    BoundedLatticeHomClass (DuallyHemimorphicSemiNelsonHom A B) A B where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'

/-- Bundled `DuallyHemimorphicSemiNelsonHom` is a `DuallyHemimorphicSemiNelsonHomClass`. -/
instance instDuallyHemimorphicSemiNelsonHomClass :
    DuallyHemimorphicSemiNelsonHomClass (DuallyHemimorphicSemiNelsonHom A B) A B where
  toBoundedLatticeHomClass := inferInstance
  map_inv f := f.map_inv'
  map_sImp f := f.map_sImp'
  map_dhPrime f := f.map_dhPrime'

/-- Extensionality for `DuallyHemimorphicSemiNelsonHom`. -/
@[ext]
theorem ext {f g : DuallyHemimorphicSemiNelsonHom A B} (h : ∀ x : A, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercion to `SemiNelsonHom`. -/
@[simp]
theorem coe_toSemiNelsonHom (f : DuallyHemimorphicSemiNelsonHom A B) :
    (f.toSemiNelsonHom : A → B) = f :=
  rfl

/-- Coercion from the constructor `DuallyHemimorphicSemiNelsonHom.mk`. -/
@[simp]
theorem coe_mk (f : SemiNelsonHom A B)
    (hd : ∀ a : A,
      f (DuallyHemimorphicSemiNelson.dhPrime a) = DuallyHemimorphicSemiNelson.dhPrime (f a)) :
    (⟨f, hd⟩ : DuallyHemimorphicSemiNelsonHom A B) = (f : A → B) :=
  rfl

variable (A) in
/-- Identity homomorphism of a dually hemimorphic semi-Nelson algebra. -/
@[expose]
def id : DuallyHemimorphicSemiNelsonHom A A where
  __ := SemiNelsonHom.id A
  map_dhPrime' _ := rfl

/-- Evaluation of `DuallyHemimorphicSemiNelsonHom.id`. -/
@[simp]
theorem coe_id : (id A : A → A) = _root_.id :=
  rfl

/-- Composition of dually hemimorphic semi-Nelson algebra homomorphisms. -/
@[expose]
def comp (g : DuallyHemimorphicSemiNelsonHom B C) (f : DuallyHemimorphicSemiNelsonHom A B) :
    DuallyHemimorphicSemiNelsonHom A C where
  __ := g.toSemiNelsonHom.comp f.toSemiNelsonHom
  map_dhPrime' a := by
    change g (f (DuallyHemimorphicSemiNelson.dhPrime a)) =
      DuallyHemimorphicSemiNelson.dhPrime (g (f a))
    rw [map_dhPrime, map_dhPrime]

/-- Coercion of a composition of dually hemimorphic semi-Nelson homomorphisms. -/
@[simp]
theorem coe_comp (g : DuallyHemimorphicSemiNelsonHom B C)
    (f : DuallyHemimorphicSemiNelsonHom A B) : (g.comp f : A → C) = g ∘ f :=
  rfl

/-- Associativity of composition for `DuallyHemimorphicSemiNelsonHom`. -/
@[simp]
theorem comp_assoc (h : DuallyHemimorphicSemiNelsonHom C D)
    (g : DuallyHemimorphicSemiNelsonHom B C) (f : DuallyHemimorphicSemiNelsonHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  rfl

/-- Left identity of composition for `DuallyHemimorphicSemiNelsonHom`. -/
@[simp]
theorem id_comp (f : DuallyHemimorphicSemiNelsonHom A B) : (id B).comp f = f :=
  ext fun _ ↦ rfl

/-- Right identity of composition for `DuallyHemimorphicSemiNelsonHom`. -/
@[simp]
theorem comp_id (f : DuallyHemimorphicSemiNelsonHom A B) : f.comp (id A) = f :=
  ext fun _ ↦ rfl

/-- Functorial action of `DuallyHemimorphicSemiNelsonHom` on the quotient dually hemimorphic
semi-Heyting algebras $\mathbf{dsH}(A) \to \mathbf{dsH}(B)$. -/
@[expose]
def toQuotientDuallyHemimorphicHom (f : DuallyHemimorphicSemiNelsonHom A B) :
    DuallyHemimorphicSemiHeytingHom (SemiNelsonAlgebra.Quotient A) (SemiNelsonAlgebra.Quotient B)
    where
  __ := SemiNelsonAlgebra.Quotient.mapHom f.toSemiNelsonHom
  map_dhNeg' x :=
    _root_.Quotient.inductionOn x fun a ↦ by
      change SemiNelsonAlgebra.Quotient.mapHom f.toSemiNelsonHom
          (DuallyHemimorphicSemiHeyting.dhNeg (SemiNelsonAlgebra.quotientMk a)) =
        DuallyHemimorphicSemiHeyting.dhNeg
          (SemiNelsonAlgebra.Quotient.mapHom f.toSemiNelsonHom (SemiNelsonAlgebra.quotientMk a))
      rw [SemiNelsonAlgebra.quotientMk_dhNeg, SemiNelsonAlgebra.Quotient.mapHom_apply,
        SemiNelsonAlgebra.Quotient.mapHom_apply, SemiNelsonAlgebra.quotientMk_dhNeg]
      exact congrArg SemiNelsonAlgebra.quotientMk (map_dhPrime f a)

/-- Action of `toQuotientDuallyHemimorphicHom` on equivalence classes. -/
@[simp, grind =]
theorem toQuotientDuallyHemimorphicHom_apply (f : DuallyHemimorphicSemiNelsonHom A B) (a : A) :
    f.toQuotientDuallyHemimorphicHom (SemiNelsonAlgebra.quotientMk a) =
      SemiNelsonAlgebra.quotientMk (f a) :=
  rfl

/-- `toQuotientDuallyHemimorphicHom` preserves identity morphisms. -/
@[simp]
theorem toQuotientDuallyHemimorphicHom_id :
    (id A).toQuotientDuallyHemimorphicHom =
      DuallyHemimorphicSemiHeytingHom.id (SemiNelsonAlgebra.Quotient A) := by
  ext x
  exact _root_.Quotient.inductionOn x fun _ ↦ rfl

/-- `toQuotientDuallyHemimorphicHom` preserves composition of morphisms. -/
@[simp]
theorem toQuotientDuallyHemimorphicHom_comp (g : DuallyHemimorphicSemiNelsonHom B C)
    (f : DuallyHemimorphicSemiNelsonHom A B) :
    (g.comp f).toQuotientDuallyHemimorphicHom =
      g.toQuotientDuallyHemimorphicHom.comp f.toQuotientDuallyHemimorphicHom := by
  ext x
  exact _root_.Quotient.inductionOn x fun _ ↦ rfl

/-- Underlying `SemiHeytingHom` of `toQuotientDuallyHemimorphicHom` coincides with
`SemiNelsonAlgebra.Quotient.mapHom`. -/
theorem toQuotientDuallyHemimorphicHom_toSemiHeytingHom (f : DuallyHemimorphicSemiNelsonHom A B) :
    f.toQuotientDuallyHemimorphicHom.toSemiHeytingHom =
      SemiNelsonAlgebra.Quotient.mapHom f.toSemiNelsonHom :=
  rfl

end DuallyHemimorphicSemiNelsonHom

/-- A **dually hemimorphic semi-Nelson algebra isomorphism** is a semi-Nelson isomorphism
preserving `DuallyHemimorphicSemiNelson.dhPrime`. -/
structure DuallyHemimorphicSemiNelsonEquiv (A B : Type*)
    [DuallyHemimorphicSemiNelson A] [DuallyHemimorphicSemiNelson B] extends
    SemiNelsonEquiv A B where
  /-- Preservation of `DuallyHemimorphicSemiNelson.dhPrime`. -/
  protected map_dhPrime' : ∀ a : A,
    toFun (DuallyHemimorphicSemiNelson.dhPrime a) = DuallyHemimorphicSemiNelson.dhPrime (toFun a)

namespace DuallyHemimorphicSemiNelsonEquiv

variable {A B C : Type*} [DuallyHemimorphicSemiNelson A] [DuallyHemimorphicSemiNelson B]
  [DuallyHemimorphicSemiNelson C]

/-- Equivalence coercion for `DuallyHemimorphicSemiNelsonEquiv`. -/
instance instEquivLike : EquivLike (DuallyHemimorphicSemiNelsonEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ h₂ := by
    obtain ⟨⟨⟨⟨_, _, _, _⟩, _⟩, _, _⟩, _⟩ := e₁
    obtain ⟨⟨⟨⟨_, _, _, _⟩, _⟩, _, _⟩, _⟩ := e₂
    congr

/-- Every `DuallyHemimorphicSemiNelsonEquiv` is an `OrderIsoClass`. -/
instance instOrderIsoClass : OrderIsoClass (DuallyHemimorphicSemiNelsonEquiv A B) A B where
  map_le_map_iff e := e.map_rel_iff'

/-- Every `DuallyHemimorphicSemiNelsonEquiv` is a `DuallyHemimorphicSemiNelsonHomClass`. -/
instance instDuallyHemimorphicSemiNelsonHomClass :
    DuallyHemimorphicSemiNelsonHomClass (DuallyHemimorphicSemiNelsonEquiv A B) A B where
  toBoundedLatticeHomClass := inferInstance
  map_inv e := e.map_inv'
  map_sImp e := e.map_sImp'
  map_dhPrime e := e.map_dhPrime'

/-- Extensionality for `DuallyHemimorphicSemiNelsonEquiv`. -/
@[ext]
theorem ext {e₁ e₂ : DuallyHemimorphicSemiNelsonEquiv A B} (h : ∀ x : A, e₁ x = e₂ x) :
    e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Underlying `DuallyHemimorphicSemiNelsonHom` of a `DuallyHemimorphicSemiNelsonEquiv`. -/
@[expose]
def toDuallyHemimorphicSemiNelsonHom (e : DuallyHemimorphicSemiNelsonEquiv A B) :
    DuallyHemimorphicSemiNelsonHom A B where
  toFun := e
  map_sup' := map_sup e
  map_inf' := map_inf e
  map_top' := map_top e
  map_bot' := map_bot e
  map_inv' := e.map_inv'
  map_sImp' := e.map_sImp'
  map_dhPrime' := e.map_dhPrime'

/-- Coercion to `DuallyHemimorphicSemiNelsonHom` agrees pointwise. -/
@[simp]
theorem coe_toDuallyHemimorphicSemiNelsonHom (e : DuallyHemimorphicSemiNelsonEquiv A B) :
    (e.toDuallyHemimorphicSemiNelsonHom : A → B) = e :=
  rfl

variable (A) in
/-- Identity isomorphism of a dually hemimorphic semi-Nelson algebra. -/
@[expose]
def refl : DuallyHemimorphicSemiNelsonEquiv A A where
  __ := SemiNelsonEquiv.refl A
  map_dhPrime' _ := rfl

/-- Evaluation of `DuallyHemimorphicSemiNelsonEquiv.refl`. -/
@[simp]
theorem coe_refl : (refl A : A → A) = id :=
  rfl

/-- Inverse isomorphism of dually hemimorphic semi-Nelson algebras. -/
@[expose]
def symm (e : DuallyHemimorphicSemiNelsonEquiv A B) :
    DuallyHemimorphicSemiNelsonEquiv B A where
  __ := e.toSemiNelsonEquiv.symm
  map_dhPrime' a := by
    apply e.injective
    have ha : e (e.toSemiNelsonEquiv.symm a) = a := e.right_inv a
    have hda : e (e.toSemiNelsonEquiv.symm (DuallyHemimorphicSemiNelson.dhPrime a)) =
        DuallyHemimorphicSemiNelson.dhPrime a := e.right_inv _
    calc
      e (e.toSemiNelsonEquiv.symm (DuallyHemimorphicSemiNelson.dhPrime a)) =
          DuallyHemimorphicSemiNelson.dhPrime a := hda
      _ = DuallyHemimorphicSemiNelson.dhPrime (e (e.toSemiNelsonEquiv.symm a)) := by rw [ha]
      _ = e (DuallyHemimorphicSemiNelson.dhPrime (e.toSemiNelsonEquiv.symm a)) :=
        (map_dhPrime e _).symm

/-- Left cancellation `e.symm (e x) = x`. -/
@[simp]
theorem symm_apply_apply (e : DuallyHemimorphicSemiNelsonEquiv A B) (x : A) :
    e.symm (e x) = x :=
  e.left_inv x

/-- Right cancellation `e (e.symm y) = y`. -/
@[simp]
theorem apply_symm_apply (e : DuallyHemimorphicSemiNelsonEquiv A B) (y : B) :
    e (e.symm y) = y :=
  e.right_inv y

/-- Composition of isomorphisms of dually hemimorphic semi-Nelson algebras. -/
@[expose]
def trans (e₁ : DuallyHemimorphicSemiNelsonEquiv A B)
    (e₂ : DuallyHemimorphicSemiNelsonEquiv B C) :
    DuallyHemimorphicSemiNelsonEquiv A C where
  __ := e₁.toSemiNelsonEquiv.trans e₂.toSemiNelsonEquiv
  map_dhPrime' a := by
    change e₂ (e₁ (DuallyHemimorphicSemiNelson.dhPrime a)) =
      DuallyHemimorphicSemiNelson.dhPrime (e₂ (e₁ a))
    rw [map_dhPrime, map_dhPrime]

/-- Coercion of `DuallyHemimorphicSemiNelsonEquiv.trans`. -/
@[simp]
theorem coe_trans (e₁ : DuallyHemimorphicSemiNelsonEquiv A B)
    (e₂ : DuallyHemimorphicSemiNelsonEquiv B C) :
    (e₁.trans e₂ : A → C) = e₂ ∘ e₁ :=
  rfl

end DuallyHemimorphicSemiNelsonEquiv

end Hom

/-! ### Boolean centeredness obstruction and three-element non-Boolean witness -/

namespace BooleanAlgebra

/-- Equip any subsingleton `BooleanAlgebra` with its canonical `DuallyHemimorphicSemiNelson`
structure via `(BooleanAlgebra.toNelsonAlgebra B).toSemiNelsonAlgebra` and `dhPrime x := xᶜ`.
(By `DuallyHemimorphicSemiNelson.isCentered_dhPrime_top`, no nontrivial Boolean algebra admits
such a structure.) -/
@[expose, instance_reducible]
def toDuallyHemimorphicSemiNelson (B : Type*) [BooleanAlgebra B] [Subsingleton B] :
    DuallyHemimorphicSemiNelson B where
  __ := @NelsonAlgebra.toSemiNelsonAlgebra B (BooleanAlgebra.toNelsonAlgebra B)
  dhPrime := compl
  dhPrime_inv_top := Subsingleton.elim _ _
  dhPrime_top_sImp_inv_top := Subsingleton.elim _ _
  dhPrime_congr_aux _ _ := Subsingleton.elim _ _
  inv_dhPrime_sImp _ := Subsingleton.elim _ _
  inf_sImp_dhPrime_sImp_inv _ := Subsingleton.elim _ _
  dhPrime_inf_sImp_sup _ _ := Subsingleton.elim _ _
  sup_dhPrime_sImp_inf _ _ := Subsingleton.elim _ _

/-- Evaluation of `dhPrime` in `BooleanAlgebra.toDuallyHemimorphicSemiNelson`. -/
@[simp, grind =]
theorem dhPrime_toDuallyHemimorphicSemiNelson {B : Type*} [BooleanAlgebra B] [Subsingleton B]
    (x : B) :
    @DuallyHemimorphicSemiNelson.dhPrime B (toDuallyHemimorphicSemiNelson B) x = xᶜ :=
  rfl

end BooleanAlgebra

private lemma compl_ne_self_of_nontrivial {B : Type*} [BooleanAlgebra B] [Nontrivial B]
    (c : B) : cᶜ ≠ c := fun h ↦ bot_ne_top (α := B) <| by
  calc
    (⊥ : B) = c ⊓ cᶜ := inf_compl_eq_bot.symm
    _ = c := by rw [h, inf_idem]
    _ = c ⊔ cᶜ := by rw [h, sup_idem]
    _ = ⊤ := sup_compl_eq_top

/-- No nontrivial Boolean algebra admits a `DuallyHemimorphicSemiNelson` structure compatible with
its canonical `KleeneLattice` involution $x' = x^{\mathrm{c}}$, because centeredness
${\sim}(\top') = \top'$ forces $\bot = \top$. -/
theorem BooleanAlgebra.not_exists_duallyHemimorphicSemiNelson (B : Type*) [BooleanAlgebra B]
    [Nontrivial B] :
    ¬ ∃ D : DuallyHemimorphicSemiNelson B,
      D.toKleeneLattice = _root_.BooleanAlgebra.toKleeneLattice := by
  rintro ⟨D, hkl⟩
  have hcenter := @DuallyHemimorphicSemiNelson.isCentered_dhPrime_top B D
  rw [SemiNelsonAlgebra.isCentered_iff] at hcenter
  let c : B := @DuallyHemimorphicSemiNelson.dhPrime B D (@Top.top B D.toTop)
  have hinv : @InvolutionLattice.inv B D.toInvolutionLattice c = c := hcenter
  have hkl_inv : @InvolutionLattice.inv B D.toInvolutionLattice c =
      @InvolutionLattice.inv B
        (_root_.BooleanAlgebra.toKleeneLattice (A := B)).toInvolutionLattice c :=
    congrArg (fun k : KleeneLattice B ↦ @InvolutionLattice.inv B k.toInvolutionLattice c) hkl
  rw [_root_.BooleanAlgebra.inv_eq_compl] at hkl_inv
  exact compl_ne_self_of_nontrivial c (hkl_inv.symm.trans hinv)

/-- No `DuallyHemimorphicSemiNelson` structure exists on the two-element type `Bool`, since
every dually hemimorphic semi-Nelson algebra has a fixed point of `InvolutionLattice.inv`. -/
theorem DuallyHemimorphicSemiNelson.isEmpty_bool :
    IsEmpty (DuallyHemimorphicSemiNelson Bool) := ⟨fun D ↦ by
  let b : Bool := @Bot.bot Bool D.toBot
  let t : Bool := @Top.top Bool D.toTop
  let c : Bool := @DuallyHemimorphicSemiNelson.dhPrime Bool D t
  have hbt : b ≠ t := @bot_ne_top Bool D.toPartialOrder D.toBoundedOrder inferInstance
  have hc : @InvolutionLattice.inv Bool D.toInvolutionLattice c = c :=
    (SemiNelsonAlgebra.isCentered_iff).mp
      (@DuallyHemimorphicSemiNelson.isCentered_dhPrime_top Bool D)
  have hb_inv : @InvolutionLattice.inv Bool D.toInvolutionLattice b = t :=
    @InvolutionLattice.inv_bot Bool D.toBoundedInvolutionLattice
  have ht_inv : @InvolutionLattice.inv Bool D.toInvolutionLattice t = b :=
    @InvolutionLattice.inv_top Bool D.toBoundedInvolutionLattice
  cases hb : b <;> cases ht : t <;> cases hcv : c <;> simp_all⟩

namespace KleeneThreeChain

/-- Unary operation `dhPrime` on `KleeneThreeChain` ($\bot \mapsto \top$, $m \mapsto \top$,
$\top \mapsto m$), matching the Vakarelov twist construction $\mathbf{V}_k(\mathbf{2})$. -/
@[expose]
def dhPrime : KleeneThreeChain → KleeneThreeChain
  | .bot => .top
  | .mid => .top
  | .top => .mid

/-- Evaluation of `KleeneThreeChain.dhPrime` on `KleeneThreeChain.bot`. -/
@[simp, grind =]
lemma dhPrime_bot : dhPrime .bot = .top :=
  rfl

/-- Evaluation of `KleeneThreeChain.dhPrime` on `KleeneThreeChain.mid`. -/
@[simp, grind =]
lemma dhPrime_mid : dhPrime .mid = .top :=
  rfl

/-- Evaluation of `KleeneThreeChain.dhPrime` on `KleeneThreeChain.top`. -/
@[simp, grind =]
lemma dhPrime_top : dhPrime .top = .mid :=
  rfl

/-- `KleeneThreeChain` is a `DuallyHemimorphicSemiNelson` algebra sharing
`NelsonAlgebra.toSemiNelsonAlgebra KleeneThreeChain`. -/
instance instDuallyHemimorphicSemiNelson : DuallyHemimorphicSemiNelson KleeneThreeChain where
  __ := NelsonAlgebra.toSemiNelsonAlgebra KleeneThreeChain
  dhPrime := dhPrime
  dhPrime_inv_top := rfl
  dhPrime_top_sImp_inv_top := rfl
  dhPrime_congr_aux x y := by
    let _ := NelsonAlgebra.toSemiNelsonAlgebra KleeneThreeChain
    rw [SemiNelsonAlgebra.nImp_def]
    cases x <;> cases y <;> rfl
  inv_dhPrime_sImp x := by
    cases x <;> rfl
  inf_sImp_dhPrime_sImp_inv x := by
    cases x <;> rfl
  dhPrime_inf_sImp_sup x y := by
    cases x <;> cases y <;> rfl
  sup_dhPrime_sImp_inf x y := by
    cases x <;> cases y <;> rfl

/-- Evaluation of `DuallyHemimorphicSemiNelson.dhPrime` on `KleeneThreeChain`. -/
theorem dhPrime_eq (x : KleeneThreeChain) :
    DuallyHemimorphicSemiNelson.dhPrime x = dhPrime x :=
  rfl

end KleeneThreeChain

/-- Witness of a nontrivial non-Boolean dually hemimorphic semi-Nelson algebra:
`KleeneThreeChain` carries a `DuallyHemimorphicSemiNelson` structure while admitting no
`BooleanAlgebra` structure. -/
theorem DuallyHemimorphicSemiNelson.exists_nonBoolean :
    ∃ (A : Type) (_ : Nontrivial A) (_ : DuallyHemimorphicSemiNelson A),
      IsEmpty (BooleanAlgebra A) :=
  ⟨KleeneThreeChain, inferInstance, inferInstance,
    _root_.KleeneThreeChain.isEmpty_booleanAlgebra⟩

end PaperLib
