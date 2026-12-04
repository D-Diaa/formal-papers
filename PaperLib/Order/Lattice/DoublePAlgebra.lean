/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Order.Fin.Basic

/-!
# Distributive $p$-Algebras, Double $p$-Algebras, and Katriňák's Theorem

This module develops the algebraic theory of distributive $p$-algebras, dual $p$-algebras,
double $p$-algebras, Varlet regularity, and Katriňák's bi-Heyting structure theorem:

1. **Distributive $p$-algebras (`Order.PAlgebra`) and dual $p$-algebras (`Order.DualPAlgebra`)**:
   - Universal adjunction characterizations $b \le a^* \iff a \wedge b = \bot$ and
     $a^+ \le b \iff a \vee b = \top$, induced structures from `HeytingAlgebra` and
     `CoheytingAlgebra`, triple-complement laws, Glivenko-type double-complement identities
     $(a \wedge b)^{**} = a^{**} \wedge b^{**}$ and $(a \vee b)^{++} = a^{++} \vee b^{++}$, and
     equational bases due to Ribenboim (1949) and Sankappanavar (2008).
2. **Distributive double $p$-algebras (`Order.DoublePAlgebra`) and Varlet regularity
   (`Order.IsRegularDoubleP`)**:
   - Fundamental comparison $x^* \le x^+$, order-dual symmetry swapping ${}^*$ and ${}^+$, and
     the Varlet (1972) and Katriňák (1973) characterization of regularity
     ($x^* = y^* \wedge x^+ = y^+ \implies x = y$) via the inequality
     $x \wedge x^+ \le y \vee y^*$ and the identity
     $(x \wedge x^+) \vee (y \vee y^*) = y \vee y^*$.
   - Finite examples: Boolean algebras and the non-Boolean three-element chain `Fin 3`
     are regular double $p$-algebras, whereas the four-element chain `Fin 4` is a bi-Heyting
     algebra whose underlying double $p$-algebra is not regular.
3. **Dual Heyting implication and Katriňák's theorem (`Order.dualHImp`,
   `Order.le_katrinakTerm_iff`, `Order.DoublePAlgebra.toBiheytingAlgebra`)**:
   - The dual Heyting implication $x \leftarrow y := y \setminus x$ in a co-Heyting algebra, and
     explicit binary terms $\kappa(x, y)$ (`Order.katrinakTerm`) and $\kappa^{\mathrm{d}}(x, y)$
     (`Order.dualKatrinakTerm`) in the signature $(\wedge, \vee, {}^*, {}^+)$ satisfying
     $c \le \kappa(a, b) \iff c \wedge a \le b$ and
     $\kappa^{\mathrm{d}}(a, b) \le c \iff b \le a \vee c$ on every regular double $p$-algebra,
     thereby endowing every regular double $p$-algebra with a unique compatible bi-Heyting algebra
     structure (Katriňák 1973; Balbes and Dwinger 1974).

## Main definitions

- `Order.PAlgebra`, `Order.PAlgebra.ofSankappanavar`, `Order.PAlgebra.ofRibenboim`,
  `Order.HeytingAlgebra.toPAlgebra`: distributive $p$-algebras, equational constructors, and the
  canonical instance from `HeytingAlgebra`.
- `Order.DualPAlgebra`, `Order.DualPAlgebra.ofSankappanavarDual`,
  `Order.CoheytingAlgebra.toDualPAlgebra`: dual $p$-algebras, dual equational constructor, and the
  canonical instance from `CoheytingAlgebra`.
- `Order.DoublePAlgebra`, `Order.DoublePAlgebra.toDualPAlgebra`,
  `Order.BiheytingAlgebra.toDoublePAlgebra`, `Order.DoublePAlgebra.instOrderDual`,
  `Order.IsRegularDoubleP`: distributive double $p$-algebras, order-dual symmetry, and Varlet
  regularity.
- `Order.dualHImp`, `Order.katrinakTerm`, `Order.dualKatrinakTerm`,
  `Order.DoublePAlgebra.toHeytingAlgebra`, `Order.DoublePAlgebra.toCoheytingAlgebra`,
  `Order.DoublePAlgebra.toBiheytingAlgebra`: dual Heyting implication, Katriňák terms, and
  induced bi-Heyting algebra structures.

## Main results

- `Order.PAlgebra.compl_compl_inf`, `Order.PAlgebra.inf_compl_inf_eq_inf_compl`,
  `Order.PAlgebra.isPAlgebra_iff_sankappanavar`, `Order.PAlgebra.isPAlgebra_iff_ribenboim`:
  Glivenko meet law, Ribenboim absorption, and equational bases for distributive $p$-algebras.
- `Order.DualPAlgebra.hnot_hnot_sup`, `Order.DualPAlgebra.sup_hnot_sup_eq_sup_hnot`,
  `Order.DualPAlgebra.isDualPAlgebra_iff_sankappanavarDual`: dual Glivenko join law, dual
  absorption, and dual equational characterization.
- `Order.DoublePAlgebra.compl_le_hnot`, `Order.isRegularDoubleP_iff_le`,
  `Order.isRegularDoubleP_iff_varlet`, `Order.IsRegularDoubleP.instOrderDual`,
  `Order.IsRegularDoubleP.of_sup_compl_eq_top`, `Order.instIsRegularDoublePFinThree`,
  `Order.exists_fin_three_sup_compl_ne_top`, `Order.not_isRegularDoubleP_fin_four`: Varlet
  regularity equivalences and finite chain witnesses.
- `Order.dualHImp_le_iff`, `Order.dualHImp_top`, `Order.le_katrinakTerm_iff`,
  `Order.dualKatrinakTerm_le_iff`, `Order.katrinakTerm_eq_himp`,
  `Order.dualKatrinakTerm_eq_sdiff`: Katriňák's bi-Heyting characterization and uniqueness.

## References

- P. Ribenboim, *Characterization of the sup-complement in a distributive lattice with last
  element*, Summa Brasil. Math. **2** (1949), 43–49.
- J. Varlet, *A regular variety of type $\langle 2, 2, 1, 1, 0, 0 \rangle$*, Algebra Universalis
  **2** (1972), 218–223.
- T. Katriňák, *The structure of distributive double $p$-algebras. Regularity and congruences*,
  Algebra Universalis **3** (1973), 238–246.
- R. Balbes and Ph. Dwinger, *Distributive Lattices*, University of Missouri Press, 1974.
- [B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*][davey_priestley]
  (2nd ed., 2002), Cambridge University Press, ISBN 0-521-78451-4, MR1902334.
- [G. Grätzer, *General Lattice Theory*][Graetzer2003] (2003), Birkhäuser,
  ISBN 978-3-7643-6996-5, Zbl 1152.06300.
- H. P. Sankappanavar, *Semi-Heyting algebras: An abstraction from Heyting algebras*, Actas del IX
  Congreso Dr. Antonio A. R. Monteiro (2008), 33–66.
- [G. Grätzer, *Lattice Theory: Foundation*][Gratzer2011] (2011), Springer, Basel,
  ISBN 978-3-0348-0018-1, MR2768581.

## Tags

distributive p-algebra, dual p-algebra, double p-algebra, Varlet regularity, Katriňák theorem,
bi-Heyting algebra
-/

public section

namespace Order

section PAlgebra

/-- A **distributive $p$-algebra** is a bounded distributive lattice equipped with a
pseudocomplementation $a \mapsto a^*$ (`ᶜ`) satisfying $b \le a^* \iff a \wedge b = \bot$. -/
class PAlgebra (α : Type*) extends DistribLattice α, BoundedOrder α, Compl α where
  /-- Universal property of the pseudocomplement: $b \le a^* \iff a \wedge b = \bot$. -/
  le_compl_iff (a b : α) : b ≤ aᶜ ↔ a ⊓ b = ⊥

namespace PAlgebra

variable {α : Type*} [PAlgebra α]

/-- In a distributive $p$-algebra, $a \wedge a^* = \bot$. -/
@[simp, grind =]
theorem inf_compl_self (a : α) : a ⊓ aᶜ = ⊥ :=
  (le_compl_iff a aᶜ).mp le_rfl

/-- In a distributive $p$-algebra, $a^* \wedge a = \bot$. -/
@[simp, grind =]
theorem compl_inf_self (a : α) : aᶜ ⊓ a = ⊥ := by
  rw [inf_comm, inf_compl_self]

/-- Pseudocomplementation on a distributive $p$-algebra is order-reversing. -/
theorem compl_antitone : Antitone (fun a : α ↦ aᶜ) := fun a b hab ↦
  (le_compl_iff a bᶜ).mpr (le_bot_iff.mp ((inf_le_inf_right bᶜ hab).trans (inf_compl_self b).le))

/-- Order-reversing monotonicity of pseudocomplementation: $a \le b \implies b^* \le a^*$. -/
theorem compl_le_compl {a b : α} (h : a ≤ b) : bᶜ ≤ aᶜ :=
  compl_antitone h

/-- In a distributive $p$-algebra, $a \le a^{**}$. -/
theorem le_compl_compl (a : α) : a ≤ aᶜᶜ :=
  (le_compl_iff aᶜ a).mpr (compl_inf_self a)

/-- In a distributive $p$-algebra, $a^{***} = a^*$. -/
@[simp, grind =]
theorem compl_compl_compl (a : α) : aᶜᶜᶜ = aᶜ :=
  le_antisymm (compl_antitone (le_compl_compl a)) (le_compl_compl aᶜ)

/-- In a distributive $p$-algebra, $\bot^* = \top$. -/
@[simp, grind =]
theorem compl_bot : (⊥ : α)ᶜ = ⊤ :=
  eq_top_iff.mpr ((le_compl_iff ⊥ ⊤).mpr (bot_inf_eq ⊤))

/-- In a distributive $p$-algebra, $\top^* = \bot$. -/
@[simp, grind =]
theorem compl_top : (⊤ : α)ᶜ = ⊥ :=
  eq_bot_iff.mpr (by simpa [top_inf_eq] using (inf_compl_self (⊤ : α)).le)

/-- In a distributive $p$-algebra, $(a \vee b)^* = a^* \wedge b^*$. -/
@[simp, grind =]
theorem compl_sup (a b : α) : (a ⊔ b)ᶜ = aᶜ ⊓ bᶜ := by
  refine le_antisymm (le_inf (compl_antitone le_sup_left) (compl_antitone le_sup_right)) ?_
  rw [le_compl_iff, inf_sup_right, ← inf_assoc, inf_compl_self, bot_inf_eq,
    inf_left_comm, inf_compl_self, inf_bot_eq, sup_bot_eq]

/-- In a distributive $p$-algebra, $a \wedge b = \bot \iff a^{**} \wedge b = \bot$. -/
theorem inf_eq_bot_iff_compl_compl_inf {a b : α} : a ⊓ b = ⊥ ↔ aᶜᶜ ⊓ b = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ le_bot_iff.mp ((inf_le_inf_right b (le_compl_compl a)).trans h.le)⟩
  have h_a_le_bc : a ≤ bᶜ := (le_compl_iff b a).mpr (by rw [inf_comm, h])
  exact (le_compl_iff aᶜᶜ b).mp (((le_compl_compl b).trans (compl_antitone h_a_le_bc)).trans_eq
    (compl_compl_compl a).symm)

/-- Glivenko's double-complement meet law in a distributive $p$-algebra:
$(a \wedge b)^{**} = a^{**} \wedge b^{**}$. -/
@[simp, grind =]
theorem compl_compl_inf (a b : α) : (a ⊓ b)ᶜᶜ = aᶜᶜ ⊓ bᶜᶜ := by
  refine le_antisymm (le_inf (compl_antitone (compl_antitone inf_le_left))
    (compl_antitone (compl_antitone inf_le_right))) ?_
  rw [le_compl_iff]
  have h_assoc₁ : (a ⊓ b)ᶜ ⊓ (aᶜᶜ ⊓ bᶜᶜ) = aᶜᶜ ⊓ (bᶜᶜ ⊓ (a ⊓ b)ᶜ) := by ac_rfl
  have h_assoc₂ : a ⊓ (bᶜᶜ ⊓ (a ⊓ b)ᶜ) = bᶜᶜ ⊓ (a ⊓ (a ⊓ b)ᶜ) := by ac_rfl
  have h_assoc₃ : b ⊓ (a ⊓ (a ⊓ b)ᶜ) = (a ⊓ b) ⊓ (a ⊓ b)ᶜ := by ac_rfl
  rw [h_assoc₁, ← inf_eq_bot_iff_compl_compl_inf, h_assoc₂,
    ← inf_eq_bot_iff_compl_compl_inf, h_assoc₃, inf_compl_self]

/-- Ribenboim absorption law in a distributive $p$-algebra:
$x \wedge (x \wedge y)^* = x \wedge y^*$. -/
@[simp, grind =]
theorem inf_compl_inf_eq_inf_compl (x y : α) : x ⊓ (x ⊓ y)ᶜ = x ⊓ yᶜ := by
  refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left x (compl_antitone inf_le_right))
  rw [le_compl_iff]
  have h_reassoc : y ⊓ (x ⊓ (x ⊓ y)ᶜ) = (x ⊓ y) ⊓ (x ⊓ y)ᶜ := by ac_rfl
  rw [h_reassoc, inf_compl_self]

/-- Construct a `PAlgebra` from a bounded distributive lattice and a unary operation satisfying
Sankappanavar's equational basis: $(x \vee y)^* = x^* \wedge y^*$,
$(x \wedge y)^{**} = x^{**} \wedge y^{**}$, $x \le x^{**}$, and $x^* \wedge x^{**} = \bot$. -/
@[expose, instance_reducible]
def ofSankappanavar {β : Type*} [DistribLattice β] [BoundedOrder β] [Compl β]
    (hS2 : ∀ x y : β, (x ⊔ y)ᶜ = xᶜ ⊓ yᶜ) (hS3 : ∀ x y : β, (x ⊓ y)ᶜᶜ = xᶜᶜ ⊓ yᶜᶜ)
    (hS4 : ∀ x : β, x ≤ xᶜᶜ) (hS5 : ∀ x : β, xᶜ ⊓ xᶜᶜ = ⊥) : PAlgebra β where
  le_compl_iff a b := by
    -- Step 1: derive antitonicity, boundary values `⊥ᶜᶜ = ⊥`, `⊥ᶜ = ⊤`, and `xᶜᶜᶜ = xᶜ`.
    have hanti : ∀ ⦃u v : β⦄, u ≤ v → vᶜ ≤ uᶜ := fun u v huv ↦ by
      have h_sup : (u ⊔ v)ᶜ = vᶜ := by rw [sup_eq_right.mpr huv]
      rw [hS2] at h_sup
      exact h_sup ▸ inf_le_left
    have hbot : (⊥ : β)ᶜᶜ = ⊥ := by
      rw [← inf_eq_right.mpr (hanti (bot_le : (⊥ : β) ≤ (⊥ : β)ᶜ)), hS5 ⊥]
    have hbot_compl : (⊥ : β)ᶜ = ⊤ := by
      have h_bot_le_topc : (⊥ : β)ᶜᶜ ≤ (⊤ : β)ᶜ := by rw [hbot]; exact bot_le
      have h_triple_bot : (⊥ : β)ᶜᶜᶜ = (⊥ : β)ᶜ := by rw [hbot]
      exact eq_top_iff.mpr (((hS4 ⊤).trans (hanti h_bot_le_topc)).trans_eq h_triple_bot)
    have htriple : ∀ x : β, xᶜᶜᶜ = xᶜ := fun x ↦ le_antisymm (hanti (hS4 x)) (hS4 xᶜ)
    -- Step 2: establish both directions of the pseudocomplement adjunction.
    refine ⟨fun hba ↦ ?_, fun hab ↦ ?_⟩
    · have hbot' : aᶜᶜ ⊓ aᶜ = ⊥ := by rw [inf_comm, hS5 a]
      exact le_bot_iff.mp ((inf_le_inf (hS4 a) hba).trans_eq hbot')
    · have hzero : aᶜᶜ ⊓ bᶜᶜ = ⊥ := by rw [← hS3, hab, hbot]
      have h_ab : (b ⊓ (aᶜ ⊔ aᶜᶜ))ᶜᶜ = bᶜᶜ := by
        rw [hS3, hS2, htriple, inf_comm (aᶜᶜ), hS5 a, hbot_compl, inf_top_eq]
      have h_b_acc : b ⊓ aᶜᶜ = ⊥ := by
        have hzero' : bᶜᶜ ⊓ aᶜᶜ = ⊥ := by rw [inf_comm, hzero]
        exact le_bot_iff.mp ((inf_le_inf_right aᶜᶜ (hS4 b)).trans_eq hzero')
      have h_dist : b ⊓ (aᶜ ⊔ aᶜᶜ) = b ⊓ aᶜ := by rw [inf_sup_left, h_b_acc, sup_bot_eq]
      calc
        b ≤ (b ⊓ aᶜ)ᶜᶜ := by rw [← h_dist, h_ab]; exact hS4 b
        _ = bᶜᶜ ⊓ aᶜ := by rw [hS3 b aᶜ, htriple]
        _ ≤ aᶜ := inf_le_right

/-- Equational characterization of `PAlgebra` via Sankappanavar's four identities on a bounded
distributive lattice. -/
theorem isPAlgebra_iff_sankappanavar {β : Type*} [DistribLattice β] [BoundedOrder β] [Compl β] :
    (∀ a b : β, b ≤ aᶜ ↔ a ⊓ b = ⊥) ↔
      (∀ x y : β, (x ⊔ y)ᶜ = xᶜ ⊓ yᶜ) ∧ (∀ x y : β, (x ⊓ y)ᶜᶜ = xᶜᶜ ⊓ yᶜᶜ) ∧
      (∀ x : β, x ≤ xᶜᶜ) ∧ (∀ x : β, xᶜ ⊓ xᶜᶜ = ⊥) :=
  ⟨fun h ↦ let inst : PAlgebra β := { le_compl_iff := h }
    ⟨@compl_sup β inst, @compl_compl_inf β inst, @le_compl_compl β inst,
      fun x ↦ @inf_compl_self β inst xᶜ⟩,
   fun ⟨h2, h3, h4, h5⟩ ↦ (ofSankappanavar h2 h3 h4 h5).le_compl_iff⟩

/-- Construct a `PAlgebra` from a bounded distributive lattice and a unary operation satisfying
Ribenboim's identities $x \wedge x^* = y \wedge y^*$, $x \wedge (x \wedge y)^* = x \wedge y^*$,
and $x \wedge (x \wedge x^*)^* = x$. -/
@[expose, instance_reducible]
def ofRibenboim {β : Type*} [DistribLattice β] [BoundedOrder β] [Compl β]
    (hR9 : ∀ x y : β, x ⊓ xᶜ = y ⊓ yᶜ) (hR10 : ∀ x y : β, x ⊓ (x ⊓ y)ᶜ = x ⊓ yᶜ)
    (hR11 : ∀ x : β, x ⊓ (x ⊓ xᶜ)ᶜ = x) : PAlgebra β where
  le_compl_iff a b := by
    have hbot_eq : ∀ x : β, x ⊓ xᶜ = ⊥ := fun x ↦ (hR9 x ⊥).trans (bot_inf_eq _)
    have hbot_c : (⊥ : β)ᶜ = ⊤ := by
      have h_top := hR11 ⊤
      rw [hbot_eq ⊤, top_inf_eq] at h_top
      exact h_top
    refine ⟨fun hba ↦ le_bot_iff.mp ((inf_le_inf_left a hba).trans_eq (hbot_eq a)), fun hab ↦ ?_⟩
    have h_absorb : b ⊓ (b ⊓ a)ᶜ = b ⊓ aᶜ := hR10 b a
    rw [inf_comm b a, hab, hbot_c, inf_top_eq] at h_absorb
    exact le_of_eq_of_le h_absorb inf_le_right

/-- Equational characterization of `PAlgebra` via Ribenboim's four identities on a bounded
distributive lattice. -/
theorem isPAlgebra_iff_ribenboim {β : Type*} [DistribLattice β] [BoundedOrder β] [Compl β] :
    (∀ a b : β, b ≤ aᶜ ↔ a ⊓ b = ⊥) ↔
      (∀ x y : β, x ⊓ xᶜ = y ⊓ yᶜ) ∧ (∀ x y : β, x ⊓ (x ⊓ y)ᶜ = x ⊓ yᶜ) ∧
      (∀ x : β, x ⊓ (x ⊓ xᶜ)ᶜ = x) ∧ (∀ x : β, (x ⊓ xᶜ)ᶜᶜ = x ⊓ xᶜ) := by
  refine ⟨fun h ↦ ?_, fun ⟨hR9, hR10, hR11, _⟩ ↦ (ofRibenboim hR9 hR10 hR11).le_compl_iff⟩
  let inst : PAlgebra β := { le_compl_iff := h }
  refine ⟨fun x y ↦ ?_, @inf_compl_inf_eq_inf_compl β inst, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [@inf_compl_self β inst x, @inf_compl_self β inst y]
  · rw [@inf_compl_self β inst x, @compl_bot β inst, inf_top_eq]
  · rw [@inf_compl_self β inst x, @compl_bot β inst, @compl_top β inst]

end PAlgebra

/-- Every `HeytingAlgebra` is a distributive $p$-algebra with its canonical pseudocomplement
`ᶜ`. -/
instance HeytingAlgebra.toPAlgebra {α : Type*} [HeytingAlgebra α] : PAlgebra α where
  le_compl_iff _ _ := le_compl_iff_disjoint_left.trans disjoint_iff

end PAlgebra

section DualPAlgebra

/-- A **dual $p$-algebra** is a bounded distributive lattice equipped with a dual
pseudocomplementation $a \mapsto a^+$ (`￢`) satisfying $a^+ \le b \iff a \vee b = \top$. -/
class DualPAlgebra (α : Type*) extends DistribLattice α, BoundedOrder α, HNot α where
  /-- Universal property of the dual pseudocomplement: $a^+ \le b \iff a \vee b = \top$. -/
  hnot_le_iff (a b : α) : ￢a ≤ b ↔ a ⊔ b = ⊤

namespace DualPAlgebra

variable {α : Type*} [DualPAlgebra α]

/-- In a dual $p$-algebra, $a \vee a^+ = \top$. -/
@[simp, grind =]
theorem sup_hnot_self (a : α) : a ⊔ ￢a = ⊤ :=
  (hnot_le_iff a (￢a)).mp le_rfl

/-- In a dual $p$-algebra, $a^+ \vee a = \top$. -/
@[simp, grind =]
theorem hnot_sup_self (a : α) : ￢a ⊔ a = ⊤ := by
  rw [sup_comm, sup_hnot_self]

/-- Dual pseudocomplementation on a dual $p$-algebra is order-reversing. -/
theorem hnot_antitone : Antitone (fun a : α ↦ ￢a) := fun a b hab ↦
  (hnot_le_iff b (￢a)).mpr
    (top_le_iff.mp ((sup_hnot_self a).ge.trans (sup_le_sup_right hab (￢a))))

/-- Order-reversing monotonicity of dual pseudocomplementation: $a \le b \implies b^+ \le a^+$. -/
theorem hnot_le_hnot {a b : α} (h : a ≤ b) : ￢b ≤ ￢a :=
  hnot_antitone h

/-- In a dual $p$-algebra, $a^{++} \le a$. -/
theorem hnot_hnot_le (a : α) : ￢￢a ≤ a :=
  (hnot_le_iff (￢a) a).mpr (hnot_sup_self a)

/-- In a dual $p$-algebra, $a^{+++} = a^+$. -/
@[simp, grind =]
theorem hnot_hnot_hnot (a : α) : ￢￢￢a = ￢a :=
  le_antisymm (hnot_hnot_le (￢a)) (hnot_antitone (hnot_hnot_le a))

/-- In a dual $p$-algebra, $\top^+ = \bot$. -/
@[simp, grind =]
theorem hnot_top : ￢(⊤ : α) = ⊥ :=
  eq_bot_iff.mpr ((hnot_le_iff ⊤ ⊥).mpr (top_sup_eq ⊥))

/-- In a dual $p$-algebra, $\bot^+ = \top$. -/
@[simp, grind =]
theorem hnot_bot : ￢(⊥ : α) = ⊤ :=
  eq_top_iff.mpr (by simpa [bot_sup_eq] using (sup_hnot_self (⊥ : α)).ge)

/-- In a dual $p$-algebra, $(a \wedge b)^+ = a^+ \vee b^+$. -/
@[simp, grind =]
theorem hnot_inf (a b : α) : ￢(a ⊓ b) = ￢a ⊔ ￢b := by
  refine le_antisymm ?_ (sup_le (hnot_antitone inf_le_left) (hnot_antitone inf_le_right))
  rw [hnot_le_iff, sup_inf_right, ← sup_assoc, sup_hnot_self, top_sup_eq,
    sup_left_comm, sup_hnot_self, sup_top_eq, inf_top_eq]

/-- In a dual $p$-algebra, $a \vee b = \top \iff a^{++} \vee b = \top$. -/
theorem sup_eq_top_iff_hnot_hnot_sup {a b : α} : a ⊔ b = ⊤ ↔ ￢￢a ⊔ b = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ top_le_iff.mp (h.ge.trans (sup_le_sup_right (hnot_hnot_le a) b))⟩
  have h_bn_le_a : ￢b ≤ a := (hnot_le_iff b a).mpr (by rw [sup_comm, h])
  have h_ap_le_b : ￢￢￢a ≤ b := by
    rw [hnot_hnot_hnot]
    exact (hnot_antitone h_bn_le_a).trans (hnot_hnot_le b)
  exact (hnot_le_iff (￢￢a) b).mp h_ap_le_b

/-- Dual Glivenko join law in a dual $p$-algebra: $(a \vee b)^{++} = a^{++} \vee b^{++}$. -/
@[simp, grind =]
theorem hnot_hnot_sup (a b : α) : ￢￢(a ⊔ b) = ￢￢a ⊔ ￢￢b := by
  refine le_antisymm ?_ (sup_le (hnot_antitone (hnot_antitone le_sup_left))
    (hnot_antitone (hnot_antitone le_sup_right)))
  rw [hnot_le_iff]
  have h_assoc₁ : ￢(a ⊔ b) ⊔ (￢￢a ⊔ ￢￢b) = ￢￢a ⊔ (￢￢b ⊔ ￢(a ⊔ b)) := by ac_rfl
  have h_assoc₂ : a ⊔ (￢￢b ⊔ ￢(a ⊔ b)) = ￢￢b ⊔ (a ⊔ ￢(a ⊔ b)) := by ac_rfl
  have h_assoc₃ : b ⊔ (a ⊔ ￢(a ⊔ b)) = (a ⊔ b) ⊔ ￢(a ⊔ b) := by ac_rfl
  rw [h_assoc₁, ← sup_eq_top_iff_hnot_hnot_sup, h_assoc₂,
    ← sup_eq_top_iff_hnot_hnot_sup, h_assoc₃, sup_hnot_self]

/-- Dual Ribenboim absorption law in a dual $p$-algebra:
$x \vee (x \vee y)^+ = x \vee y^+$. -/
@[simp, grind =]
theorem sup_hnot_sup_eq_sup_hnot (x y : α) : x ⊔ ￢(x ⊔ y) = x ⊔ ￢y := by
  refine le_antisymm (sup_le_sup_left (hnot_antitone le_sup_right) x) (sup_le le_sup_left ?_)
  rw [hnot_le_iff]
  have h_reassoc : y ⊔ (x ⊔ ￢(x ⊔ y)) = (x ⊔ y) ⊔ ￢(x ⊔ y) := by ac_rfl
  rw [h_reassoc, sup_hnot_self]

/-- Construct a `DualPAlgebra` from a bounded distributive lattice and a unary operation
satisfying the dual of Sankappanavar's equational basis: $(x \wedge y)^+ = x^+ \vee y^+$,
$(x \vee y)^{++} = x^{++} \vee y^{++}$, $x^{++} \le x$, and $x^+ \vee x^{++} = \top$. -/
@[expose, instance_reducible]
def ofSankappanavarDual {β : Type*} [DistribLattice β] [BoundedOrder β] [HNot β]
    (hS2 : ∀ x y : β, ￢(x ⊓ y) = ￢x ⊔ ￢y) (hS3 : ∀ x y : β, ￢￢(x ⊔ y) = ￢￢x ⊔ ￢￢y)
    (hS4 : ∀ x : β, ￢￢x ≤ x) (hS5 : ∀ x : β, ￢x ⊔ ￢￢x = ⊤) : DualPAlgebra β where
  hnot_le_iff a b := by
    let instCompl : Compl βᵒᵈ := ⟨fun x ↦ OrderDual.toDual (￢OrderDual.ofDual x)⟩
    let instP : PAlgebra βᵒᵈ := @PAlgebra.ofSankappanavar βᵒᵈ _ _ instCompl
      (fun x y ↦ congrArg OrderDual.toDual (hS2 (OrderDual.ofDual x) (OrderDual.ofDual y)))
      (fun x y ↦ congrArg OrderDual.toDual (hS3 (OrderDual.ofDual x) (OrderDual.ofDual y)))
      (fun x ↦ hS4 (OrderDual.ofDual x))
      (fun x ↦ congrArg OrderDual.toDual (hS5 (OrderDual.ofDual x)))
    exact @PAlgebra.le_compl_iff βᵒᵈ instP (OrderDual.toDual a) (OrderDual.toDual b)

/-- Equational characterization of `DualPAlgebra` via the dual of Sankappanavar's four identities
on a bounded distributive lattice. -/
theorem isDualPAlgebra_iff_sankappanavarDual {β : Type*} [DistribLattice β] [BoundedOrder β]
    [HNot β] :
    (∀ a b : β, ￢a ≤ b ↔ a ⊔ b = ⊤) ↔
      (∀ x y : β, ￢(x ⊓ y) = ￢x ⊔ ￢y) ∧ (∀ x y : β, ￢￢(x ⊔ y) = ￢￢x ⊔ ￢￢y) ∧
      (∀ x : β, ￢￢x ≤ x) ∧ (∀ x : β, ￢x ⊔ ￢￢x = ⊤) :=
  ⟨fun h ↦ let inst : DualPAlgebra β := { hnot_le_iff := h }
    ⟨@hnot_inf β inst, @hnot_hnot_sup β inst, @hnot_hnot_le β inst,
      fun x ↦ @sup_hnot_self β inst (￢x)⟩,
   fun ⟨h2, h3, h4, h5⟩ ↦ (ofSankappanavarDual h2 h3 h4 h5).hnot_le_iff⟩

end DualPAlgebra

/-- Every `CoheytingAlgebra` is a dual $p$-algebra with its canonical dual pseudocomplement
`￢`. -/
instance CoheytingAlgebra.toDualPAlgebra {α : Type*} [CoheytingAlgebra α] : DualPAlgebra α where
  hnot_le_iff _ _ := hnot_le_iff_codisjoint_right.trans codisjoint_iff

end DualPAlgebra

section DoublePAlgebra

/-- A **distributive double $p$-algebra** is a bounded distributive lattice equipped with both a
pseudocomplementation $a \mapsto a^*$ (`ᶜ`) and a dual pseudocomplementation
$a \mapsto a^+$ (`￢`). It extends `PAlgebra` and `HNot` directly to avoid a
`DistribLattice`/`BoundedOrder` diamond. -/
class DoublePAlgebra (α : Type*) extends PAlgebra α, HNot α where
  /-- Universal property of the dual pseudocomplement: $a^+ \le b \iff a \vee b = \top$. -/
  hnot_le_iff (a b : α) : ￢a ≤ b ↔ a ⊔ b = ⊤

namespace DoublePAlgebra

/-- Every `DoublePAlgebra` is a `DualPAlgebra`. -/
instance toDualPAlgebra {α : Type*} [DoublePAlgebra α] : DualPAlgebra α where
  hnot_le_iff := DoublePAlgebra.hnot_le_iff

/-- In any distributive double $p$-algebra, $x^* \le x^+$. -/
theorem compl_le_hnot {α : Type*} [DoublePAlgebra α] (x : α) : xᶜ ≤ ￢x := by
  have h : xᶜ ≤ xᶜ ⊓ (x ⊔ ￢x) := by rw [DualPAlgebra.sup_hnot_self, inf_top_eq]
  rw [inf_sup_left, PAlgebra.compl_inf_self, bot_sup_eq] at h
  exact h.trans inf_le_right

end DoublePAlgebra

/-- Every `BiheytingAlgebra` is a distributive double $p$-algebra. -/
instance BiheytingAlgebra.toDoublePAlgebra {α : Type*} [BiheytingAlgebra α] :
    DoublePAlgebra α where
  __ := HeytingAlgebra.toPAlgebra
  hnot_le_iff _ _ := hnot_le_iff_codisjoint_right.trans codisjoint_iff

/-- A double $p$-algebra is **regular** (Varlet 1972) if elements are uniquely determined by their
pseudocomplement and dual pseudocomplement: $x^* = y^* \wedge x^+ = y^+ \implies x = y$. -/
class IsRegularDoubleP (α : Type*) [DoublePAlgebra α] : Prop where
  /-- Regularity quasi-identity: $x^* = y^* \wedge x^+ = y^+ \implies x = y$. -/
  regular_eq : ∀ ⦃x y : α⦄, xᶜ = yᶜ → ￢x = ￢y → x = y

private lemma regular_le_of_eq {α : Type*} [DoublePAlgebra α]
    (hle : ∀ x y : α, x ⊓ ￢x ≤ y ⊔ yᶜ) {x y : α} (hc : xᶜ = yᶜ) (hn : ￢x = ￢y) : x ≤ y := by
  have h_inf_le_sup : x ⊓ ￢y ≤ y ⊔ yᶜ := by rw [← hn]; exact hle x y
  have h_inf_yc : x ⊓ yᶜ = ⊥ := by rw [← hc, PAlgebra.inf_compl_self]
  have h_inf_hn_le_y : x ⊓ ￢y ≤ y := by
    calc
      x ⊓ ￢y ≤ (x ⊓ ￢y) ⊓ (y ⊔ yᶜ) := le_inf le_rfl h_inf_le_sup
      _ = ((x ⊓ ￢y) ⊓ y) ⊔ ((x ⊓ yᶜ) ⊓ ￢y) := by rw [inf_sup_left, inf_right_comm x (￢y) yᶜ]
      _ = (x ⊓ ￢y) ⊓ y := by rw [h_inf_yc, bot_inf_eq, sup_bot_eq]
      _ ≤ y := inf_le_right
  calc
    x = x ⊓ (y ⊔ ￢y) := by rw [DualPAlgebra.sup_hnot_self, inf_top_eq]
    _ = (x ⊓ y) ⊔ (x ⊓ ￢y) := inf_sup_left x y (￢y)
    _ ≤ y := sup_le inf_le_right h_inf_hn_le_y

/-- Characterization of regular double $p$-algebras via the inequality
$x \wedge x^+ \le y \vee y^*$ (Varlet 1972; Katriňák 1973). -/
theorem isRegularDoubleP_iff_le (α : Type*) [DoublePAlgebra α] :
    IsRegularDoubleP α ↔ ∀ x y : α, x ⊓ ￢x ≤ y ⊔ yᶜ := by
  constructor
  · intro hreg x y
    let a : α := x ⊓ ￢x
    let b : α := y ⊔ yᶜ
    have h_compl_eq : (a ⊓ b)ᶜ = aᶜ := by
      refine le_antisymm ?_ (PAlgebra.compl_antitone inf_le_left)
      rw [PAlgebra.le_compl_iff]
      have hb : bᶜ = ⊥ := by rw [PAlgebra.compl_sup, PAlgebra.inf_compl_self]
      have h_inf : b ⊓ (a ⊓ (a ⊓ b)ᶜ) = ⊥ := by
        have h_eq : b ⊓ (a ⊓ (a ⊓ b)ᶜ) = (a ⊓ b) ⊓ (a ⊓ b)ᶜ := by ac_rfl
        rw [h_eq, PAlgebra.inf_compl_self]
      have h_le_bc : a ⊓ (a ⊓ b)ᶜ ≤ bᶜ := (PAlgebra.le_compl_iff b _).mpr h_inf
      rw [hb] at h_le_bc
      exact le_bot_iff.mp h_le_bc
    have h_hnot_eq : ￢(a ⊓ b) = ￢a := by
      have ha : ￢a = ⊤ := by rw [DualPAlgebra.hnot_inf, DualPAlgebra.sup_hnot_self]
      rw [DualPAlgebra.hnot_inf, ha, top_sup_eq]
    exact inf_eq_left.mp (hreg.regular_eq h_compl_eq h_hnot_eq)
  · exact fun hle ↦ ⟨fun _ _ hc hn ↦ le_antisymm (regular_le_of_eq hle hc hn)
      (regular_le_of_eq hle hc.symm hn.symm)⟩

/-- Equational characterization of regular double $p$-algebras (Varlet 1972; Katriňák 1973):
$(x \wedge x^+) \vee (y \vee y^*) = y \vee y^*$. -/
theorem isRegularDoubleP_iff_varlet (α : Type*) [DoublePAlgebra α] :
    IsRegularDoubleP α ↔ ∀ x y : α, (x ⊓ ￢x) ⊔ (y ⊔ yᶜ) = y ⊔ yᶜ := by
  rw [isRegularDoubleP_iff_le]
  exact forall₂_congr fun _ _ ↦ sup_eq_right.symm

/-- Regularity inequality $x \wedge x^+ \le y \vee y^*$ in a regular double $p$-algebra. -/
theorem IsRegularDoubleP.inf_hnot_le_sup_compl {α : Type*} [DoublePAlgebra α]
    [IsRegularDoubleP α] (x y : α) : x ⊓ ￢x ≤ y ⊔ yᶜ :=
  (isRegularDoubleP_iff_le α).mp inferInstance x y

/-- Varlet regularity identity $(x \wedge x^+) \vee (y \vee y^*) = y \vee y^*$ in a regular double
$p$-algebra. -/
@[simp, grind =]
theorem IsRegularDoubleP.varlet_eq {α : Type*} [DoublePAlgebra α] [IsRegularDoubleP α]
    (x y : α) : (x ⊓ ￢x) ⊔ (y ⊔ yᶜ) = y ⊔ yᶜ :=
  (isRegularDoubleP_iff_varlet α).mp inferInstance x y

end DoublePAlgebra

section DualHImp

/-- The **dual Heyting implication** $x \leftarrow y := y \setminus x$ in a co-Heyting algebra,
satisfying $x \leftarrow y \le z \iff y \le x \vee z$ and $x \leftarrow \top = x^+$. -/
abbrev dualHImp {α : Type*} [SDiff α] (x y : α) : α := y \ x

/-- Adjunction law for `Order.dualHImp`: $x \leftarrow y \le z \iff y \le x \vee z$. -/
theorem dualHImp_le_iff {α : Type*} [GeneralizedCoheytingAlgebra α] {x y z : α} :
    dualHImp x y ≤ z ↔ y ≤ x ⊔ z :=
  sdiff_le_iff

/-- In a `CoheytingAlgebra`, $x \leftarrow \top = x^+$. -/
theorem dualHImp_top {α : Type*} [CoheytingAlgebra α] (x : α) : dualHImp x ⊤ = ￢x :=
  top_sdiff' x

end DualHImp

section KatrinakTheorem

/-- Katriňák's (1973) binary implication term on a distributive double $p$-algebra:
$\kappa(x, y) := (x^* \vee y^{**})^{**} \wedge ((x \vee x^*)^+ \vee x^* \vee y \vee y^*)$. -/
@[expose]
def katrinakTerm {α : Type*} [DoublePAlgebra α] (x y : α) : α :=
  (xᶜ ⊔ yᶜᶜ)ᶜᶜ ⊓ (￢(x ⊔ xᶜ) ⊔ xᶜ ⊔ y ⊔ yᶜ)

/-- Unapplied definitional equality for `Order.katrinakTerm`. -/
theorem katrinakTerm_def {α : Type*} [DoublePAlgebra α] :
    katrinakTerm (α := α) = fun x y ↦ (xᶜ ⊔ yᶜᶜ)ᶜᶜ ⊓ (￢(x ⊔ xᶜ) ⊔ xᶜ ⊔ y ⊔ yᶜ) :=
  rfl

/-- Pointwise formula for `Order.katrinakTerm`. -/
@[grind =]
theorem katrinakTerm_eq {α : Type*} [DoublePAlgebra α] (x y : α) :
    katrinakTerm x y = (xᶜ ⊔ yᶜᶜ)ᶜᶜ ⊓ (￢(x ⊔ xᶜ) ⊔ xᶜ ⊔ y ⊔ yᶜ) :=
  rfl

/-- In any distributive double $p$-algebra, $\kappa(x, \bot) = x^*$. -/
@[simp, grind =]
theorem katrinakTerm_bot {α : Type*} [DoublePAlgebra α] (x : α) : katrinakTerm x ⊥ = xᶜ := by
  rw [katrinakTerm_eq, PAlgebra.compl_bot, PAlgebra.compl_top, sup_bot_eq,
    PAlgebra.compl_compl_compl, sup_top_eq, inf_top_eq]

/-- The dual Katriňák binary term on a distributive double $p$-algebra (the exact order dual of
`Order.katrinakTerm`):
$\kappa^{\mathrm{d}}(x, y) :=
  (x^+ \wedge y^{++})^{++} \vee ((x \wedge x^+)^* \wedge x^+ \wedge y \wedge y^+)$. -/
@[expose]
def dualKatrinakTerm {α : Type*} [DoublePAlgebra α] (x y : α) : α :=
  ￢￢(￢x ⊓ ￢￢y) ⊔ ((x ⊓ ￢x)ᶜ ⊓ ￢x ⊓ y ⊓ ￢y)

/-- Unapplied definitional equality for `Order.dualKatrinakTerm`. -/
theorem dualKatrinakTerm_def {α : Type*} [DoublePAlgebra α] :
    dualKatrinakTerm (α := α) = fun x y ↦ ￢￢(￢x ⊓ ￢￢y) ⊔ ((x ⊓ ￢x)ᶜ ⊓ ￢x ⊓ y ⊓ ￢y) :=
  rfl

/-- Pointwise formula for `Order.dualKatrinakTerm`. -/
@[grind =]
theorem dualKatrinakTerm_eq {α : Type*} [DoublePAlgebra α] (x y : α) :
    dualKatrinakTerm x y = ￢￢(￢x ⊓ ￢￢y) ⊔ ((x ⊓ ￢x)ᶜ ⊓ ￢x ⊓ y ⊓ ￢y) :=
  rfl

/-- In any distributive double $p$-algebra, $\kappa^{\mathrm{d}}(x, \top) = x^+$. -/
@[simp, grind =]
theorem dualKatrinakTerm_top {α : Type*} [DoublePAlgebra α] (x : α) :
    dualKatrinakTerm x ⊤ = ￢x := by
  rw [dualKatrinakTerm_eq, DualPAlgebra.hnot_top, DualPAlgebra.hnot_bot, inf_top_eq,
    DualPAlgebra.hnot_hnot_hnot, inf_bot_eq, sup_bot_eq]

section OrderDualBridge

open OrderDual

/-- On the order dual `αᵒᵈ` of a `DoublePAlgebra α`, swapping `ᶜ` and `￢` yields a
`DoublePAlgebra αᵒᵈ`. -/
@[expose, instance_reducible]
def DoublePAlgebra.instOrderDual {α : Type*} [DoublePAlgebra α] : DoublePAlgebra αᵒᵈ where
  compl x := toDual (￢ofDual x)
  hnot x := toDual (ofDual x)ᶜ
  le_compl_iff a b := by
    change toDual (ofDual b) ≤ toDual (￢ofDual a) ↔ toDual (ofDual a ⊔ ofDual b) = toDual ⊤
    rw [toDual_le_toDual, toDual.injective.eq_iff]
    exact DoublePAlgebra.hnot_le_iff _ _
  hnot_le_iff a b := by
    change toDual (ofDual a)ᶜ ≤ toDual (ofDual b) ↔ toDual (ofDual a ⊓ ofDual b) = toDual ⊥
    rw [toDual_le_toDual, toDual.injective.eq_iff]
    exact PAlgebra.le_compl_iff _ _

/-- Order-dual preservation of `IsRegularDoubleP` on `αᵒᵈ`. -/
theorem IsRegularDoubleP.instOrderDual {α : Type*} [DoublePAlgebra α] [IsRegularDoubleP α] :
    @IsRegularDoubleP αᵒᵈ DoublePAlgebra.instOrderDual := by
  refine @IsRegularDoubleP.mk αᵒᵈ DoublePAlgebra.instOrderDual (fun x y hc hn ↦ ?_)
  exact ofDual.injective
    (IsRegularDoubleP.regular_eq (toDual.injective hn) (toDual.injective hc))

/-- On `αᵒᵈ` equipped with `DoublePAlgebra.instOrderDual`, `katrinakTerm` coincides with the dual
image of `dualKatrinakTerm`. -/
theorem katrinakTerm_orderDual {α : Type*} [DoublePAlgebra α] (x y : αᵒᵈ) :
    @katrinakTerm αᵒᵈ DoublePAlgebra.instOrderDual x y =
      toDual (dualKatrinakTerm (ofDual x) (ofDual y)) :=
  rfl

end OrderDualBridge

private lemma compl_compl_sup_compl_eq {α : Type*} [PAlgebra α] (a b : α) :
    (aᶜ ⊔ bᶜᶜ)ᶜᶜ = (aᶜᶜ ⊓ bᶜ)ᶜ := by
  rw [PAlgebra.compl_sup, PAlgebra.compl_compl_compl]

/-- **Katriňák's theorem (1973)**: in any regular distributive double $p$-algebra, the Katriňák
term $\kappa(a, b)$ is the relative pseudocomplement of $a$ with respect to $b$, satisfying
$c \le \kappa(a, b) \iff c \wedge a \le b$. -/
theorem le_katrinakTerm_iff {α : Type*} [DoublePAlgebra α] [IsRegularDoubleP α] {a b c : α} :
    c ≤ katrinakTerm a b ↔ c ⊓ a ≤ b := by
  rw [katrinakTerm_eq, compl_compl_sup_compl_eq, le_inf_iff, PAlgebra.le_compl_iff]
  refine ⟨fun ⟨hc1, hc2⟩ ↦ ?_, fun hcab ↦ ⟨?_, ?_⟩⟩
  · -- Step 1 (`→`): decompose `c ⊓ a` along `￢(a ⊔ aᶜ) ⊔ aᶜ ⊔ b ⊔ bᶜ` and bound via regularity.
    have h_abc : bᶜ ⊓ (c ⊓ a) = ⊥ := by
      refine le_bot_iff.mp ((inf_le_inf_left bᶜ (inf_le_inf_left c
        (PAlgebra.le_compl_compl a))).trans ?_)
      have heq : bᶜ ⊓ (c ⊓ aᶜᶜ) = (aᶜᶜ ⊓ bᶜ) ⊓ c := by ac_rfl
      rw [heq, hc1]
    have h_le_bcc : c ⊓ a ≤ bᶜᶜ := (PAlgebra.le_compl_iff bᶜ (c ⊓ a)).mpr h_abc
    have h_inf_bc : (c ⊓ a) ⊓ bᶜ = ⊥ := by rw [inf_comm, h_abc]
    have h_dist : c ⊓ a = ((c ⊓ a) ⊓ ￢(a ⊔ aᶜ)) ⊔ ((c ⊓ a) ⊓ aᶜ) ⊔
        ((c ⊓ a) ⊓ b) ⊔ ((c ⊓ a) ⊓ bᶜ) := by
      have hle : c ⊓ a ≤ ￢(a ⊔ aᶜ) ⊔ aᶜ ⊔ b ⊔ bᶜ := inf_le_left.trans hc2
      conv_lhs => rw [← inf_eq_left.mpr hle]
      rw [inf_sup_left, inf_sup_left, inf_sup_left]
    rw [h_dist]
    refine sup_le (sup_le (sup_le ?_ ?_) inf_le_right) (h_inf_bc.trans_le bot_le)
    · have hreg : (c ⊓ a) ⊓ ￢(a ⊔ aᶜ) ≤ b ⊔ bᶜ := by
        calc
          (c ⊓ a) ⊓ ￢(a ⊔ aᶜ) ≤ a ⊓ ￢(a ⊔ aᶜ) := inf_le_inf_right _ inf_le_right
          _ ≤ (a ⊔ aᶜ) ⊓ ￢(a ⊔ aᶜ) := inf_le_inf_right _ le_sup_left
          _ ≤ b ⊔ bᶜ := IsRegularDoubleP.inf_hnot_le_sup_compl (a ⊔ aᶜ) b
      calc
        (c ⊓ a) ⊓ ￢(a ⊔ aᶜ) ≤ bᶜᶜ ⊓ (b ⊔ bᶜ) := le_inf (inf_le_left.trans h_le_bcc) hreg
        _ = (bᶜᶜ ⊓ b) ⊔ (bᶜᶜ ⊓ bᶜ) := inf_sup_left bᶜᶜ b bᶜ
        _ = b := by
          rw [PAlgebra.compl_inf_self bᶜ, sup_bot_eq,
            inf_eq_right.mpr (PAlgebra.le_compl_compl b)]
    · have haa : (c ⊓ a) ⊓ aᶜ = ⊥ := by rw [inf_assoc, PAlgebra.inf_compl_self, inf_bot_eq]
      exact haa.trans_le bot_le
  · -- Step 2 (`←`, first conjunct): deduce `(aᶜᶜ ⊓ bᶜ) ⊓ c = ⊥` via the Glivenko meet identity.
    have hacb : a ⊓ (c ⊓ bᶜ) = ⊥ := by
      have heq : a ⊓ (c ⊓ bᶜ) = (c ⊓ a) ⊓ bᶜ := by ac_rfl
      rw [heq]
      exact le_bot_iff.mp ((inf_le_inf_right bᶜ hcab).trans_eq (PAlgebra.inf_compl_self b))
    have haccb : aᶜᶜ ⊓ (c ⊓ bᶜ) = ⊥ := PAlgebra.inf_eq_bot_iff_compl_compl_inf.mp hacb
    have heq : (aᶜᶜ ⊓ bᶜ) ⊓ c = aᶜᶜ ⊓ (c ⊓ bᶜ) := by ac_rfl
    rw [heq, haccb]
  · -- Step 3 (`←`, second conjunct): split `c` across `(a ⊔ aᶜ) ⊔ ￢(a ⊔ aᶜ) = ⊤`.
    calc
      c = c ⊓ ((a ⊔ aᶜ) ⊔ ￢(a ⊔ aᶜ)) := by rw [DualPAlgebra.sup_hnot_self, inf_top_eq]
      _ = (c ⊓ a) ⊔ (c ⊓ aᶜ) ⊔ (c ⊓ ￢(a ⊔ aᶜ)) := by rw [inf_sup_left, inf_sup_left]
      _ ≤ ￢(a ⊔ aᶜ) ⊔ aᶜ ⊔ b ⊔ bᶜ := by
        refine sup_le (sup_le ?_ ?_) ?_
        · exact hcab.trans (le_sup_right.trans le_sup_left)
        · exact inf_le_right.trans ((le_sup_right.trans le_sup_left).trans le_sup_left)
        · exact inf_le_right.trans ((le_sup_left.trans le_sup_left).trans le_sup_left)

/-- Dual Katriňák theorem: in any regular distributive double $p$-algebra, the dual Katriňák term
$\kappa^{\mathrm{d}}(a, b)$ satisfies $\kappa^{\mathrm{d}}(a, b) \le c \iff b \le a \vee c$. -/
theorem dualKatrinakTerm_le_iff {α : Type*} [DoublePAlgebra α] [IsRegularDoubleP α] {a b c : α} :
    dualKatrinakTerm a b ≤ c ↔ b ≤ a ⊔ c := by
  have h := @le_katrinakTerm_iff αᵒᵈ DoublePAlgebra.instOrderDual
    IsRegularDoubleP.instOrderDual (OrderDual.toDual a) (OrderDual.toDual b)
    (OrderDual.toDual c)
  rw [katrinakTerm_orderDual] at h
  exact h.trans (by
    change b ≤ c ⊔ a ↔ b ≤ a ⊔ c
    rw [sup_comm])

/-- Every regular distributive double $p$-algebra is a `HeytingAlgebra` with relative
pseudocomplement `katrinakTerm` and original pseudocomplement `ᶜ` (Katriňák 1973). -/
@[expose, instance_reducible]
def DoublePAlgebra.toHeytingAlgebra {α : Type*} [DoublePAlgebra α] [IsRegularDoubleP α] :
    HeytingAlgebra α where
  himp := katrinakTerm
  compl := (·ᶜ)
  le_himp_iff _ _ _ := le_katrinakTerm_iff
  himp_bot := katrinakTerm_bot

/-- Every regular distributive double $p$-algebra is a `CoheytingAlgebra` with co-Heyting
difference `fun b a ↦ dualKatrinakTerm a b` and original dual pseudocomplement `￢`
(Katriňák 1973). -/
@[expose, instance_reducible]
def DoublePAlgebra.toCoheytingAlgebra {α : Type*} [DoublePAlgebra α] [IsRegularDoubleP α] :
    CoheytingAlgebra α where
  sdiff b a := dualKatrinakTerm a b
  hnot := (￢·)
  sdiff_le_iff _ _ _ := dualKatrinakTerm_le_iff
  top_sdiff := dualKatrinakTerm_top

/-- Every regular distributive double $p$-algebra carries a canonical `BiheytingAlgebra` structure
whose Heyting implication is `katrinakTerm` and whose co-Heyting difference is
`fun b a ↦ dualKatrinakTerm a b` (Katriňák 1973). -/
@[expose, instance_reducible]
def DoublePAlgebra.toBiheytingAlgebra {α : Type*} [DoublePAlgebra α] [IsRegularDoubleP α] :
    BiheytingAlgebra α where
  __ := DoublePAlgebra.toHeytingAlgebra
  __ := DoublePAlgebra.toCoheytingAlgebra

/-- Uniqueness of Heyting implication on a regular bi-Heyting algebra: `katrinakTerm x y = x ⇨ y`
for all $x, y$. -/
theorem katrinakTerm_eq_himp {α : Type*} [BiheytingAlgebra α] [IsRegularDoubleP α] (x y : α) :
    katrinakTerm x y = x ⇨ y :=
  le_antisymm (le_himp_iff.mpr (le_katrinakTerm_iff.mp le_rfl))
    (le_katrinakTerm_iff.mpr himp_inf_le)

/-- Uniqueness of co-Heyting difference on a regular bi-Heyting algebra:
`dualKatrinakTerm x y = y \ x` for all $x, y$. -/
theorem dualKatrinakTerm_eq_sdiff {α : Type*} [BiheytingAlgebra α] [IsRegularDoubleP α]
    (x y : α) : dualKatrinakTerm x y = y \ x :=
  le_antisymm (dualKatrinakTerm_le_iff.mpr le_sup_sdiff)
    (sdiff_le_iff.mpr (dualKatrinakTerm_le_iff.mp le_rfl))

end KatrinakTheorem

section Witnesses

/-- Every Boolean double $p$-algebra (satisfying $x \vee x^* = \top$ for all $x$) is regular. -/
theorem IsRegularDoubleP.of_sup_compl_eq_top {α : Type*} [DoublePAlgebra α]
    (h : ∀ x : α, x ⊔ xᶜ = ⊤) : IsRegularDoubleP α :=
  (isRegularDoubleP_iff_le α).mpr fun _ y ↦ (h y).symm ▸ le_top

private lemma forall_fin_three (P : Fin 3 → Prop)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ x : Fin 3, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

/-- The three-element chain `Fin 3` (with `LinearOrder.toBiheytingAlgebra (Fin 3)`) is a regular
distributive double $p$-algebra. -/
instance instIsRegularDoublePFinThree : IsRegularDoubleP (Fin 3) :=
  (isRegularDoubleP_iff_le (Fin 3)).mpr <|
    forall_fin_three (fun x ↦ ∀ y : Fin 3, x ⊓ ￢x ≤ y ⊔ yᶜ)
      (forall_fin_three _ (by decide) (by decide) (by decide))
      (forall_fin_three _ (by decide) (by decide) (by decide))
      (forall_fin_three _ (by decide) (by decide) (by decide))

/-- The three-element chain `Fin 3` is a non-Boolean regular double $p$-algebra: its middle
element satisfies $1 \vee 1^* \neq \top$. -/
theorem exists_fin_three_sup_compl_ne_top : ∃ x : Fin 3, x ⊔ xᶜ ≠ ⊤ :=
  ⟨1, by decide⟩

/-- The four-element chain `Fin 4` is a `BiheytingAlgebra` whose induced `DoublePAlgebra` fails
Varlet regularity (`1ᶜ = 2ᶜ` and `￢1 = ￢2` while `1 ≠ 2`). -/
theorem not_isRegularDoubleP_fin_four : ¬ IsRegularDoubleP (Fin 4) := fun h ↦
  absurd (@IsRegularDoubleP.regular_eq (Fin 4) _ h 1 2 (by decide) (by decide)) (by decide)

end Witnesses

end Order
