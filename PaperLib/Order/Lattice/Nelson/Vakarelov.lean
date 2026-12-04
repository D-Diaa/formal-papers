/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.Lattice.Nelson.SemiNelson

/-!
# Vakarelov Twist Products, Filter Twists, and Representation Theorems

This module formalizes Vakarelov's twist product `PaperLib.Vakarelov H` ($\mathbf{V}_k(\mathbf{H})$)
over a semi-Heyting algebra `H`, its bounded distributive Kleene lattice and
`PaperLib.SemiNelsonAlgebra` structures `(V1)`–`(V6)`, functoriality (`PaperLib.Vakarelov.mapHom`,
`PaperLib.Vakarelov.mapEquiv`), the Heyting-algebra specialization
(`PaperLib.Vakarelov.toNelsonAlgebraOfIsHeyting`, `PaperLib.HeytingAlgebra.vakarelovNelsonAlgebra`),
filter twist subalgebras `PaperLib.FilterTwist H F` ($\mathbf{N}(\mathbf{H}, F)$) over a Heyting
algebra `H` and order filter `F`, the finite separating witness on
`PaperLib.Vakarelov NonHeytingTwo`, and the quotient and twist representation theorems linking
semi-Heyting and semi-Nelson algebras.

Deliberately, `PaperLib.Vakarelov.toNelsonAlgebraOfIsHeyting` and
`PaperLib.HeytingAlgebra.vakarelovNelsonAlgebra` are marked `@[instance_reducible] def` rather than
global instances so they never create typeclass diamonds with
`PaperLib.SemiNelsonAlgebra.toNelsonAlgebra` on `PaperLib.Vakarelov H`.

## Main declarations

- Vakarelov twist product: `PaperLib.Vakarelov`, `PaperLib.Vakarelov.instDistribLattice`,
  `PaperLib.Vakarelov.instBoundedOrder`, `PaperLib.Vakarelov.instKleeneLattice`,
  `PaperLib.Vakarelov.sImp`, `PaperLib.Vakarelov.instSemiNelsonAlgebra`,
  `PaperLib.Vakarelov.mapHom`, `PaperLib.Vakarelov.mapEquiv`.
- Heyting case and filter twists: `PaperLib.Vakarelov.nImp_eq_sImp_of_isHeyting`,
  `PaperLib.Vakarelov.toNelsonAlgebraOfIsHeyting`,
  `PaperLib.HeytingAlgebra.vakarelovNelsonAlgebra`, `PaperLib.FilterTwist`,
  `PaperLib.FilterTwist.instNelsonAlgebra`, `PaperLib.FilterTwist.toVakarelovHom`,
  `PaperLib.FilterTwist.toVakarelovHom_injective`.
- Separating witness: `PaperLib.Vakarelov.not_nelson_nonHeytingTwo`,
  `PaperLib.Vakarelov.exists_sImp_ne_nImp_nonHeytingTwo`,
  `PaperLib.Vakarelov.isEmpty_nelson_sImp_nonHeytingTwo`.
- Quotient and twist representations: `PaperLib.SemiHeytingAlgebra.toQuotientVakarelovEquiv`,
  `PaperLib.SemiNelsonAlgebra.toVakarelovQuotientHom`,
  `PaperLib.SemiNelsonAlgebra.toVakarelovQuotientHom_le_iff`,
  `PaperLib.SemiNelsonAlgebra.toVakarelovQuotientHom_injective`,
  `PaperLib.SemiNelsonAlgebra.toVakarelovQuotientHom_surjective`,
  `PaperLib.SemiNelsonAlgebra.toVakarelovQuotientEquiv`.

## References

- Dimiter Vakarelov, *Notes on N-lattices and constructive logic with strong negation*,
  Studia Logica, 1977, `doi:10.1007/BF02121118`.
- Andrzej Sendlewski, *Nelson algebras through Heyting ones: I*, Studia Logica, 1990,
  `doi:10.1007/bf00401557`.
- Juan Manuel Cornejo and Ignacio D. Viglizzo, *Semi-Nelson algebras*, Order, 2016,
  `doi:10.1007/s11083-016-9416-x`.
- Juan Manuel Cornejo, Andrés Gallardo, and Ignacio D. Viglizzo, *A categorial equivalence for
  semi-Nelson algebras*, Soft Computing, 2021, `doi:10.1007/s00500-021-06198-y`.
-/

public section

namespace PaperLib

/-! ### Vakarelov twist products of semi-Heyting algebras -/

/-- **Vakarelov's twist product** $V_k(H) = \{(a, b) \in H \times H \mid a \wedge b = \bot\}$
over a semi-Heyting algebra `H`. -/
@[ext]
structure Vakarelov (H : Type*) [SemiHeytingAlgebra H] where
  /-- First coordinate of a Vakarelov twist pair. -/
  fst : H
  /-- Second coordinate of a Vakarelov twist pair. -/
  snd : H
  /-- Disjointness invariant $a \wedge b = \bot$. -/
  inf_eq_bot : fst ⊓ snd = ⊥

namespace Vakarelov

section Lattice

variable {H : Type*} [SemiHeytingAlgebra H]

/-- Bounded distributive lattice structure `(V1)`–`(V2)` on `Vakarelov H`. -/
instance instDistribLattice : DistribLattice (Vakarelov H) where
  le x y := x.fst ≤ y.fst ∧ y.snd ≤ x.snd
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨le_trans h₁.1 h₂.1, le_trans h₂.2 h₁.2⟩
  le_antisymm _ _ h₁ h₂ := Vakarelov.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₂.2 h₁.2)
  sup x y := ⟨x.fst ⊔ y.fst, x.snd ⊓ y.snd, by
    rw [SemiHeytingAlgebra.inf_sup_right', ← inf_assoc, x.inf_eq_bot, bot_inf_eq, bot_sup_eq,
      inf_left_comm, y.inf_eq_bot, inf_bot_eq]⟩
  le_sup_left _ _ := ⟨le_sup_left, inf_le_left⟩
  le_sup_right _ _ := ⟨le_sup_right, inf_le_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨sup_le h₁.1 h₂.1, le_inf h₁.2 h₂.2⟩
  inf x y := ⟨x.fst ⊓ y.fst, x.snd ⊔ y.snd, by
    rw [SemiHeytingAlgebra.inf_sup_left', inf_right_comm, x.inf_eq_bot, bot_inf_eq, bot_sup_eq,
      inf_assoc, y.inf_eq_bot, inf_bot_eq]⟩
  inf_le_left _ _ := ⟨inf_le_left, le_sup_left⟩
  inf_le_right _ _ := ⟨inf_le_right, le_sup_right⟩
  le_inf _ _ _ h₁ h₂ := ⟨le_inf h₁.1 h₂.1, sup_le h₁.2 h₂.2⟩
  le_sup_inf x y z := by
    let _ := SemiHeytingAlgebra.toDistribLattice H
    exact ⟨le_sup_inf, (inf_sup_left x.snd y.snd z.snd).le⟩

/-- Bounded order `(V5)` on `Vakarelov H` with $\top = (\top, \bot)$ and $\bot = (\bot, \top)$. -/
instance instBoundedOrder : BoundedOrder (Vakarelov H) where
  top := ⟨⊤, ⊥, inf_bot_eq ⊤⟩
  bot := ⟨⊥, ⊤, bot_inf_eq ⊤⟩
  le_top _ := ⟨le_top, bot_le⟩
  bot_le _ := ⟨bot_le, le_top⟩

/-- Default bottom element on `Vakarelov H`. -/
instance instInhabited : Inhabited (Vakarelov H) :=
  ⟨⊥⟩

/-- Order characterization on `Vakarelov H`:
`(a, b) ≤ (c, d) ↔ a ≤ c ∧ d ≤ b`. -/
@[simp, grind =]
theorem le_iff {x y : Vakarelov H} : x ≤ y ↔ x.fst ≤ y.fst ∧ y.snd ≤ x.snd :=
  Iff.rfl

/-- First coordinate of join `(V2)` on `Vakarelov H`. -/
@[simp, grind =]
theorem sup_fst (x y : Vakarelov H) : (x ⊔ y).fst = x.fst ⊔ y.fst :=
  rfl

/-- Second coordinate of join `(V2)` on `Vakarelov H`. -/
@[simp, grind =]
theorem sup_snd (x y : Vakarelov H) : (x ⊔ y).snd = x.snd ⊓ y.snd :=
  rfl

/-- First coordinate of meet `(V1)` on `Vakarelov H`. -/
@[simp, grind =]
theorem inf_fst (x y : Vakarelov H) : (x ⊓ y).fst = x.fst ⊓ y.fst :=
  rfl

/-- Second coordinate of meet `(V1)` on `Vakarelov H`. -/
@[simp, grind =]
theorem inf_snd (x y : Vakarelov H) : (x ⊓ y).snd = x.snd ⊔ y.snd :=
  rfl

/-- First coordinate of top `(V5)` on `Vakarelov H`. -/
@[simp, grind =]
theorem top_fst : (⊤ : Vakarelov H).fst = ⊤ :=
  rfl

/-- Second coordinate of top `(V5)` on `Vakarelov H`. -/
@[simp, grind =]
theorem top_snd : (⊤ : Vakarelov H).snd = ⊥ :=
  rfl

/-- First coordinate of bottom on `Vakarelov H`. -/
@[simp, grind =]
theorem bot_fst : (⊥ : Vakarelov H).fst = ⊥ :=
  rfl

/-- Second coordinate of bottom on `Vakarelov H`. -/
@[simp, grind =]
theorem bot_snd : (⊥ : Vakarelov H).snd = ⊤ :=
  rfl

/-- Kleene lattice structure `(V4)` on `Vakarelov H` with `inv (a, b) = (b, a)`. -/
instance instKleeneLattice : KleeneLattice (Vakarelov H) where
  __ := (inferInstance : DistribLattice (Vakarelov H))
  __ := (inferInstance : BoundedOrder (Vakarelov H))
  inv x := ⟨x.snd, x.fst, by rw [inf_comm, x.inf_eq_bot]⟩
  inv_antitone _ _ h := ⟨h.2, h.1⟩
  inv_inv _ := rfl
  kleene_cond x y := ⟨by simp [x.inf_eq_bot], by simp [inf_comm, y.inf_eq_bot]⟩

/-- First coordinate of Kleene involution `(V4)` on `Vakarelov H`. -/
@[simp, grind =]
theorem inv_fst (x : Vakarelov H) : (InvolutionLattice.inv x).fst = x.snd :=
  rfl

/-- Second coordinate of Kleene involution `(V4)` on `Vakarelov H`. -/
@[simp, grind =]
theorem inv_snd (x : Vakarelov H) : (InvolutionLattice.inv x).snd = x.fst :=
  rfl

end Lattice

section SemiNelson

variable {H : Type*} [SemiHeytingAlgebra H]

/-- Semi-Nelson implication `(V3)` on `Vakarelov H`:
`(a, b) ⇨ₛₙ (c, d) = (a ⇨ₛ c, a ⊓ d)`. -/
@[expose]
def sImp (x y : Vakarelov H) : Vakarelov H :=
  ⟨SemiHeytingAlgebra.himp x.fst y.fst, x.fst ⊓ y.snd, by
    rw [← inf_assoc, SemiHeytingAlgebra.himp_inf_self, inf_assoc, y.inf_eq_bot, inf_bot_eq]⟩

/-- Definitional characterization of `Vakarelov.sImp`. -/
theorem sImp_def (x y : Vakarelov H) :
    sImp x y =
      ⟨SemiHeytingAlgebra.himp x.fst y.fst, x.fst ⊓ y.snd, by
        rw [← inf_assoc, SemiHeytingAlgebra.himp_inf_self, inf_assoc, y.inf_eq_bot, inf_bot_eq]⟩ :=
  rfl

private lemma sImp_inf_fst (x y : Vakarelov H) :
    (sImp x (x ⊓ y)).fst = SemiHeytingAlgebra.heytingImp x.fst y.fst := by
  change SemiHeytingAlgebra.himp x.fst (x.fst ⊓ y.fst) = _
  rw [← SemiHeytingAlgebra.heytingImp_def]

private lemma sImp_inf_snd (x y : Vakarelov H) :
    (sImp x (x ⊓ y)).snd = x.fst ⊓ y.snd := by
  change x.fst ⊓ (x.snd ⊔ y.snd) = x.fst ⊓ y.snd
  rw [SemiHeytingAlgebra.inf_sup_left', x.inf_eq_bot, bot_sup_eq]

private lemma heytingImp_trans_left {a b c : H} :
    SemiHeytingAlgebra.heytingImp a (SemiHeytingAlgebra.heytingImp b c) =
      SemiHeytingAlgebra.heytingImp (a ⊓ b) c := by
  apply le_antisymm
  · rw [SemiHeytingAlgebra.le_heytingImp_iff, ← inf_assoc,
      ← SemiHeytingAlgebra.le_heytingImp_iff, ← SemiHeytingAlgebra.le_heytingImp_iff]
  · rw [SemiHeytingAlgebra.le_heytingImp_iff, SemiHeytingAlgebra.le_heytingImp_iff,
      inf_assoc, ← SemiHeytingAlgebra.le_heytingImp_iff]

private lemma inf_eq_of_le_heytingImp {w a b : H}
    (hab : w ≤ SemiHeytingAlgebra.heytingImp a b)
    (hba : w ≤ SemiHeytingAlgebra.heytingImp b a) : w ⊓ a = w ⊓ b := by
  have hwa : w ⊓ a ≤ b := by
    calc
      w ⊓ a ≤ SemiHeytingAlgebra.heytingImp a b ⊓ a := inf_le_inf_right a hab
      _ = a ⊓ SemiHeytingAlgebra.heytingImp a b := inf_comm _ _
      _ = a ⊓ b := SemiHeytingAlgebra.inf_heytingImp_self a b
      _ ≤ b := inf_le_right
  have hwb : w ⊓ b ≤ a := by
    calc
      w ⊓ b ≤ SemiHeytingAlgebra.heytingImp b a ⊓ b := inf_le_inf_right b hba
      _ = b ⊓ SemiHeytingAlgebra.heytingImp b a := inf_comm _ _
      _ = b ⊓ a := SemiHeytingAlgebra.inf_heytingImp_self b a
      _ ≤ a := inf_le_right
  exact le_antisymm (le_inf inf_le_left hwa) (le_inf inf_le_left hwb)

private lemma heytingImp_himp_congr_left (a₁ b₁ c₁ : H) :
    SemiHeytingAlgebra.heytingImp (SemiHeytingAlgebra.heytingImp a₁ b₁)
      (SemiHeytingAlgebra.heytingImp (SemiHeytingAlgebra.heytingImp b₁ a₁)
        (SemiHeytingAlgebra.heytingImp (SemiHeytingAlgebra.himp a₁ c₁)
          (SemiHeytingAlgebra.himp b₁ c₁))) = ⊤ := by
  rw [SemiHeytingAlgebra.heytingImp_eq_top_iff, SemiHeytingAlgebra.le_heytingImp_iff,
    SemiHeytingAlgebra.le_heytingImp_iff]
  set w := (SemiHeytingAlgebra.heytingImp a₁ b₁ ⊓ SemiHeytingAlgebra.heytingImp b₁ a₁) ⊓
    SemiHeytingAlgebra.himp a₁ c₁
  have hwab : w ⊓ a₁ = w ⊓ b₁ :=
    inf_eq_of_le_heytingImp (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)
  have hw : w ⊓ SemiHeytingAlgebra.himp b₁ c₁ = w := by
    calc
      w ⊓ SemiHeytingAlgebra.himp b₁ c₁
          = w ⊓ SemiHeytingAlgebra.himp (w ⊓ b₁) (w ⊓ c₁) :=
        SemiHeytingAlgebra.inf_himp_inf w b₁ c₁
      _ = w ⊓ SemiHeytingAlgebra.himp (w ⊓ a₁) (w ⊓ c₁) := by rw [hwab]
      _ = w ⊓ SemiHeytingAlgebra.himp a₁ c₁ :=
        (SemiHeytingAlgebra.inf_himp_inf w a₁ c₁).symm
      _ = w := inf_eq_left.mpr inf_le_right
  exact inf_eq_left.mp hw

private lemma heytingImp_himp_congr_right (a₁ b₁ c₁ : H) :
    SemiHeytingAlgebra.heytingImp (SemiHeytingAlgebra.heytingImp a₁ b₁)
      (SemiHeytingAlgebra.heytingImp (SemiHeytingAlgebra.heytingImp b₁ a₁)
        (SemiHeytingAlgebra.heytingImp (SemiHeytingAlgebra.himp c₁ a₁)
          (SemiHeytingAlgebra.himp c₁ b₁))) = ⊤ := by
  rw [SemiHeytingAlgebra.heytingImp_eq_top_iff, SemiHeytingAlgebra.le_heytingImp_iff,
    SemiHeytingAlgebra.le_heytingImp_iff]
  set w := (SemiHeytingAlgebra.heytingImp a₁ b₁ ⊓ SemiHeytingAlgebra.heytingImp b₁ a₁) ⊓
    SemiHeytingAlgebra.himp c₁ a₁
  have hwab : w ⊓ a₁ = w ⊓ b₁ :=
    inf_eq_of_le_heytingImp (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)
  have hw : w ⊓ SemiHeytingAlgebra.himp c₁ b₁ = w := by
    calc
      w ⊓ SemiHeytingAlgebra.himp c₁ b₁
          = w ⊓ SemiHeytingAlgebra.himp (w ⊓ c₁) (w ⊓ b₁) :=
        SemiHeytingAlgebra.inf_himp_inf w c₁ b₁
      _ = w ⊓ SemiHeytingAlgebra.himp (w ⊓ c₁) (w ⊓ a₁) := by rw [hwab]
      _ = w ⊓ SemiHeytingAlgebra.himp c₁ a₁ :=
        (SemiHeytingAlgebra.inf_himp_inf w c₁ a₁).symm
      _ = w := inf_eq_left.mpr inf_le_right
  exact inf_eq_left.mp hw

/-- Vakarelov's twist product `Vakarelov H` over any semi-Heyting algebra `H` is a
`SemiNelsonAlgebra`. -/
instance instSemiNelsonAlgebra : SemiNelsonAlgebra (Vakarelov H) where
  __ := (inferInstance : KleeneLattice (Vakarelov H))
  sImp := sImp
  inf_sImp_inf_self x y := by
    apply Vakarelov.ext
    · rw [inf_fst, sImp_inf_fst, SemiHeytingAlgebra.inf_heytingImp_self, inf_fst, sup_fst,
        inv_fst, SemiHeytingAlgebra.inf_sup_left', x.inf_eq_bot, bot_sup_eq]
    · rw [inf_snd, sImp_inf_snd, inf_snd, sup_snd, inv_snd]
  sImp_inf_sImp_inf x y z := by
    apply Vakarelov.ext
    · rw [sImp_inf_fst, sImp_inf_fst, sImp_inf_fst, inf_fst, heytingImp_trans_left]
    · rw [sImp_inf_snd, sImp_inf_snd, sImp_inf_snd, inf_fst, inf_assoc]
  sImp_congr_left x y z := by
    apply Vakarelov.ext
    · simp only [sImp_inf_fst, top_fst]
      exact heytingImp_himp_congr_left x.fst y.fst z.fst
    · simp only [sImp_inf_snd, top_snd]
      change SemiHeytingAlgebra.heytingImp x.fst y.fst ⊓
          (SemiHeytingAlgebra.heytingImp y.fst x.fst ⊓
            (SemiHeytingAlgebra.himp x.fst z.fst ⊓ (y.fst ⊓ z.snd))) = ⊥
      have h1 : SemiHeytingAlgebra.heytingImp y.fst x.fst ⊓ y.fst ≤ x.fst := by
        rw [inf_comm, SemiHeytingAlgebra.inf_heytingImp_self]
        exact inf_le_right
      apply le_bot_iff.mp
      calc
        SemiHeytingAlgebra.heytingImp x.fst y.fst ⊓
            (SemiHeytingAlgebra.heytingImp y.fst x.fst ⊓
              (SemiHeytingAlgebra.himp x.fst z.fst ⊓ (y.fst ⊓ z.snd)))
            ≤ (SemiHeytingAlgebra.heytingImp y.fst x.fst ⊓ y.fst) ⊓
                SemiHeytingAlgebra.himp x.fst z.fst ⊓ z.snd :=
          le_inf (le_inf (le_inf (inf_le_right.trans inf_le_left)
              (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))))
            (inf_le_right.trans (inf_le_right.trans inf_le_left)))
            (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))
        _ ≤ (x.fst ⊓ SemiHeytingAlgebra.himp x.fst z.fst) ⊓ z.snd :=
          inf_le_inf_right _ (inf_le_inf_right _ h1)
        _ ≤ z.fst ⊓ z.snd := by
          rw [SemiHeytingAlgebra.inf_himp_self]
          exact inf_le_inf_right _ inf_le_right
        _ = ⊥ := z.inf_eq_bot
  sImp_congr_right x y z := by
    apply Vakarelov.ext
    · simp only [sImp_inf_fst, top_fst]
      exact heytingImp_himp_congr_right x.fst y.fst z.fst
    · simp only [sImp_inf_snd, top_snd]
      change SemiHeytingAlgebra.heytingImp x.fst y.fst ⊓
          (SemiHeytingAlgebra.heytingImp y.fst x.fst ⊓
            (SemiHeytingAlgebra.himp z.fst x.fst ⊓ (z.fst ⊓ y.snd))) = ⊥
      have h1 : z.fst ⊓ SemiHeytingAlgebra.himp z.fst x.fst ≤ x.fst := by
        rw [SemiHeytingAlgebra.inf_himp_self]
        exact inf_le_right
      apply le_bot_iff.mp
      calc
        SemiHeytingAlgebra.heytingImp x.fst y.fst ⊓
            (SemiHeytingAlgebra.heytingImp y.fst x.fst ⊓
              (SemiHeytingAlgebra.himp z.fst x.fst ⊓ (z.fst ⊓ y.snd)))
            ≤ (SemiHeytingAlgebra.heytingImp x.fst y.fst ⊓
                (z.fst ⊓ SemiHeytingAlgebra.himp z.fst x.fst)) ⊓ y.snd :=
          le_inf (le_inf inf_le_left
              (le_inf (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)))
                (inf_le_right.trans (inf_le_right.trans inf_le_left))))
            (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))
        _ ≤ (SemiHeytingAlgebra.heytingImp x.fst y.fst ⊓ x.fst) ⊓ y.snd :=
          inf_le_inf_right _ (inf_le_inf_left _ h1)
        _ ≤ y.fst ⊓ y.snd := by
          rw [inf_comm _ x.fst, SemiHeytingAlgebra.inf_heytingImp_self]
          exact inf_le_inf_right _ inf_le_right
        _ = ⊥ := y.inf_eq_bot
  inv_sImp_le x y := by
    apply Vakarelov.ext
    · simp only [sImp_inf_fst, inv_fst, inf_fst, top_fst]
      exact SemiHeytingAlgebra.heytingImp_self _
    · simp only [sImp_inf_snd, inv_fst, inf_snd, inv_snd, top_snd]
      change (x.fst ⊓ y.snd) ⊓ (x.snd ⊔ y.fst) = ⊥
      rw [SemiHeytingAlgebra.inf_sup_left', inf_right_comm, x.inf_eq_bot, bot_inf_eq, bot_sup_eq,
        inf_assoc, inf_comm y.snd y.fst, y.inf_eq_bot, inf_bot_eq]
  le_inv_sImp x y := by
    apply Vakarelov.ext
    · simp only [sImp_inf_fst, inf_fst, inv_fst, top_fst]
      exact SemiHeytingAlgebra.heytingImp_self _
    · simp only [sImp_inf_snd, inf_fst, inv_fst, inv_snd, top_snd]
      change (x.fst ⊓ y.snd) ⊓ SemiHeytingAlgebra.himp x.fst y.fst = ⊥
      rw [inf_right_comm, inf_comm x.fst (SemiHeytingAlgebra.himp x.fst y.fst),
        SemiHeytingAlgebra.himp_inf_self, inf_assoc, y.inf_eq_bot, inf_bot_eq]

/-- Evaluation of `Vakarelov.sImp` in terms of `SemiNelsonAlgebra.sImp`. -/
@[simp]
theorem sImp_eq (x y : Vakarelov H) : sImp x y = SemiNelsonAlgebra.sImp x y :=
  rfl

/-- First coordinate of semi-Nelson implication `(V3)` on `Vakarelov H`. -/
@[simp, grind =]
theorem sImp_fst (x y : Vakarelov H) :
    (SemiNelsonAlgebra.sImp x y).fst = SemiHeytingAlgebra.himp x.fst y.fst :=
  rfl

/-- Second coordinate of semi-Nelson implication `(V3)` on `Vakarelov H`. -/
@[simp, grind =]
theorem sImp_snd (x y : Vakarelov H) :
    (SemiNelsonAlgebra.sImp x y).snd = x.fst ⊓ y.snd :=
  rfl

/-- First coordinate of derived Nelson implication `(V6)` on `Vakarelov H`:
`(x ⇨ₙ y).fst = heytingImp x.fst y.fst`. -/
@[simp, grind =]
theorem nImp_fst (x y : Vakarelov H) :
    (SemiNelsonAlgebra.nImp x y).fst = SemiHeytingAlgebra.heytingImp x.fst y.fst := by
  rw [SemiNelsonAlgebra.nImp_def, sImp_fst, inf_fst, SemiHeytingAlgebra.heytingImp_def]

/-- Second coordinate of derived Nelson implication `(V6)` on `Vakarelov H`:
`(x ⇨ₙ y).snd = x.fst ⊓ y.snd`. -/
@[simp, grind =]
theorem nImp_snd (x y : Vakarelov H) :
    (SemiNelsonAlgebra.nImp x y).snd = x.fst ⊓ y.snd := by
  rw [SemiNelsonAlgebra.nImp_def, sImp_snd, inf_snd, SemiHeytingAlgebra.inf_sup_left',
    x.inf_eq_bot, bot_sup_eq]

end SemiNelson

/-! ### Functoriality on semi-Heyting morphisms and equivalences -/

section Functoriality

variable {H₁ H₂ H₃ : Type*} [SemiHeytingAlgebra H₁] [SemiHeytingAlgebra H₂]
  [SemiHeytingAlgebra H₃]

/-- Functorial action of a `SemiHeytingHom` on Vakarelov twist products. -/
@[expose]
def mapHom (f : SemiHeytingHom H₁ H₂) : SemiNelsonHom (Vakarelov H₁) (Vakarelov H₂) where
  toFun x := ⟨f x.fst, f x.snd, by rw [← map_inf, x.inf_eq_bot, map_bot]⟩
  map_sup' x y := Vakarelov.ext (map_sup f x.fst y.fst) (map_inf f x.snd y.snd)
  map_inf' x y := Vakarelov.ext (map_inf f x.fst y.fst) (map_sup f x.snd y.snd)
  map_top' := Vakarelov.ext (map_top f) (map_bot f)
  map_bot' := Vakarelov.ext (map_bot f) (map_top f)
  map_inv' _ := rfl
  map_sImp' x y := Vakarelov.ext (SemiHeytingHomClass.map_himp f x.fst y.fst)
    (map_inf f x.fst y.snd)

/-- First coordinate of `Vakarelov.mapHom`. -/
@[simp, grind =]
theorem mapHom_apply_fst (f : SemiHeytingHom H₁ H₂) (x : Vakarelov H₁) :
    (mapHom f x).fst = f x.fst :=
  rfl

/-- Second coordinate of `Vakarelov.mapHom`. -/
@[simp, grind =]
theorem mapHom_apply_snd (f : SemiHeytingHom H₁ H₂) (x : Vakarelov H₁) :
    (mapHom f x).snd = f x.snd :=
  rfl

/-- `Vakarelov.mapHom` preserves identity morphisms. -/
@[simp]
theorem mapHom_id :
    mapHom (SemiHeytingHom.id H₁) = SemiNelsonHom.id (Vakarelov H₁) := by
  ext x <;> rfl

/-- `Vakarelov.mapHom` preserves composition of morphisms. -/
@[simp]
theorem mapHom_comp (g : SemiHeytingHom H₂ H₃) (f : SemiHeytingHom H₁ H₂) :
    mapHom (g.comp f) = (mapHom g).comp (mapHom f) := by
  ext x <;> rfl

/-- Functorial action of a `SemiHeytingEquiv` on Vakarelov twist products. -/
@[expose]
def mapEquiv (e : SemiHeytingEquiv H₁ H₂) :
    SemiNelsonEquiv (Vakarelov H₁) (Vakarelov H₂) where
  toFun := mapHom e.toSemiHeytingHom
  invFun := mapHom e.symm.toSemiHeytingHom
  left_inv x := Vakarelov.ext (e.symm_apply_apply x.fst) (e.symm_apply_apply x.snd)
  right_inv y := Vakarelov.ext (e.apply_symm_apply y.fst) (e.apply_symm_apply y.snd)
  map_rel_iff' {x y} := by
    change (mapHom e.toSemiHeytingHom x).fst ≤ (mapHom e.toSemiHeytingHom y).fst ∧
      (mapHom e.toSemiHeytingHom y).snd ≤ (mapHom e.toSemiHeytingHom x).snd ↔
      x.fst ≤ y.fst ∧ y.snd ≤ x.snd
    simp [mapHom_apply_fst, mapHom_apply_snd, map_le_map_iff]
  map_inv' _ := rfl
  map_sImp' x y :=
    SemiNelsonHomClass.map_sImp (mapHom e.toSemiHeytingHom) x y

/-- First coordinate of `Vakarelov.mapEquiv`. -/
@[simp, grind =]
theorem mapEquiv_apply_fst (e : SemiHeytingEquiv H₁ H₂) (x : Vakarelov H₁) :
    (mapEquiv e x).fst = e x.fst :=
  rfl

/-- Second coordinate of `Vakarelov.mapEquiv`. -/
@[simp, grind =]
theorem mapEquiv_apply_snd (e : SemiHeytingEquiv H₁ H₂) (x : Vakarelov H₁) :
    (mapEquiv e x).snd = e x.snd :=
  rfl

/-- `Vakarelov.mapEquiv` preserves identity equivalences. -/
@[simp]
theorem mapEquiv_refl :
    mapEquiv (SemiHeytingEquiv.refl H₁) = SemiNelsonEquiv.refl (Vakarelov H₁) := by
  ext x <;> rfl

/-- `Vakarelov.mapEquiv` commutes with inversion. -/
@[simp]
theorem mapEquiv_symm (e : SemiHeytingEquiv H₁ H₂) :
    (mapEquiv e).symm = mapEquiv e.symm := by
  ext x <;> rfl

/-- `Vakarelov.mapEquiv` preserves composition of equivalences. -/
@[simp]
theorem mapEquiv_trans (e₁ : SemiHeytingEquiv H₁ H₂) (e₂ : SemiHeytingEquiv H₂ H₃) :
    mapEquiv (e₁.trans e₂) = (mapEquiv e₁).trans (mapEquiv e₂) := by
  ext x <;> rfl

end Functoriality

/-! ### Heyting specialization of Vakarelov twist products -/

section Heyting

/-- When `H` satisfies `(H)` (`SemiHeytingAlgebra.IsHeyting H`), derived Nelson implication and
semi-Nelson implication coincide on `Vakarelov H`. -/
theorem nImp_eq_sImp_of_isHeyting {H : Type*} [SemiHeytingAlgebra H]
    (hH : SemiHeytingAlgebra.IsHeyting H) (x y : Vakarelov H) :
    SemiNelsonAlgebra.nImp x y = SemiNelsonAlgebra.sImp x y := by
  have himp := (SemiHeytingAlgebra.isHeyting_iff_heytingImp_eq_himp H).mp hH
  apply Vakarelov.ext
  · simp [himp]
  · simp

/-- When `H` satisfies `SemiHeytingAlgebra.IsHeyting H`, `Vakarelov H` is a `NelsonAlgebra`
under `nImp := SemiNelsonAlgebra.sImp`, sharing `KleeneLattice (Vakarelov H)` definitionally.
Marked `@[instance_reducible]` rather than a global instance to prevent typeclass diamonds. -/
@[expose, instance_reducible]
def toNelsonAlgebraOfIsHeyting {H : Type*} [SemiHeytingAlgebra H]
    (hH : SemiHeytingAlgebra.IsHeyting H) : NelsonAlgebra (Vakarelov H) where
  __ := (inferInstance : KleeneLattice (Vakarelov H))
  nImp := SemiNelsonAlgebra.sImp
  nImp_self := SemiNelsonAlgebra.sImp_self
  nImp_nImp x y z := by
    simp_rw [← nImp_eq_sImp_of_isHeyting hH]
    exact SemiNelsonAlgebra.nImp_nImp x y z
  inf_nImp_self x y := by
    rw [← nImp_eq_sImp_of_isHeyting hH]
    exact SemiNelsonAlgebra.inf_nImp_self x y

/-- Evaluation of weak Nelson implication in `Vakarelov.toNelsonAlgebraOfIsHeyting`. -/
@[simp, grind =]
theorem toNelsonAlgebraOfIsHeyting_nImp {H : Type*} [SemiHeytingAlgebra H]
    (hH : SemiHeytingAlgebra.IsHeyting H) (x y : Vakarelov H) :
    @NelsonAlgebra.nImp (Vakarelov H) (toNelsonAlgebraOfIsHeyting hH) x y =
      SemiNelsonAlgebra.sImp x y :=
  rfl

/-- Agreement between `Vakarelov.toNelsonAlgebraOfIsHeyting` and
`SemiNelsonAlgebra.toNelsonAlgebra` when `SemiHeytingAlgebra.IsHeyting H`. -/
theorem toNelsonAlgebraOfIsHeyting_eq {H : Type*} [SemiHeytingAlgebra H]
    (hH : SemiHeytingAlgebra.IsHeyting H) :
    toNelsonAlgebraOfIsHeyting hH = SemiNelsonAlgebra.toNelsonAlgebra (Vakarelov H) :=
  NelsonAlgebra.ext (fun _ _ ↦ Iff.rfl) (fun x y ↦ (nImp_eq_sImp_of_isHeyting hH x y).symm)

end Heyting

end Vakarelov

namespace HeytingAlgebra

/-- Equip the Vakarelov twist product over a `HeytingAlgebra` with its canonical `NelsonAlgebra`
structure with `nImp x y = (x.fst ⇨ y.fst, x.fst ⊓ y.snd)`. Marked `@[instance_reducible]` to
prevent typeclass diamonds. -/
@[expose, instance_reducible]
def vakarelovNelsonAlgebra (H : Type*) [_root_.HeytingAlgebra H] :
    @NelsonAlgebra (@Vakarelov H (HeytingAlgebra.toSemiHeytingAlgebra H)) :=
  let _ := HeytingAlgebra.toSemiHeytingAlgebra H
  Vakarelov.toNelsonAlgebraOfIsHeyting (HeytingAlgebra.isHeyting_toSemiHeytingAlgebra H)

/-- First coordinate of weak Nelson implication in `HeytingAlgebra.vakarelovNelsonAlgebra`. -/
@[simp, grind =]
theorem vakarelovNelsonAlgebra_nImp_fst {H : Type*} [_root_.HeytingAlgebra H]
    (x y : @Vakarelov H (HeytingAlgebra.toSemiHeytingAlgebra H)) :
    @Vakarelov.fst H (HeytingAlgebra.toSemiHeytingAlgebra H)
        (@NelsonAlgebra.nImp _ (vakarelovNelsonAlgebra H) x y) =
      @Vakarelov.fst H (HeytingAlgebra.toSemiHeytingAlgebra H) x ⇨
        @Vakarelov.fst H (HeytingAlgebra.toSemiHeytingAlgebra H) y := by
  let _ := HeytingAlgebra.toSemiHeytingAlgebra H
  exact HeytingAlgebra.himp_toSemiHeytingAlgebra x.fst y.fst

/-- Second coordinate of weak Nelson implication in `HeytingAlgebra.vakarelovNelsonAlgebra`. -/
@[simp, grind =]
theorem vakarelovNelsonAlgebra_nImp_snd {H : Type*} [_root_.HeytingAlgebra H]
    (x y : @Vakarelov H (HeytingAlgebra.toSemiHeytingAlgebra H)) :
    @Vakarelov.snd H (HeytingAlgebra.toSemiHeytingAlgebra H)
        (@NelsonAlgebra.nImp _ (vakarelovNelsonAlgebra H) x y) =
      @Vakarelov.fst H (HeytingAlgebra.toSemiHeytingAlgebra H) x ⊓
        @Vakarelov.snd H (HeytingAlgebra.toSemiHeytingAlgebra H) y :=
  rfl

end HeytingAlgebra

/-! ### Filter twist subalgebras over Heyting algebras -/

/-- **Filter twist subalgebra**
$N(H, F) = \{(a, b) \in H \times H \mid a \wedge b = \bot \land a \vee b \in F\}$
over a Heyting algebra `H` and an order filter `F`. -/
@[ext]
structure FilterTwist (H : Type*) [HeytingAlgebra H] (F : Order.PFilter H) where
  /-- First coordinate of a filter twist pair. -/
  fst : H
  /-- Second coordinate of a filter twist pair. -/
  snd : H
  /-- Disjointness invariant $a \wedge b = \bot$. -/
  inf_eq_bot : fst ⊓ snd = ⊥
  /-- Filter membership invariant $a \vee b \in F$. -/
  sup_mem : fst ⊔ snd ∈ F

namespace FilterTwist

section Algebra

variable {H : Type*} [HeytingAlgebra H] {F : Order.PFilter H}

/-- Bounded distributive lattice structure on `FilterTwist H F`. -/
instance instDistribLattice : DistribLattice (FilterTwist H F) where
  le x y := x.fst ≤ y.fst ∧ y.snd ≤ x.snd
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h₁ h₂ := ⟨le_trans h₁.1 h₂.1, le_trans h₂.2 h₁.2⟩
  le_antisymm _ _ h₁ h₂ := FilterTwist.ext (le_antisymm h₁.1 h₂.1) (le_antisymm h₂.2 h₁.2)
  sup x y := ⟨x.fst ⊔ y.fst, x.snd ⊓ y.snd, by
    rw [inf_sup_right, ← inf_assoc, x.inf_eq_bot, bot_inf_eq, bot_sup_eq, inf_left_comm,
      y.inf_eq_bot, inf_bot_eq], by
    rw [sup_inf_left, sup_right_comm x.fst y.fst x.snd, sup_assoc x.fst y.fst y.snd]
    exact F.inf_mem (F.mem_of_le le_sup_left x.sup_mem) (F.mem_of_le le_sup_right y.sup_mem)⟩
  le_sup_left _ _ := ⟨le_sup_left, inf_le_left⟩
  le_sup_right _ _ := ⟨le_sup_right, inf_le_right⟩
  sup_le _ _ _ h₁ h₂ := ⟨sup_le h₁.1 h₂.1, le_inf h₁.2 h₂.2⟩
  inf x y := ⟨x.fst ⊓ y.fst, x.snd ⊔ y.snd, by
    rw [inf_sup_left, inf_right_comm, x.inf_eq_bot, bot_inf_eq, bot_sup_eq, inf_assoc,
      y.inf_eq_bot, inf_bot_eq], by
    rw [sup_inf_right]
    exact F.inf_mem (F.mem_of_le (sup_le_sup_left le_sup_left x.fst) x.sup_mem)
      (F.mem_of_le (sup_le_sup_left le_sup_right y.fst) y.sup_mem)⟩
  inf_le_left _ _ := ⟨inf_le_left, le_sup_left⟩
  inf_le_right _ _ := ⟨inf_le_right, le_sup_right⟩
  le_inf _ _ _ h₁ h₂ := ⟨le_inf h₁.1 h₂.1, sup_le h₁.2 h₂.2⟩
  le_sup_inf _ _ _ := ⟨le_sup_inf, (inf_sup_left _ _ _).le⟩

/-- Bounded order on `FilterTwist H F`. -/
instance instBoundedOrder : BoundedOrder (FilterTwist H F) where
  top := ⟨⊤, ⊥, inf_bot_eq ⊤, by simpa only [sup_bot_eq] using F.top_mem⟩
  bot := ⟨⊥, ⊤, bot_inf_eq ⊤, by simpa only [bot_sup_eq] using F.top_mem⟩
  le_top _ := ⟨le_top, bot_le⟩
  bot_le _ := ⟨bot_le, le_top⟩

/-- Default bottom element on `FilterTwist H F`. -/
instance instInhabited : Inhabited (FilterTwist H F) :=
  ⟨⊥⟩

/-- Order characterization on `FilterTwist H F`:
`(a, b) ≤ (c, d) ↔ a ≤ c ∧ d ≤ b`. -/
@[simp, grind =]
theorem le_iff {x y : FilterTwist H F} : x ≤ y ↔ x.fst ≤ y.fst ∧ y.snd ≤ x.snd :=
  Iff.rfl

/-- First coordinate of join on `FilterTwist H F`. -/
@[simp, grind =]
theorem sup_fst (x y : FilterTwist H F) : (x ⊔ y).fst = x.fst ⊔ y.fst :=
  rfl

/-- Second coordinate of join on `FilterTwist H F`. -/
@[simp, grind =]
theorem sup_snd (x y : FilterTwist H F) : (x ⊔ y).snd = x.snd ⊓ y.snd :=
  rfl

/-- First coordinate of meet on `FilterTwist H F`. -/
@[simp, grind =]
theorem inf_fst (x y : FilterTwist H F) : (x ⊓ y).fst = x.fst ⊓ y.fst :=
  rfl

/-- Second coordinate of meet on `FilterTwist H F`. -/
@[simp, grind =]
theorem inf_snd (x y : FilterTwist H F) : (x ⊓ y).snd = x.snd ⊔ y.snd :=
  rfl

/-- First coordinate of top on `FilterTwist H F`. -/
@[simp, grind =]
theorem top_fst : (⊤ : FilterTwist H F).fst = ⊤ :=
  rfl

/-- Second coordinate of top on `FilterTwist H F`. -/
@[simp, grind =]
theorem top_snd : (⊤ : FilterTwist H F).snd = ⊥ :=
  rfl

/-- First coordinate of bottom on `FilterTwist H F`. -/
@[simp, grind =]
theorem bot_fst : (⊥ : FilterTwist H F).fst = ⊥ :=
  rfl

/-- Second coordinate of bottom on `FilterTwist H F`. -/
@[simp, grind =]
theorem bot_snd : (⊥ : FilterTwist H F).snd = ⊤ :=
  rfl

/-- Kleene lattice structure on `FilterTwist H F`. -/
instance instKleeneLattice : KleeneLattice (FilterTwist H F) where
  __ := (inferInstance : DistribLattice (FilterTwist H F))
  __ := (inferInstance : BoundedOrder (FilterTwist H F))
  inv x := ⟨x.snd, x.fst, by rw [inf_comm, x.inf_eq_bot], by rw [sup_comm]; exact x.sup_mem⟩
  inv_antitone _ _ h := ⟨h.2, h.1⟩
  inv_inv _ := rfl
  kleene_cond x y := ⟨by simp [x.inf_eq_bot], by simp [inf_comm, y.inf_eq_bot]⟩

/-- First coordinate of Kleene involution on `FilterTwist H F`. -/
@[simp, grind =]
theorem inv_fst (x : FilterTwist H F) : (InvolutionLattice.inv x).fst = x.snd :=
  rfl

/-- Second coordinate of Kleene involution on `FilterTwist H F`. -/
@[simp, grind =]
theorem inv_snd (x : FilterTwist H F) : (InvolutionLattice.inv x).snd = x.fst :=
  rfl

private lemma himp_sup_inf_mem (x y : FilterTwist H F) :
    (x.fst ⇨ y.fst) ⊔ (x.fst ⊓ y.snd) ∈ F := by
  have hb : x.snd ≤ x.fst ⇨ y.fst :=
    le_himp_iff.mpr (by rw [inf_comm, x.inf_eq_bot]; exact bot_le)
  have hc : y.fst ≤ x.fst ⇨ y.fst := le_himp_iff.mpr inf_le_left
  have h1 : (x.fst ⇨ y.fst) ⊔ x.fst ∈ F :=
    F.mem_of_le (sup_le le_sup_right (hb.trans le_sup_left)) x.sup_mem
  have h2 : (x.fst ⇨ y.fst) ⊔ y.snd ∈ F :=
    F.mem_of_le (sup_le (hc.trans le_sup_left) le_sup_right) y.sup_mem
  rw [sup_inf_left]
  exact F.inf_mem h1 h2

/-- Every filter twist subalgebra `FilterTwist H F` is a `NelsonAlgebra`. -/
instance instNelsonAlgebra : NelsonAlgebra (FilterTwist H F) where
  __ := (inferInstance : KleeneLattice (FilterTwist H F))
  nImp x y := ⟨x.fst ⇨ y.fst, x.fst ⊓ y.snd, by
    rw [← inf_assoc, himp_inf_self, inf_right_comm, y.inf_eq_bot, bot_inf_eq],
    by exact himp_sup_inf_mem x y⟩
  nImp_self x := FilterTwist.ext himp_self x.inf_eq_bot
  nImp_nImp x y z := by
    apply FilterTwist.ext
    · change (x.fst ⇨ (y.fst ⇨ z.fst)) = ((x.fst ⊓ y.fst) ⇨ z.fst)
      apply le_antisymm
      · rw [le_himp_iff, ← inf_assoc, ← le_himp_iff, ← le_himp_iff]
      · rw [le_himp_iff, le_himp_iff, inf_assoc, ← le_himp_iff]
    · exact (inf_assoc _ _ _).symm
  inf_nImp_self x y := by
    apply FilterTwist.ext
    · change x.fst ⊓ (x.fst ⇨ y.fst) = x.fst ⊓ (x.snd ⊔ y.fst)
      rw [inf_himp_self, inf_sup_left, x.inf_eq_bot, bot_sup_eq]
    · rfl

/-- First coordinate of weak Nelson implication on `FilterTwist H F`. -/
@[simp, grind =]
theorem nImp_fst (x y : FilterTwist H F) :
    (NelsonAlgebra.nImp x y).fst = x.fst ⇨ y.fst :=
  rfl

/-- Second coordinate of weak Nelson implication on `FilterTwist H F`. -/
@[simp, grind =]
theorem nImp_snd (x y : FilterTwist H F) :
    (NelsonAlgebra.nImp x y).snd = x.fst ⊓ y.snd :=
  rfl

variable (H F) in
/-- Canonical Nelson algebra embedding of `FilterTwist H F` into `Vakarelov H`. -/
@[expose]
def toVakarelovHom :
    @NelsonHom (FilterTwist H F) (@Vakarelov H (HeytingAlgebra.toSemiHeytingAlgebra H)) _
      (HeytingAlgebra.vakarelovNelsonAlgebra H) :=
  let _ := HeytingAlgebra.toSemiHeytingAlgebra H
  let _ := HeytingAlgebra.vakarelovNelsonAlgebra H
  { toFun := fun x ↦ ⟨x.fst, x.snd, x.inf_eq_bot⟩
    map_sup' := fun _ _ ↦ by apply Vakarelov.ext <;> rfl
    map_inf' := fun _ _ ↦ by apply Vakarelov.ext <;> rfl
    map_top' := by apply Vakarelov.ext <;> rfl
    map_bot' := by apply Vakarelov.ext <;> rfl
    map_inv' := fun _ ↦ by apply Vakarelov.ext <;> rfl
    map_nImp' := fun x y ↦ by
      apply Vakarelov.ext
      · exact (HeytingAlgebra.vakarelovNelsonAlgebra_nImp_fst
          ⟨x.fst, x.snd, x.inf_eq_bot⟩ ⟨y.fst, y.snd, y.inf_eq_bot⟩).symm
      · exact (HeytingAlgebra.vakarelovNelsonAlgebra_nImp_snd
          ⟨x.fst, x.snd, x.inf_eq_bot⟩ ⟨y.fst, y.snd, y.inf_eq_bot⟩).symm }

/-- First coordinate of `FilterTwist.toVakarelovHom`. -/
@[simp, grind =]
theorem toVakarelovHom_apply_fst (x : FilterTwist H F) :
    @Vakarelov.fst H (HeytingAlgebra.toSemiHeytingAlgebra H) (toVakarelovHom H F x) =
      x.fst :=
  rfl

/-- Second coordinate of `FilterTwist.toVakarelovHom`. -/
@[simp, grind =]
theorem toVakarelovHom_apply_snd (x : FilterTwist H F) :
    @Vakarelov.snd H (HeytingAlgebra.toSemiHeytingAlgebra H) (toVakarelovHom H F x) =
      x.snd :=
  rfl

/-- Injectivity of the subalgebra embedding `FilterTwist.toVakarelovHom`. -/
theorem toVakarelovHom_injective : Function.Injective (toVakarelovHom H F) := by
  intro x y h
  let _ := HeytingAlgebra.toSemiHeytingAlgebra H
  exact FilterTwist.ext (congrArg Vakarelov.fst h) (congrArg Vakarelov.snd h)

end Algebra

end FilterTwist

/-! ### Separating witness on `Vakarelov NonHeytingTwo` -/

namespace Vakarelov

/-- On `Vakarelov NonHeytingTwo`, semi-Nelson implication disagrees with derived Nelson
implication at `(⊥, ⊤)`: `sImp ⊥ ⊤ = (⊥, ⊥) ≠ (⊤, ⊥) = nImp ⊥ ⊤`. -/
theorem not_nelson_nonHeytingTwo :
    SemiNelsonAlgebra.sImp (⊥ : Vakarelov NonHeytingTwo) ⊤ ≠
      SemiNelsonAlgebra.nImp (⊥ : Vakarelov NonHeytingTwo) ⊤ := by
  intro h
  have hfst := congrArg (fun x : Vakarelov NonHeytingTwo ↦ x.fst.val) h
  have hs : (SemiNelsonAlgebra.sImp (⊥ : Vakarelov NonHeytingTwo) ⊤).fst.val = false := by
    rw [sImp_fst, bot_fst, top_fst, NonHeytingTwo.himp_val, NonHeytingTwo.bot_val,
      NonHeytingTwo.top_val]
    rfl
  have hn : (SemiNelsonAlgebra.nImp (⊥ : Vakarelov NonHeytingTwo) ⊤).fst.val = true := by
    rw [SemiNelsonAlgebra.bot_nImp, top_fst, NonHeytingTwo.top_val]
  rw [hs, hn] at hfst
  cases hfst

/-- Explicit witness showing `Vakarelov NonHeytingTwo` is a semi-Nelson algebra whose `sImp` does
not coincide with `nImp`. -/
theorem exists_sImp_ne_nImp_nonHeytingTwo :
    ∃ x y : Vakarelov NonHeytingTwo,
      SemiNelsonAlgebra.sImp x y ≠ SemiNelsonAlgebra.nImp x y :=
  ⟨⊥, ⊤, not_nelson_nonHeytingTwo⟩

/-- No `NelsonAlgebra` structure on `Vakarelov NonHeytingTwo` can take `sImp` as its Nelson
implication. -/
theorem isEmpty_nelson_sImp_nonHeytingTwo :
    IsEmpty { N : NelsonAlgebra (Vakarelov NonHeytingTwo) //
      ∀ x y : Vakarelov NonHeytingTwo, @NelsonAlgebra.nImp _ N x y = SemiNelsonAlgebra.sImp x y } :=
  ⟨fun ⟨N, hN⟩ ↦ by
    have hnn := @NelsonAlgebra.nImp_nImp _ N ⊥ ⊥ ⊤
    have hid : @Min.min _ N.toMin (⊥ : Vakarelov NonHeytingTwo) ⊥ = ⊥ :=
      @inf_idem _ N.toSemilatticeInf ⊥
    rw [hid, hN, hN] at hnn
    have hfst := congrArg (fun x : Vakarelov NonHeytingTwo ↦ x.fst.val) hnn
    have hl : (SemiNelsonAlgebra.sImp (⊥ : Vakarelov NonHeytingTwo)
        (SemiNelsonAlgebra.sImp ⊥ ⊤)).fst.val = true := by
      rw [sImp_fst, sImp_fst, bot_fst, top_fst, NonHeytingTwo.himp_val, NonHeytingTwo.himp_val,
        NonHeytingTwo.bot_val, NonHeytingTwo.top_val]
      rfl
    have hr : (SemiNelsonAlgebra.sImp (⊥ : Vakarelov NonHeytingTwo) ⊤).fst.val = false := by
      rw [sImp_fst, bot_fst, top_fst, NonHeytingTwo.himp_val, NonHeytingTwo.bot_val,
        NonHeytingTwo.top_val]
      rfl
    rw [hl, hr] at hfst
    cases hfst⟩

end Vakarelov

/-! ### Quotient and twist representation theorems -/

namespace SemiHeytingAlgebra

private lemma quotientMk_mk_pcompl {H : Type*} [SemiHeytingAlgebra H] (x : Vakarelov H) :
    SemiNelsonAlgebra.quotientMk
        ⟨x.fst, SemiHeytingAlgebra.pcompl x.fst,
          SemiHeytingAlgebra.inf_pcompl_self x.fst⟩ =
      SemiNelsonAlgebra.quotientMk x := by
  rw [SemiNelsonAlgebra.quotientMk_eq_iff, SemiNelsonAlgebra.equiv_def]
  constructor <;> apply Vakarelov.ext <;> simp [x.inf_eq_bot]

/-- Quotient representation isomorphism $H \cong \mathbf{sH}(\mathbf{V}_k(\mathbf{H}))$ sending
$a \mapsto [(a, a^*)]$ with inverse $[(x, y)] \mapsto x$. -/
@[expose]
def toQuotientVakarelovEquiv (H : Type*) [SemiHeytingAlgebra H] :
    SemiHeytingEquiv H (SemiNelsonAlgebra.Quotient (Vakarelov H)) where
  toFun a :=
    SemiNelsonAlgebra.quotientMk
      ⟨a, SemiHeytingAlgebra.pcompl a, SemiHeytingAlgebra.inf_pcompl_self a⟩
  invFun := _root_.Quotient.lift (fun x : Vakarelov H ↦ x.fst) (fun x y h ↦ by
    have heq : SemiNelsonAlgebra.equiv x y := h
    rw [SemiNelsonAlgebra.equiv_def] at heq
    have h1 : SemiHeytingAlgebra.himp x.fst y.fst = ⊤ := by
      simpa using congrArg Vakarelov.fst heq.1
    have h2 : SemiHeytingAlgebra.himp y.fst x.fst = ⊤ := by
      simpa using congrArg Vakarelov.fst heq.2
    exact le_antisymm (SemiHeytingAlgebra.le_of_himp_eq_top h1)
      (SemiHeytingAlgebra.le_of_himp_eq_top h2))
  left_inv _ := rfl
  right_inv q := _root_.Quotient.inductionOn q fun x ↦ by exact quotientMk_mk_pcompl x
  map_rel_iff' {a b} := by
    change SemiNelsonAlgebra.quotientMk
        (⟨a, SemiHeytingAlgebra.pcompl a,
          SemiHeytingAlgebra.inf_pcompl_self a⟩ : Vakarelov H) ≤
      SemiNelsonAlgebra.quotientMk
        (⟨b, SemiHeytingAlgebra.pcompl b,
          SemiHeytingAlgebra.inf_pcompl_self b⟩ : Vakarelov H) ↔ a ≤ b
    rw [SemiNelsonAlgebra.quotientMk_le_iff, Vakarelov.ext_iff, Vakarelov.nImp_fst,
      Vakarelov.nImp_snd, Vakarelov.top_fst, Vakarelov.top_snd,
      SemiHeytingAlgebra.heytingImp_eq_top_iff]
    exact ⟨fun h ↦ h.1, fun h ↦
      ⟨h, le_bot_iff.mp ((inf_le_inf_right _ h).trans
        (SemiHeytingAlgebra.inf_pcompl_self b).le)⟩⟩
  map_himp' a b := by
    rw [← SemiNelsonAlgebra.quotientMk_himp]
    exact quotientMk_mk_pcompl
      (SemiNelsonAlgebra.sImp
        (⟨a, SemiHeytingAlgebra.pcompl a,
          SemiHeytingAlgebra.inf_pcompl_self a⟩ : Vakarelov H)
        ⟨b, SemiHeytingAlgebra.pcompl b, SemiHeytingAlgebra.inf_pcompl_self b⟩)

/-- Evaluation of `SemiHeytingAlgebra.toQuotientVakarelovEquiv`. -/
@[simp, grind =]
theorem toQuotientVakarelovEquiv_apply (H : Type*) [SemiHeytingAlgebra H] (a : H) :
    toQuotientVakarelovEquiv H a =
      SemiNelsonAlgebra.quotientMk
        (⟨a, SemiHeytingAlgebra.pcompl a,
          SemiHeytingAlgebra.inf_pcompl_self a⟩ : Vakarelov H) :=
  rfl

/-- Evaluation of the inverse of `SemiHeytingAlgebra.toQuotientVakarelovEquiv` on quotient
classes. -/
@[simp, grind =]
theorem toQuotientVakarelovEquiv_symm_apply (H : Type*) [SemiHeytingAlgebra H]
    (x : Vakarelov H) :
    (toQuotientVakarelovEquiv H).symm (SemiNelsonAlgebra.quotientMk x) = x.fst :=
  rfl

end SemiHeytingAlgebra

namespace SemiNelsonAlgebra

section Representation

private lemma quotientMk_inf_inv_eq_bot {A : Type*} [SemiNelsonAlgebra A] (a : A) :
    quotientMk a ⊓ quotientMk (InvolutionLattice.inv a) = (⊥ : Quotient A) := by
  rw [← quotientMk_inf, ← quotientMk_bot, quotientMk_eq_iff, equiv_iff]
  refine ⟨?_, bot_nImp _⟩
  let _ := toNelsonAlgebra A
  exact NelsonAlgebra.inf_inv_nImp_eq_top a ⊥

private lemma quotientMk_inv_sImp_bot {A : Type*} [SemiNelsonAlgebra A] (y : A) :
    quotientMk (InvolutionLattice.inv (sImp y ⊥)) = quotientMk y := by
  rw [quotientMk_eq_iff, equiv_iff]
  have h1 := nImp_inv_sImp_inf y (⊥ : A)
  have h2 := nImp_inf_inv_sImp y (⊥ : A)
  rw [InvolutionLattice.inv_bot, inf_top_eq] at h1 h2
  exact ⟨h1, h2⟩

/-- Canonical twist-embedding homomorphism
$\mathbf{A} \to \mathbf{V}_k(\mathbf{sH}(A))$ given by $a \mapsto ([a], [{\sim}a])$. -/
@[expose]
def toVakarelovQuotientHom (A : Type*) [SemiNelsonAlgebra A] :
    SemiNelsonHom A (Vakarelov (Quotient A)) where
  toFun a := ⟨quotientMk a, quotientMk (InvolutionLattice.inv a), by
    exact quotientMk_inf_inv_eq_bot a⟩
  map_sup' a b := by
    apply Vakarelov.ext <;> dsimp only
    · rw [quotientMk_sup, Vakarelov.sup_fst]
    · rw [InvolutionLattice.inv_sup, quotientMk_inf, Vakarelov.sup_snd]
  map_inf' a b := by
    apply Vakarelov.ext <;> dsimp only
    · rw [quotientMk_inf, Vakarelov.inf_fst]
    · rw [InvolutionLattice.inv_inf, quotientMk_sup, Vakarelov.inf_snd]
  map_top' := by
    apply Vakarelov.ext <;> dsimp only
    · rw [quotientMk_top, Vakarelov.top_fst]
    · rw [InvolutionLattice.inv_top, quotientMk_bot, Vakarelov.top_snd]
  map_bot' := by
    apply Vakarelov.ext <;> dsimp only
    · rw [quotientMk_bot, Vakarelov.bot_fst]
    · rw [InvolutionLattice.inv_bot, quotientMk_top, Vakarelov.bot_snd]
  map_inv' a := by
    apply Vakarelov.ext <;> dsimp only
    · rfl
    · rw [InvolutionLattice.inv_inv, Vakarelov.inv_snd]
  map_sImp' a b := by
    apply Vakarelov.ext <;> dsimp only
    · rw [quotientMk_himp, Vakarelov.sImp_fst]
    · rw [Vakarelov.sImp_snd, ← quotientMk_inf, quotientMk_eq_iff, equiv_iff]
      exact ⟨nImp_inv_sImp_inf a b, nImp_inf_inv_sImp a b⟩

/-- First coordinate of `SemiNelsonAlgebra.toVakarelovQuotientHom`. -/
@[simp, grind =]
theorem toVakarelovQuotientHom_apply_fst (A : Type*) [SemiNelsonAlgebra A] (a : A) :
    (toVakarelovQuotientHom A a).fst = quotientMk a :=
  rfl

/-- Second coordinate of `SemiNelsonAlgebra.toVakarelovQuotientHom`. -/
@[simp, grind =]
theorem toVakarelovQuotientHom_apply_snd (A : Type*) [SemiNelsonAlgebra A] (a : A) :
    (toVakarelovQuotientHom A a).snd = quotientMk (InvolutionLattice.inv a) :=
  rfl

/-- `SemiNelsonAlgebra.toVakarelovQuotientHom` is an order embedding on every semi-Nelson algebra.
-/
theorem toVakarelovQuotientHom_le_iff {A : Type*} [SemiNelsonAlgebra A] {a b : A} :
    toVakarelovQuotientHom A a ≤ toVakarelovQuotientHom A b ↔ a ≤ b := by
  rw [Vakarelov.le_iff, toVakarelovQuotientHom_apply_fst, toVakarelovQuotientHom_apply_fst,
    toVakarelovQuotientHom_apply_snd, toVakarelovQuotientHom_apply_snd, quotientMk_le_iff,
    quotientMk_le_iff, ← le_iff_nImp_eq_top]

/-- `SemiNelsonAlgebra.toVakarelovQuotientHom` is injective on every semi-Nelson algebra. -/
theorem toVakarelovQuotientHom_injective (A : Type*) [SemiNelsonAlgebra A] :
    Function.Injective (toVakarelovQuotientHom A) := by
  intro a b h
  have hfst := congrArg Vakarelov.fst h
  have hsnd := congrArg Vakarelov.snd h
  rw [toVakarelovQuotientHom_apply_fst, toVakarelovQuotientHom_apply_fst, quotientMk_eq_iff,
    equiv_iff] at hfst
  rw [toVakarelovQuotientHom_apply_snd, toVakarelovQuotientHom_apply_snd, quotientMk_eq_iff,
    equiv_iff] at hsnd
  let _ := toNelsonAlgebra A
  exact NelsonAlgebra.eq_of_nImp_eq_top hfst.1 hfst.2 hsnd.1 hsnd.2

private lemma quotientMk_eq_bot_of_isCentered {A : Type*} [SemiNelsonAlgebra A] {c : A}
    (hc : IsCentered c) : quotientMk c = (⊥ : Quotient A) := by
  rw [← quotientMk_bot, quotientMk_eq_iff, equiv_iff]
  refine ⟨?_, bot_nImp c⟩
  rw [nImp_eq_top_iff_le_inv_sup, isCentered_iff.mp hc]
  exact le_sup_left

private lemma quotientMk_inv_center_lift {A : Type*} [SemiNelsonAlgebra A] {c : A}
    (hc : IsCentered c) (x y : A) :
    quotientMk (InvolutionLattice.inv ((x ⊔ c) ⊓ sImp y ⊥)) = quotientMk y := by
  rw [InvolutionLattice.inv_inf, InvolutionLattice.inv_sup, isCentered_iff.mp hc,
    quotientMk_sup, quotientMk_inf, quotientMk_eq_bot_of_isCentered hc, inf_bot_eq, bot_sup_eq,
    quotientMk_inv_sImp_bot]

/-- Twist representation isomorphism $\mathbf{A} \cong \mathbf{V}_k(\mathbf{sH}(A))$ for any
semi-Nelson algebra `A` admitting a center `c`. -/
@[expose]
def toVakarelovQuotientEquiv {A : Type*} [SemiNelsonAlgebra A] {c : A}
    (hc : IsCentered c) : SemiNelsonEquiv A (Vakarelov (Quotient A)) where
  toFun := toVakarelovQuotientHom A
  invFun z := _root_.Quotient.lift₂ (fun x y : A ↦ (x ⊔ c) ⊓ sImp y ⊥) (fun x₁ y₁ x₂ y₂ hx hy ↦ by
    have heq1 : equiv ((x₁ ⊔ c) ⊓ sImp y₁ ⊥) ((x₂ ⊔ c) ⊓ sImp y₂ ⊥) :=
      equiv_inf (equiv_sup hx (equiv_refl c)) (equiv_sImp hy (equiv_refl ⊥))
    have heq2 : equiv (InvolutionLattice.inv ((x₁ ⊔ c) ⊓ sImp y₁ ⊥))
        (InvolutionLattice.inv ((x₂ ⊔ c) ⊓ sImp y₂ ⊥)) := by
      rw [← quotientMk_eq_iff, quotientMk_inv_center_lift hc, quotientMk_inv_center_lift hc,
        quotientMk_eq_iff]
      exact hy
    rw [equiv_iff] at heq1 heq2
    let _ := toNelsonAlgebra A
    exact NelsonAlgebra.eq_of_nImp_eq_top heq1.1 heq1.2 heq2.1 heq2.2) z.fst z.snd
  right_inv z := by
    rcases z with ⟨qf, qs, hqs⟩
    refine _root_.Quotient.inductionOn₂ qf qs (fun x y hxy ↦ ?_) hqs
    apply Vakarelov.ext
    · change quotientMk ((x ⊔ c) ⊓ sImp y ⊥) = quotientMk x
      rw [quotientMk_inf, quotientMk_sup, quotientMk_eq_bot_of_isCentered hc, sup_bot_eq,
        quotientMk_himp, quotientMk_bot, ← SemiHeytingAlgebra.pcompl_def]
      exact inf_eq_left.mpr (SemiHeytingAlgebra.le_pcompl_of_inf_eq_bot hxy)
    · exact quotientMk_inv_center_lift hc x y
  left_inv a := by
    apply toVakarelovQuotientHom_injective A
    change toVakarelovQuotientHom A
        (_root_.Quotient.lift₂ (fun x y : A ↦ (x ⊔ c) ⊓ sImp y ⊥) _
          (toVakarelovQuotientHom A a).fst (toVakarelovQuotientHom A a).snd) =
      toVakarelovQuotientHom A a
    apply Vakarelov.ext
    · change quotientMk ((a ⊔ c) ⊓ sImp (InvolutionLattice.inv a) ⊥) = quotientMk a
      rw [quotientMk_inf, quotientMk_sup, quotientMk_eq_bot_of_isCentered hc, sup_bot_eq,
        quotientMk_himp, quotientMk_bot, ← SemiHeytingAlgebra.pcompl_def]
      exact inf_eq_left.mpr
        (SemiHeytingAlgebra.le_pcompl_of_inf_eq_bot (quotientMk_inf_inv_eq_bot a))
    · exact quotientMk_inv_center_lift hc a (InvolutionLattice.inv a)
  map_rel_iff' := toVakarelovQuotientHom_le_iff
  map_inv' a := SemiNelsonHomClass.map_inv (toVakarelovQuotientHom A) a
  map_sImp' a b := SemiNelsonHomClass.map_sImp (toVakarelovQuotientHom A) a b

/-- Forward evaluation of `SemiNelsonAlgebra.toVakarelovQuotientEquiv`. -/
@[simp, grind =]
theorem toVakarelovQuotientEquiv_apply {A : Type*} [SemiNelsonAlgebra A] {c : A}
    (hc : IsCentered c) (a : A) :
    toVakarelovQuotientEquiv hc a = toVakarelovQuotientHom A a :=
  rfl

/-- Inverse evaluation of `SemiNelsonAlgebra.toVakarelovQuotientEquiv` on quotient pairs. -/
@[simp, grind =]
theorem toVakarelovQuotientEquiv_symm_apply {A : Type*} [SemiNelsonAlgebra A] {c : A}
    (hc : IsCentered c) (x y : A) (hxy : quotientMk x ⊓ quotientMk y = (⊥ : Quotient A)) :
    (toVakarelovQuotientEquiv hc).symm ⟨quotientMk x, quotientMk y, hxy⟩ = (x ⊔ c) ⊓ sImp y ⊥ :=
  rfl

/-- `SemiNelsonAlgebra.toVakarelovQuotientHom` is surjective whenever `A` has a center. -/
theorem toVakarelovQuotientHom_surjective {A : Type*} [SemiNelsonAlgebra A] {c : A}
    (hc : IsCentered c) : Function.Surjective (toVakarelovQuotientHom A) :=
  fun z ↦ ⟨(toVakarelovQuotientEquiv hc).symm z, (toVakarelovQuotientEquiv hc).apply_symm_apply z⟩

end Representation

end SemiNelsonAlgebra

end PaperLib
