module

public import PaperLib.Logic.QuantumAlgebra.QuasiImplication
public import PaperLib.Order.BooleanAlgebra.ImplicationAlgebra
public import PaperLib.Order.Ortholattice.Basic

/-!
# Bridges Between Implication Algebras, Quasi-Implication Algebras, and Orthomodular Lattices

This module establishes two classical bridges in orthomodular quantum logic:

1. **Boolean implication algebras to quasi-implication algebras** (Hardegree 1981): every
   Abbott `ImplicationAlgebra` satisfies `(QI1)`–`(QI3)` and therefore yields a
   `QuasiImplicationAlgebra` sharing the implication operation
   (`ImplicationAlgebra.toQuasiImplicationAlgebra`). For any `BooleanAlgebra`, this induced
   structure agrees with the Sasaki-hook structure on `BooleanAlgebra.toComplOrthomodularLattice`.
2. **Kalmbach's characterizations of orthomodular lattices** (Kalmbach 1983): on any
   `Ortholattice L`, Husimi's orthomodular law `x ≤ y → y = x ⊔ (y ⊓ xᶜ)` is equivalent to:
   - cancellation `x ≤ y → xᶜ ⊓ y = ⊥ → x = y`,
   - either universal absorption identity `(∀ x y, x ⊔ y = x ⊔ (xᶜ ⊓ (x ⊔ y))) ∨
     (∀ x y, x ⊓ y = x ⊓ (xᶜ ⊔ (x ⊓ y)))` (together with sharp failure of the pointwise
     disjunction on `BenzeneO6`), and
   - non-existence of an injective ortholattice homomorphism from `BenzeneO6` (equivalently, no
     `Subortholattice L` isomorphic via `≃ₒ` to `BenzeneO6`).

## Main declarations

- `ImplicationAlgebra.toQuasiImplicationAlgebra`,
  `ImplicationAlgebra.toQuasiImplicationAlgebra_qImp`,
  `BooleanAlgebra.toImplicationAlgebra_toQuasiImplicationAlgebra_eq`: Hardegree's embedding of
  Boolean implication algebras into quasi-implication algebras and Boolean agreement.
- `Ortholattice.orthomodular_iff_inf_compl_eq_bot_eq`,
  `Ortholattice.orthomodular_iff_sup_eq_and_inf_eq`,
  `Ortholattice.orthomodular_iff_sup_or_inf_eq`,
  `Ortholattice.orthomodular_iff_not_exists_injective_benzeneO6`,
  `Ortholattice.orthomodular_iff_not_exists_subortholattice_benzeneO6`: Kalmbach's
  characterizations of orthomodular lattices.
- `BenzeneO6.pointwise_kalmbach_disj_holds`: sharp non-orthomodular pointwise witness on
  `BenzeneO6`.
-/

public section

namespace ImplicationAlgebra

section ToQuasiImplication

variable {A : Type*} [ImplicationAlgebra A]

private theorem impLe_imp_right_imp_imp (x y z : A) :
    impLe (imp y z) (imp (imp x y) (imp x z)) := by
  have hstep : imp (imp x y) (impSup y z) = impSup (impSup x y) (impSup y z) := by
    rw [imp_eq_impSup_imp_of_impLe (impLe_impSup_left y z) (imp x y), ← impSup_def x y]
  have hx_le : impLe x (imp (imp x y) (impSup y z)) := by
    rw [hstep]
    exact impLe_trans (impLe_impSup_left x y) (impLe_impSup_left (impSup x y) (impSup y z))
  have h1 : imp (imp y z) (imp (imp x y) (imp x z)) =
      imp (imp (imp x y) (imp x z)) (imp (imp x y) (imp x z)) :=
    calc imp (imp y z) (imp (imp x y) (imp x z))
      _ = imp (imp x y) (imp (imp y z) (imp x z)) := imp_exchange _ _ _
      _ = imp (imp x y) (imp x (imp (imp y z) z)) := by rw [imp_exchange (imp y z) x z]
      _ = imp (imp x y) (imp x (impSup y z)) := rfl
      _ = imp x (imp (imp x y) (impSup y z)) := imp_exchange _ _ _
      _ = imp (imp (imp x y) (impSup y z)) (imp (imp x y) (impSup y z)) := (impLe_iff _ _).mp hx_le
      _ = imp (imp (imp x y) (imp x z)) (imp (imp x y) (imp x z)) := imp_self_eq _ _
  exact (impLe_iff _ _).mpr h1

private theorem imp_imp_imp_eq_impSup (x y z : A) :
    imp (imp x y) (imp x z) = impSup (imp x z) (imp y z) := by
  apply impLe_antisymm
  · rw [impSup_comm, imp_eq_impSup_imp_of_impLe (impLe_imp x z) (imp x y)]
    exact impSup_mono (imp_anti_left (impLe_imp x y) z) (impLe_refl (imp x z))
  · exact impSup_impLe (impLe_imp (imp x y) (imp x z)) (impLe_imp_right_imp_imp x y z)

end ToQuasiImplication

/-- Hardegree's embedding: every `ImplicationAlgebra` is canonically a `QuasiImplicationAlgebra`
with the same implication operation (`imp`). Registered as `@[expose, instance_reducible] def` to
avoid typeclass diamonds. -/
@[expose, instance_reducible]
def toQuasiImplicationAlgebra (A : Type*) [ImplicationAlgebra A] : QuasiImplicationAlgebra A where
  qImp := imp
  qImp_qImp_self := imp_contraction
  qImp_qImp_comm x y z := by
    rw [imp_imp_imp_eq_impSup x y z, imp_imp_imp_eq_impSup y x z, impSup_comm]
  qImp_sup_symm x y := by
    have hx : imp (imp x y) (imp y x) = imp y x := imp_imp_eq_of_impLe (impLe_imp y x) y
    have hy : imp (imp y x) (imp x y) = imp x y := imp_imp_eq_of_impLe (impLe_imp x y) x
    rw [hx, hy, imp_quasi_comm y x]

/-- Evaluation of `qImp` on `ImplicationAlgebra.toQuasiImplicationAlgebra`. -/
@[simp, grind =]
theorem toQuasiImplicationAlgebra_qImp (A : Type*) [ImplicationAlgebra A] (x y : A) :
    @QuasiImplicationAlgebra.qImp A (toQuasiImplicationAlgebra A) x y = imp x y := rfl

end ImplicationAlgebra

namespace BooleanAlgebra

/-- On any `BooleanAlgebra B`, the `QuasiImplicationAlgebra` induced by
`BooleanAlgebra.toImplicationAlgebra` coincides with the Sasaki-hook `QuasiImplicationAlgebra`
induced via `BooleanAlgebra.toComplOrthomodularLattice`. -/
theorem toImplicationAlgebra_toQuasiImplicationAlgebra_eq (B : Type*) [BooleanAlgebra B] :
    @ImplicationAlgebra.toQuasiImplicationAlgebra B (@BooleanAlgebra.toImplicationAlgebra B _) =
      (@ComplOrthomodularLattice.toQuasiImplicationAlgebra B
        (@BooleanAlgebra.toComplOrthomodularLattice B _)) := by
  apply QuasiImplicationAlgebra.ext
  intro x y
  rw [ImplicationAlgebra.toQuasiImplicationAlgebra_qImp,
    ComplOrthomodularLattice.toQuasiImplicationAlgebra_qImp,
    BooleanAlgebra.toImplicationAlgebra_imp, Ortholattice.sasakiHook_def]
  change xᶜ ⊔ y = xᶜ ⊔ (x ⊓ y)
  rw [sup_inf_left, compl_sup_eq_top, top_inf_eq]

end BooleanAlgebra

namespace Ortholattice

section Kalmbach

open scoped Ortholattice

variable {L : Type*} [Ortholattice L]

/-- Kalmbach characterization (2): an ortholattice is orthomodular iff `x ≤ y` and `xᶜ ⊓ y = ⊥`
imply `x = y`. -/
theorem orthomodular_iff_inf_compl_eq_bot_eq :
    (∀ ⦃x y : L⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ)) ↔
      (∀ ⦃x y : L⦄, x ≤ y → xᶜ ⊓ y = ⊥ → x = y) := by
  constructor
  · intro hom x y hxy hbot
    rw [hom hxy, inf_comm, hbot, sup_bot_eq]
  · intro hcancel x y hxy
    refine (hcancel (sup_le hxy inf_le_left) ?_).symm
    rw [compl_sup]
    calc (xᶜ ⊓ (y ⊓ xᶜ)ᶜ) ⊓ y
      _ = (y ⊓ xᶜ) ⊓ (y ⊓ xᶜ)ᶜ := by ac_rfl
      _ = ⊥ := inf_compl_eq_bot _

/-- Kalmbach characterization (3a): an ortholattice is orthomodular iff both
`x ⊔ y = x ⊔ (xᶜ ⊓ (x ⊔ y))` and `x ⊓ y = x ⊓ (xᶜ ⊔ (x ⊓ y))` hold universally. -/
theorem orthomodular_iff_sup_eq_and_inf_eq :
    (∀ ⦃x y : L⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ)) ↔
      (∀ x y : L, x ⊔ y = x ⊔ (xᶜ ⊓ (x ⊔ y))) ∧
      (∀ x y : L, x ⊓ y = x ⊓ (xᶜ ⊔ (x ⊓ y))) := by
  constructor
  · intro hom
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩
    · rw [inf_comm]; exact hom (le_sup_left : x ≤ x ⊔ y)
    · have hdual := orthomodular_iff_dual.mp hom
      rw [sup_comm]; exact hdual (inf_le_left : x ⊓ y ≤ x)
  · rintro ⟨hsup, _⟩ x y hxy
    have h := hsup x y
    rwa [sup_eq_right.mpr hxy, inf_comm] at h

/-- Kalmbach characterization (3): an ortholattice is orthomodular iff at least one of the
equational absorption laws `∀ x y, x ⊔ y = x ⊔ (xᶜ ⊓ (x ⊔ y))` or
`∀ x y, x ⊓ y = x ⊓ (xᶜ ⊔ (x ⊓ y))` holds. -/
theorem orthomodular_iff_sup_or_inf_eq :
    (∀ ⦃x y : L⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ)) ↔
      (∀ x y : L, x ⊔ y = x ⊔ (xᶜ ⊓ (x ⊔ y))) ∨
      (∀ x y : L, x ⊓ y = x ⊓ (xᶜ ⊔ (x ⊓ y))) := by
  constructor
  · intro hom
    exact Or.inl (orthomodular_iff_sup_eq_and_inf_eq.mp hom).1
  · rintro (hsup | hinf) x y hxy
    · have h := hsup x y
      rwa [sup_eq_right.mpr hxy, inf_comm] at h
    · refine (orthomodular_iff_dual (L := L)).mpr (fun u v huv ↦ ?_) hxy
      have h := hinf v u
      rwa [inf_eq_right.mpr huv, sup_comm] at h

private def benzeneSubMap (u v : L) : BenzeneO6 → L
  | .bot => ⊥
  | .a => u
  | .bCompl => v
  | .b => vᶜ
  | .aCompl => uᶜ
  | .top => ⊤

private lemma benzeneSubMap_compl (u v : L) (x : BenzeneO6) :
    benzeneSubMap u v xᶜ = (benzeneSubMap u v x)ᶜ := by
  cases x
  · exact compl_bot.symm
  · rfl
  · exact (compl_compl v).symm
  · rfl
  · exact (compl_compl u).symm
  · exact compl_top.symm

private lemma benzeneSubMap_le_iff (u v : L) (hlt : u < v) (hbot : uᶜ ⊓ v = ⊥) :
    ∀ x y : BenzeneO6, benzeneSubMap u v x ≤ benzeneSubMap u v y ↔ x ≤ y := by
  have huv : u ≤ v := hlt.le
  have hvc_uc : vᶜ ≤ uᶜ := compl_anti huv
  have hu_vc : u ⊓ vᶜ = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_right vᶜ huv).trans (inf_compl_eq_bot v).le)
  have hu_bot : u ≠ ⊥ := fun h ↦ by
    rw [h, compl_bot, top_inf_eq] at hbot
    exact hlt.ne (h.trans hbot.symm)
  have hv_bot : v ≠ ⊥ := fun h ↦ hu_bot (le_bot_iff.mp (h ▸ huv))
  have hv_top : v ≠ ⊤ := fun h ↦ by
    rw [h, inf_top_eq, compl_eq_bot] at hbot
    exact hlt.ne (hbot.trans h.symm)
  have hu_top : u ≠ ⊤ := fun h ↦ hv_top (top_le_iff.mp (h ▸ huv))
  have huc_bot : uᶜ ≠ ⊥ := mt compl_eq_bot.mp hu_top
  have hvc_bot : vᶜ ≠ ⊥ := mt compl_eq_bot.mp hv_top
  have hbot_top : (⊥ : L) ≠ ⊤ := fun h ↦ hu_bot (le_bot_iff.mp (h ▸ le_top))
  have not_le (c d : L) (hc : c ≠ ⊥) (hcd : c ⊓ d = ⊥) : ¬ c ≤ d := fun h ↦
    hc (by rw [← inf_eq_left.mpr h, hcd])
  intro x y
  refine ⟨fun hle ↦ ?_, fun hxy ↦ ?_⟩
  · cases x <;> cases y
    · exact bot_le
    · exact bot_le
    · exact bot_le
    · exact bot_le
    · exact bot_le
    · exact bot_le
    · exact False.elim (hu_bot (le_bot_iff.mp hle))
    · exact le_rfl
    · exact False.elim (not_le u vᶜ hu_bot hu_vc hle)
    · exact (rfl : (BenzeneO6.a ≤ .bCompl))
    · exact False.elim (not_le u uᶜ hu_bot (inf_compl_eq_bot u) hle)
    · exact le_top
    · exact False.elim (hvc_bot (le_bot_iff.mp hle))
    · exact False.elim (not_le vᶜ u hvc_bot (inf_comm u vᶜ ▸ hu_vc) hle)
    · exact le_rfl
    · exact False.elim (not_le vᶜ v hvc_bot (inf_comm v vᶜ ▸ inf_compl_eq_bot v) hle)
    · exact (rfl : (BenzeneO6.b ≤ .aCompl))
    · exact le_top
    · exact False.elim (hv_bot (le_bot_iff.mp hle))
    · exact False.elim (hlt.not_ge hle)
    · exact False.elim (not_le v vᶜ hv_bot (inf_compl_eq_bot v) hle)
    · exact le_rfl
    · exact False.elim (not_le v uᶜ hv_bot (inf_comm uᶜ v ▸ hbot) hle)
    · exact le_top
    · exact False.elim (huc_bot (le_bot_iff.mp hle))
    · exact False.elim (not_le uᶜ u huc_bot (inf_comm u uᶜ ▸ inf_compl_eq_bot u) hle)
    · exact False.elim (hlt.not_ge (compl_le_compl_iff.mp hle))
    · exact False.elim (not_le uᶜ v huc_bot hbot hle)
    · exact le_rfl
    · exact le_top
    · exact False.elim (hbot_top (top_le_iff.mp hle))
    · exact False.elim (hu_top (top_le_iff.mp hle))
    · exact False.elim (hv_bot (compl_eq_top.mp (top_le_iff.mp hle)))
    · exact False.elim (hv_top (top_le_iff.mp hle))
    · exact False.elim (hu_bot (compl_eq_top.mp (top_le_iff.mp hle)))
    · exact le_top
  · cases x <;> cases y
    all_goals first
      | exact bot_le | exact le_top | exact le_rfl | exact huv | exact hvc_uc
      | exact False.elim (by cases hxy)

private lemma benzeneSubMap_sup_eq (u v : L) (hlt : u < v) (hbot : uᶜ ⊓ v = ⊥) :
    ∀ x y : BenzeneO6, benzeneSubMap u v (x ⊔ y) = benzeneSubMap u v x ⊔ benzeneSubMap u v y := by
  have huv : u ≤ v := hlt.le
  have hvc_uc : vᶜ ≤ uᶜ := compl_anti huv
  have hu_vc_top : u ⊔ vᶜ = ⊤ := by
    have h1 := congrArg Compl.compl hbot
    rw [compl_inf, compl_compl, compl_bot, sup_comm] at h1
    exact sup_comm vᶜ u ▸ h1
  have huc_v_top : uᶜ ⊔ v = ⊤ := by
    have hu_vc : u ⊓ vᶜ = ⊥ :=
      le_bot_iff.mp ((inf_le_inf_right vᶜ huv).trans (inf_compl_eq_bot v).le)
    have h1 := congrArg Compl.compl hu_vc
    rw [compl_inf, compl_compl, compl_bot] at h1
    exact h1
  intro x y
  have hsup (x₀ y₀ : BenzeneO6) :
      benzeneSubMap u v (x₀ ⊔ y₀) = benzeneSubMap u v x₀ ⊔ benzeneSubMap u v y₀ := by
    cases x₀ <;> cases y₀
    · change ⊥ = ⊥ ⊔ ⊥; exact (bot_sup_eq _).symm
    · change u = ⊥ ⊔ u; exact (bot_sup_eq _).symm
    · change vᶜ = ⊥ ⊔ vᶜ; exact (bot_sup_eq _).symm
    · change v = ⊥ ⊔ v; exact (bot_sup_eq _).symm
    · change uᶜ = ⊥ ⊔ uᶜ; exact (bot_sup_eq _).symm
    · change ⊤ = ⊥ ⊔ ⊤; exact (bot_sup_eq _).symm
    · change u = u ⊔ ⊥; exact (sup_bot_eq _).symm
    · change u = u ⊔ u; exact (sup_idem _).symm
    · change ⊤ = u ⊔ vᶜ; exact hu_vc_top.symm
    · change v = u ⊔ v; exact (sup_eq_right.mpr huv).symm
    · change ⊤ = u ⊔ uᶜ; exact (sup_compl_eq_top u).symm
    · change ⊤ = u ⊔ ⊤; exact (sup_top_eq _).symm
    · change vᶜ = vᶜ ⊔ ⊥; exact (sup_bot_eq _).symm
    · change ⊤ = vᶜ ⊔ u; exact (sup_comm u vᶜ ▸ hu_vc_top).symm
    · change vᶜ = vᶜ ⊔ vᶜ; exact (sup_idem _).symm
    · change ⊤ = vᶜ ⊔ v; exact (compl_sup_eq_top v).symm
    · change uᶜ = vᶜ ⊔ uᶜ; exact (sup_eq_right.mpr hvc_uc).symm
    · change ⊤ = vᶜ ⊔ ⊤; exact (sup_top_eq _).symm
    · change v = v ⊔ ⊥; exact (sup_bot_eq _).symm
    · change v = v ⊔ u; exact (sup_eq_left.mpr huv).symm
    · change ⊤ = v ⊔ vᶜ; exact (sup_compl_eq_top v).symm
    · change v = v ⊔ v; exact (sup_idem _).symm
    · change ⊤ = v ⊔ uᶜ; exact (sup_comm uᶜ v ▸ huc_v_top).symm
    · change ⊤ = v ⊔ ⊤; exact (sup_top_eq _).symm
    · change uᶜ = uᶜ ⊔ ⊥; exact (sup_bot_eq _).symm
    · change ⊤ = uᶜ ⊔ u; exact (compl_sup_eq_top u).symm
    · change uᶜ = uᶜ ⊔ vᶜ; exact (sup_eq_left.mpr hvc_uc).symm
    · change ⊤ = uᶜ ⊔ v; exact huc_v_top.symm
    · change uᶜ = uᶜ ⊔ uᶜ; exact (sup_idem _).symm
    · change ⊤ = uᶜ ⊔ ⊤; exact (sup_top_eq _).symm
    · change ⊤ = ⊤ ⊔ ⊥; exact (top_sup_eq _).symm
    · change ⊤ = ⊤ ⊔ u; exact (top_sup_eq _).symm
    · change ⊤ = ⊤ ⊔ vᶜ; exact (top_sup_eq _).symm
    · change ⊤ = ⊤ ⊔ v; exact (top_sup_eq _).symm
    · change ⊤ = ⊤ ⊔ uᶜ; exact (top_sup_eq _).symm
    · change ⊤ = ⊤ ⊔ ⊤; exact (top_sup_eq _).symm
  exact hsup x y

private lemma benzeneSubMap_inf_eq (u v : L) (hlt : u < v) (hbot : uᶜ ⊓ v = ⊥) :
    ∀ x y : BenzeneO6, benzeneSubMap u v (x ⊓ y) = benzeneSubMap u v x ⊓ benzeneSubMap u v y := by
  intro x y
  apply compl_inj.mp
  rw [← benzeneSubMap_compl, compl_inf, compl_inf,
    benzeneSubMap_sup_eq u v hlt hbot xᶜ yᶜ, benzeneSubMap_compl, benzeneSubMap_compl]

private def benzeneSubEmbedding (u v : L) (hlt : u < v) (hbot : uᶜ ⊓ v = ⊥) : BenzeneO6 →ₒ L where
  toFun := benzeneSubMap u v
  map_sup' := benzeneSubMap_sup_eq u v hlt hbot
  map_inf' := benzeneSubMap_inf_eq u v hlt hbot
  map_top' := rfl
  map_bot' := rfl
  map_compl' := benzeneSubMap_compl u v

private lemma benzeneSubEmbedding_injective (u v : L) (hlt : u < v) (hbot : uᶜ ⊓ v = ⊥) :
    Function.Injective (benzeneSubEmbedding u v hlt hbot) := fun x y hxy ↦
  le_antisymm ((benzeneSubMap_le_iff u v hlt hbot x y).mp hxy.le)
    ((benzeneSubMap_le_iff u v hlt hbot y x).mp hxy.ge)

/-- Kalmbach characterization (4a): an ortholattice is orthomodular iff it admits no injective
ortholattice homomorphism from `BenzeneO6`. -/
theorem orthomodular_iff_not_exists_injective_benzeneO6 :
    (∀ ⦃x y : L⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ)) ↔
      ¬ ∃ f : BenzeneO6 →ₒ L, Function.Injective f := by
  constructor
  · intro hom ⟨f, hfinj⟩
    have hab : (BenzeneO6.a : BenzeneO6) ≤ .bCompl := rfl
    have heq : f .bCompl = f .a ⊔ (f .bCompl ⊓ (f .a)ᶜ) := hom (f.mono hab)
    rw [← f.map_compl, ← map_inf, ← map_sup] at heq
    have hcalc : (BenzeneO6.a ⊔ (BenzeneO6.bCompl ⊓ BenzeneO6.aᶜ)) = .a := by decide
    rw [hcalc] at heq
    exact (by decide : (BenzeneO6.bCompl : BenzeneO6) ≠ .a) (hfinj heq)
  · intro hno
    rw [orthomodular_iff_inf_compl_eq_bot_eq]
    intro u v huv hbot
    by_contra hne
    exact hno ⟨benzeneSubEmbedding u v (lt_of_le_of_ne huv hne) hbot,
      benzeneSubEmbedding_injective u v (lt_of_le_of_ne huv hne) hbot⟩

/-- Kalmbach characterization (4b): an ortholattice is orthomodular iff it contains no
`Subortholattice` isomorphic (`≃ₒ`) to `BenzeneO6`. -/
theorem orthomodular_iff_not_exists_subortholattice_benzeneO6 :
    (∀ ⦃x y : L⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ)) ↔
      ¬ ∃ S : Subortholattice L, Nonempty (S ≃ₒ BenzeneO6) := by
  rw [orthomodular_iff_not_exists_injective_benzeneO6]
  refine ⟨fun hno ⟨S, ⟨e⟩⟩ ↦ hno ⟨S.subtype.comp e.symm.toOrtholatticeHom, ?_⟩,
    fun hno ⟨f, hfinj⟩ ↦ hno ⟨f.range, ⟨(f.equivRange hfinj).symm⟩⟩⟩
  exact S.subtype_injective.comp e.symm.injective

end Kalmbach

end Ortholattice

namespace BenzeneO6

/-- Sharpness witness for Kalmbach's equational characterization (3): the *pointwise* disjunction
of the two orthomodularity equations actually holds everywhere in the non-orthomodular lattice
`BenzeneO6`, showing that universal quantification must wrap each equation separately. -/
theorem pointwise_kalmbach_disj_holds :
    ∀ x y : BenzeneO6,
      x ⊔ y = x ⊔ (xᶜ ⊓ (x ⊔ y)) ∨ x ⊓ y = x ⊓ (xᶜ ⊔ (x ⊓ y)) := by
  intro x y
  cases x <;> cases y <;> decide

end BenzeneO6

end
