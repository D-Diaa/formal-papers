module

public import PaperLib.Algebra.Universal.RelationAlgebra.Basic
public import PaperLib.Data.Rel.FreydAllegoryRiguet
public import Mathlib.Basic.Rel
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.Order.Hom.Basic

import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Quot
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Disjoint
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Hom.Lattice
import Mathlib.Tactic.ApplyFun
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Cases
import Mathlib.Tactic.Choose
import Mathlib.Tactic.CongrM
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Push
import Mathlib.Tactic.Set

/-!
# Tarski Relation Algebras, Schröder–Dedekind Residuals, and Riguet Partial Equivalences

This module develops Tarski relation algebra theory on canonical `PaperLib.RelationAlgebra`,
`RelationAlgebra.IsSimple`, and `FullRelAlgebra`
(`PaperLib.Algebra.Universal.RelationAlgebra.Basic`), proving:
1. Minimal Schröder–Peirce axiomatization (`relationAlgebraOfSchroder`), three-way Peirce/Schröder
   equivalences, symmetric Dedekind modular laws, abstract residuals
   `tarskiLeftRes`/`tarskiRightRes` with Galois connections and currying, right-ideal & subidentity
   restriction laws, simplicity dichotomy, concrete model `relRelationAlgebra` and
   `relToFullRelOrderIso : Rel α α ≃o FullRelAlgebra α` with `[Nonempty α]` simplicity
   sharpness (`not_isSimple_fullRelAlgebra_empty`, `isSimple_bool`,
   `isSimple_fullRelAlgebra_fin2`), and bridges to `SetRel` and `twoBlockFin4SetRel`.
2. Heterogeneous `SetRel` Schröder–Dedekind laws (`setRel_schroder_left_iff`,
   `setRel_schroder_right_iff`, `rel_schroderEquivalences_dedekindModular`),
   left/right residuals, symmetric quotients, weakest liberal preconditions (`SetRel.core`), and
   Hoare triples (`rel_leftRightResidual_galoisDivision_simp`).
3. Functional/map classes and Riguet's difunctional theorem via explicit `PartialEquiv` quotient
   representations and finite witnesses (`rel_difunctionalRiguet_partialEquiv`).
All proofs use only standard Lean axioms.
-/

public section

namespace PaperLib.Data.Rel.SchroderDedekindResidual

open PaperLib
open scoped SetRel

universe u v w u₁

/-! ### Part I: Abstract Relation Algebras (on `PaperLib.RelationAlgebra`) and Concrete Models -/

section MinimalSchroderBuilder

/-- Construct a canonical `PaperLib.RelationAlgebra R` from Tarski's minimal Schröder–Peirce
axiomatization (`star_sup`, `star_mul`, `star_involutive`, and `schroder_disjoint_iff`),
deriving left join-distributivity `sup_mul` and right Peirce law `inf_mul_eq_bot_iff`. -/
@[expose, instance_reducible]
def relationAlgebraOfSchroder (R : Type u) [BooleanAlgebra R] [Monoid R] [Star R]
    (hstar_sup : ∀ a b : R, star (a ⊔ b) = star a ⊔ star b)
    (hstar_mul : ∀ a b : R, star (a * b) = star b * star a)
    (hstar_inv : ∀ a : R, star (star a) = a)
    (hschroder : ∀ a b c : R, a * b ⊓ c = ⊥ ↔ star a * c ⊓ b = ⊥) :
    RelationAlgebra R :=
  have hstar_mono : ∀ {a b : R}, a ≤ b → star a ≤ star b := fun h => by
    rw [← sup_eq_right] at h ⊢; rw [← hstar_sup, h]
  have hstar_inj : ∀ {a b : R}, star a = star b → a = b := fun h => by
    simpa only [hstar_inv] using congrArg star h
  have hstar_bot : star (⊥ : R) = ⊥ :=
    le_bot_iff.mp <| by simpa only [hstar_inv] using hstar_mono (bot_le : (⊥ : R) ≤ star ⊥)
  have hstar_inf : ∀ a b : R, star (a ⊓ b) = star a ⊓ star b := fun a b => le_antisymm
    (le_inf (hstar_mono inf_le_left) (hstar_mono inf_le_right)) <| by
      have ha : star (star a ⊓ star b) ≤ a := by
        simpa only [hstar_inv] using hstar_mono (inf_le_left : star a ⊓ star b ≤ star a)
      have hb : star (star a ⊓ star b) ≤ b := by
        simpa only [hstar_inv] using hstar_mono (inf_le_right : star a ⊓ star b ≤ star b)
      simpa only [hstar_inv] using hstar_mono (le_inf ha hb)
  have hschroder_right : ∀ a b c : R, a * b ⊓ c = ⊥ ↔ c * star b ⊓ a = ⊥ := fun a b c => by
    have h1 : a * b ⊓ c = ⊥ ↔ star (a * b ⊓ c) = ⊥ :=
      ⟨fun h => by rw [h, hstar_bot], fun h => hstar_inj (by rw [h, hstar_bot])⟩
    have h2 : b * star c ⊓ star a = ⊥ ↔ star (b * star c ⊓ star a) = ⊥ :=
      ⟨fun h => by rw [h, hstar_bot], fun h => hstar_inj (by rw [h, hstar_bot])⟩
    rw [h1, hstar_inf, hstar_mul, hschroder, hstar_inv, h2, hstar_inf, hstar_mul, hstar_inv,
      hstar_inv]
  have hmul_le_right : ∀ a b c : R, a * b ≤ c ↔ a ≤ (cᶜ * star b)ᶜ := fun a b c => by
    rw [← sdiff_eq_bot_iff, sdiff_eq, hschroder_right, inf_comm, ← sdiff_eq_bot_iff, sdiff_eq,
      compl_compl]
  { toBooleanAlgebra := inferInstance
    toMonoid := inferInstance
    toStar := inferInstance
    star_involutive := hstar_inv, star_mul := hstar_mul, star_sup := hstar_sup
    sup_mul := fun a b z => le_antisymm
      (by rw [hmul_le_right, sup_le_iff, ← hmul_le_right, ← hmul_le_right]; exact ⟨le_sup_left,
        le_sup_right⟩)
      (by rw [sup_le_iff, hmul_le_right, hmul_le_right, ← sup_le_iff, ← hmul_le_right])
    inf_mul_eq_bot_iff := fun x y z => by
      rw [inf_comm x (y * z), inf_comm y (x * star z)]; exact hschroder_right y z x }

theorem relationAlgebraOfSchroder_ops (R : Type u) [BooleanAlgebra R] [Monoid R] [Star R]
    (hstar_sup : ∀ a b : R, star (a ⊔ b) = star a ⊔ star b)
    (hstar_mul : ∀ a b : R, star (a * b) = star b * star a)
    (hstar_inv : ∀ a : R, star (star a) = a)
    (hschroder : ∀ a b c : R, a * b ⊓ c = ⊥ ↔ star a * c ⊓ b = ⊥) (a b : R) :
    let inst := relationAlgebraOfSchroder R hstar_sup hstar_mul hstar_inv hschroder
    inst.toMonoid.mul a b = a * b ∧ inst.toStar.star a = star a ∧ inst.toMonoid.one = (1 : R) :=
  ⟨rfl, rfl, rfl⟩

end MinimalSchroderBuilder

section AbstractTarski

variable {R : Type u} [RelationAlgebra R]

/-- Three-way Peirce equivalence in any `RelationAlgebra`. -/
theorem tarskiRel_peirce_iff (a b c : R) :
    (a * b ⊓ c = ⊥ ↔ star a * c ⊓ b = ⊥) ∧ (star a * c ⊓ b = ⊥ ↔ c * star b ⊓ a = ⊥) := by
  have hL : a * b ⊓ c = ⊥ ↔ star a * c ⊓ b = ⊥ := by
    rw [inf_comm (a * b) c, inf_comm (star a * c) b]
    exact RelationAlgebra.inf_mul_eq_bot_iff_left c a b
  have hR : a * b ⊓ c = ⊥ ↔ c * star b ⊓ a = ⊥ := by
    rw [inf_comm (a * b) c, inf_comm (c * star b) a]
    exact RelationAlgebra.inf_mul_eq_bot_iff c a b
  exact ⟨hL, hL.symm.trans hR⟩

/-- Three-way Schröder equivalence in any `RelationAlgebra`. -/
theorem tarskiRel_schroder_le_iff (a b c : R) :
    (a * b ≤ c ↔ star a * cᶜ ≤ bᶜ) ∧ (star a * cᶜ ≤ bᶜ ↔ cᶜ * star b ≤ aᶜ) := by
  have hL : a * b ≤ c ↔ star a * cᶜ ≤ bᶜ := by
    rw [RelationAlgebra.mul_le_iff_le_compl_star_mul_compl, le_compl_iff_le_compl]
  have hR : a * b ≤ c ↔ cᶜ * star b ≤ aᶜ := by
    rw [RelationAlgebra.mul_le_iff_le_compl_mul_compl_star, le_compl_iff_le_compl]
  exact ⟨hL, hL.symm.trans hR⟩

@[simp] theorem tarskiRel_top_mul_top : (⊤ : R) * ⊤ = ⊤ :=
  top_unique <| (mul_one (⊤ : R)).symm.le.trans (RelationAlgebra.mul_mono_right le_top)

/-- Left one-sided Dedekind modular law in any `RelationAlgebra`. -/
theorem tarskiRel_dedekind_left (a b c : R) : a * b ⊓ c ≤ (a ⊓ c * star b) * b := by
  have hsplit : a = a ⊓ c * star b ⊔ a ⊓ (c * star b)ᶜ := by rw [← sdiff_eq, sup_inf_sdiff]
  have hbot : (a ⊓ (c * star b)ᶜ) * b ⊓ c = ⊥ := by
    rw [← le_bot_iff]
    calc
      (a ⊓ (c * star b)ᶜ) * b ⊓ c ≤ (c * star b)ᶜ * b ⊓ c :=
        inf_le_inf_right c (RelationAlgebra.mul_mono_left inf_le_right)
      _ = ⊥ := by
        rw [(tarskiRel_peirce_iff (c * star b)ᶜ b c).1.trans
          (tarskiRel_peirce_iff (c * star b)ᶜ b c).2, inf_compl_eq_bot']
  calc
    a * b ⊓ c = ((a ⊓ c * star b) ⊔ (a ⊓ (c * star b)ᶜ)) * b ⊓ c := by nth_rw 1 [hsplit]
    _ = ((a ⊓ c * star b) * b ⊓ c) ⊔ ((a ⊓ (c * star b)ᶜ) * b ⊓ c) := by
      rw [RelationAlgebra.sup_mul, inf_sup_right]
    _ = (a ⊓ c * star b) * b ⊓ c := by rw [hbot, sup_bot_eq]
    _ ≤ (a ⊓ c * star b) * b := inf_le_left

/-- Right one-sided Dedekind modular law in any `RelationAlgebra`. -/
theorem tarskiRel_dedekind_right (a b c : R) : a * b ⊓ c ≤ a * (b ⊓ star a * c) := by
  have h := RelationAlgebra.star_mono (tarskiRel_dedekind_left (star b) (star a) (star c))
  simpa only [RelationAlgebra.star_inf, star_mul, star_star] using h

/-- Symmetric Dedekind modular law in any `RelationAlgebra`. -/
theorem tarskiRel_dedekind_modular (a b c : R) :
    a * b ⊓ c ≤ (a ⊓ c * star b) * (b ⊓ star a * c) := by
  have h1 : a * b ⊓ c ≤ (a ⊓ c * star b) * b ⊓ c :=
    le_inf (tarskiRel_dedekind_left a b c) inf_le_right
  have hstar : star (a ⊓ c * star b) ≤ star a := RelationAlgebra.star_mono inf_le_left
  exact h1.trans ((tarskiRel_dedekind_right (a ⊓ c * star b) b c).trans
    (RelationAlgebra.mul_mono_right (inf_le_inf_left b (RelationAlgebra.mul_mono_left hstar))))

theorem tarskiRel_dedekind_modular_eq (a b c : R) :
    a * b ⊓ c = (a ⊓ c * star b) * (b ⊓ star a * c) ⊓ c :=
  le_antisymm (le_inf (tarskiRel_dedekind_modular a b c) inf_le_right)
    (inf_le_inf_right c (RelationAlgebra.mul_mono inf_le_left inf_le_left))

/-- Abstract left residual `tarskiLeftRes a c := (star a * cᶜ)ᶜ` in a `RelationAlgebra`. -/
def tarskiLeftRes (a c : R) : R := (star a * cᶜ)ᶜ
theorem tarskiLeftRes_def (a c : R) : tarskiLeftRes a c = (star a * cᶜ)ᶜ := by rfl

/-- Abstract right residual `tarskiRightRes c b := (cᶜ * star b)ᶜ` in a `RelationAlgebra`. -/
def tarskiRightRes (c b : R) : R := (cᶜ * star b)ᶜ
theorem tarskiRightRes_def (c b : R) : tarskiRightRes c b = (cᶜ * star b)ᶜ := by rfl

theorem tarskiRel_mul_le_iff_le_leftRes (a b c : R) :
    a * b ≤ c ↔ b ≤ tarskiLeftRes a c :=
  RelationAlgebra.mul_le_iff_le_compl_star_mul_compl a b c

theorem tarskiRel_mul_le_iff_le_rightRes (a b c : R) :
    a * b ≤ c ↔ a ≤ tarskiRightRes c b :=
  RelationAlgebra.mul_le_iff_le_compl_mul_compl_star a b c

theorem tarskiRel_galoisConnection_leftRes (a : R) :
    GaloisConnection (fun b : R => a * b) (tarskiLeftRes a) :=
  fun b c => tarskiRel_mul_le_iff_le_leftRes a b c

theorem tarskiRel_galoisConnection_rightRes (b : R) :
    GaloisConnection (fun a : R => a * b) (fun c : R => tarskiRightRes c b) :=
  fun a c => tarskiRel_mul_le_iff_le_rightRes a b c

@[simp] theorem tarskiLeftRes_one (c : R) : tarskiLeftRes (1 : R) c = c := by
  simp only [tarskiLeftRes_def, RelationAlgebra.star_one, one_mul, compl_compl]
@[simp] theorem tarskiRightRes_one (c : R) : tarskiRightRes c (1 : R) = c := by
  simp only [tarskiRightRes_def, RelationAlgebra.star_one, mul_one, compl_compl]
@[simp] theorem tarskiLeftRes_top (a : R) : tarskiLeftRes a (⊤ : R) = ⊤ := by
  simp only [tarskiLeftRes_def, compl_top, RelationAlgebra.mul_bot, compl_bot]
@[simp] theorem tarskiRightRes_top (b : R) : tarskiRightRes (⊤ : R) b = ⊤ := by
  simp only [tarskiRightRes_def, compl_top, RelationAlgebra.bot_mul, compl_bot]
@[simp] theorem tarskiLeftRes_bot_left (c : R) : tarskiLeftRes (⊥ : R) c = ⊤ := by
  simp only [tarskiLeftRes_def, RelationAlgebra.star_bot, RelationAlgebra.bot_mul, compl_bot]
@[simp] theorem tarskiRightRes_bot_right (c : R) : tarskiRightRes c (⊥ : R) = ⊤ := by
  simp only [tarskiRightRes_def, RelationAlgebra.star_bot, RelationAlgebra.mul_bot, compl_bot]

theorem tarskiLeftRes_mul (a b c : R) :
    tarskiLeftRes (a * b) c = tarskiLeftRes b (tarskiLeftRes a c) := le_antisymm
  (by rw [← tarskiRel_mul_le_iff_le_leftRes, ← tarskiRel_mul_le_iff_le_leftRes, ← mul_assoc]
      exact (tarskiRel_galoisConnection_leftRes (a * b)).l_u_le c)
  (by rw [← tarskiRel_mul_le_iff_le_leftRes, mul_assoc,
        tarskiRel_mul_le_iff_le_leftRes, tarskiRel_mul_le_iff_le_leftRes])

theorem tarskiRightRes_mul (a b c : R) :
    tarskiRightRes c (a * b) = tarskiRightRes (tarskiRightRes c b) a := le_antisymm
  (by rw [← tarskiRel_mul_le_iff_le_rightRes, ← tarskiRel_mul_le_iff_le_rightRes, mul_assoc]
      exact (tarskiRel_galoisConnection_rightRes (a * b)).l_u_le c)
  (by rw [← tarskiRel_mul_le_iff_le_rightRes, ← mul_assoc,
        tarskiRel_mul_le_iff_le_rightRes, tarskiRel_mul_le_iff_le_rightRes])

theorem tarskiLeftRes_rightRes_assoc (a b c : R) :
    tarskiRightRes (tarskiLeftRes a c) b = tarskiLeftRes a (tarskiRightRes c b) := le_antisymm
  (by rw [← tarskiRel_mul_le_iff_le_leftRes, ← tarskiRel_mul_le_iff_le_rightRes, mul_assoc,
        tarskiRel_mul_le_iff_le_leftRes, tarskiRel_mul_le_iff_le_rightRes])
  (by rw [← tarskiRel_mul_le_iff_le_rightRes, ← tarskiRel_mul_le_iff_le_leftRes, ← mul_assoc,
        tarskiRel_mul_le_iff_le_rightRes, tarskiRel_mul_le_iff_le_leftRes])

theorem tarskiRel_star_leftRes (a c : R) :
    star (tarskiLeftRes a c) = tarskiRightRes (star c) (star a) := by
  simp only [tarskiLeftRes_def, tarskiRightRes_def, RelationAlgebra.star_compl, star_mul, star_star]
theorem tarskiRel_star_rightRes (c b : R) :
    star (tarskiRightRes c b) = tarskiLeftRes (star b) (star c) := by
  simp only [tarskiRightRes_def, tarskiLeftRes_def, RelationAlgebra.star_compl, star_mul, star_star]

theorem tarskiRel_le_mul_top (a : R) : a ≤ a * ⊤ :=
  (mul_one a).symm.le.trans (RelationAlgebra.mul_mono_right le_top)
theorem tarskiRel_le_top_mul (a : R) : a ≤ ⊤ * a :=
  (one_mul a).symm.le.trans (RelationAlgebra.mul_mono_left le_top)
@[simp] theorem tarskiRel_mul_top_eq_bot_iff {a : R} : a * ⊤ = ⊥ ↔ a = ⊥ :=
  ⟨fun h => le_bot_iff.mp ((tarskiRel_le_mul_top a).trans h.le),
    fun h => by rw [h, RelationAlgebra.bot_mul]⟩
@[simp] theorem tarskiRel_top_mul_eq_bot_iff {a : R} : ⊤ * a = ⊥ ↔ a = ⊥ :=
  ⟨fun h => le_bot_iff.mp ((tarskiRel_le_top_mul a).trans h.le),
    fun h => by rw [h, RelationAlgebra.mul_bot]⟩

/-- Right ideals (`v * ⊤ = v`) are closed under Boolean complementation. -/
theorem tarskiRel_rightIdeal_compl {v : R} (hv : v * ⊤ = v) : vᶜ * ⊤ = vᶜ := by
  apply le_antisymm _ (tarskiRel_le_mul_top vᶜ)
  have h : v * ⊤ ≤ v := hv.le
  rwa [(tarskiRel_schroder_le_iff v ⊤ v).1.trans (tarskiRel_schroder_le_iff v ⊤ v).2,
    RelationAlgebra.star_top] at h

/-- Vector absorption: if `v * ⊤ = v`, then `x * ⊤ ⊓ v = (x ⊓ v) * ⊤`. -/
theorem tarskiRel_rightIdeal_inf_mul_top {v : R} (hv : v * ⊤ = v) (x : R) :
    x * ⊤ ⊓ v = (x ⊓ v) * ⊤ := le_antisymm
  (by simpa only [RelationAlgebra.star_top, hv] using tarskiRel_dedekind_left x (⊤ : R) v)
  (le_inf (RelationAlgebra.mul_mono_left inf_le_left)
    ((RelationAlgebra.mul_mono_left inf_le_right).trans hv.le))

/-- For a subidentity `a ≤ 1`, left multiplication restricts to `a * b = a * ⊤ ⊓ b`. -/
theorem tarskiRel_subid_mul_eq {a : R} (ha : a ≤ 1) (b : R) : a * b = a * ⊤ ⊓ b := le_antisymm
  (le_inf (RelationAlgebra.mul_mono_right le_top)
    ((RelationAlgebra.mul_mono_left ha).trans (one_mul b).le))
  (calc a * ⊤ ⊓ b ≤ a * (⊤ ⊓ star a * b) := tarskiRel_dedekind_right a (⊤ : R) b
    _ ≤ a * (star a * b) := RelationAlgebra.mul_mono_right inf_le_right
    _ = (a * a) * b := by rw [← mul_assoc, RelationAlgebra.star_eq_self_of_le_one ha]
    _ = a * b := by rw [RelationAlgebra.mul_self_of_le_one ha])

/-- For a subidentity `a ≤ 1`, right multiplication restricts to `b * a = b ⊓ ⊤ * a`. -/
theorem tarskiRel_mul_subid_eq {a : R} (ha : a ≤ 1) (b : R) : b * a = b ⊓ ⊤ * a := by
  have h := congrArg star (tarskiRel_subid_mul_eq ha (star b))
  simpa only [star_mul, RelationAlgebra.star_inf, RelationAlgebra.star_top, star_star,
    RelationAlgebra.star_eq_self_of_le_one ha, inf_comm] using h

theorem tarskiRel_ideal_bot_or_top [RelationAlgebra.IsSimple R] {a : R}
    (h1 : ⊤ * a = a) (h2 : a * ⊤ = a) : a = ⊥ ∨ a = ⊤ := by
  by_cases ha : a = ⊥
  · exact Or.inl ha
  · right; have hr := RelationAlgebra.IsSimple.top_mul_mul_top ha; rwa [h1, h2] at hr

theorem tarskiRel_rightIdeal_mul_eq_bot_iff [RelationAlgebra.IsSimple R]
    {v : R} (hv : v * ⊤ = v) (w : R) : v * w = ⊥ ↔ v = ⊥ ∨ w = ⊥ := by
  refine ⟨fun hvw => ?_, ?_⟩
  · by_cases hv0 : v = ⊥
    · exact Or.inl hv0
    · right
      have hsne : star v ≠ ⊥ := mt RelationAlgebra.star_eq_bot_iff.mp hv0
      have htop_star : (⊤ : R) * star v = star v := by
        rw [← RelationAlgebra.star_top (α := R), ← star_mul, hv]
      have hstar_top : star v * ⊤ = ⊤ := by
        rw [← htop_star]; exact RelationAlgebra.IsSimple.top_mul_mul_top hsne
      have hdisj : v * w ⊓ ⊤ = ⊥ := by rw [hvw, bot_inf_eq]
      rwa [(tarskiRel_peirce_iff v w ⊤).1, hstar_top, top_inf_eq] at hdisj
  · rintro (rfl | rfl)
    · exact RelationAlgebra.bot_mul w
    · exact RelationAlgebra.mul_bot v

end AbstractTarski

section ConcreteTarskiModels

/-- Canonical `PaperLib.RelationAlgebra` structure on `Rel α α` built via
`relationAlgebraOfSchroder` (kept as an explicit `@[expose, instance_reducible] def` rather than a
global instance). -/
@[expose, instance_reducible]
def relRelationAlgebra (α : Type u) : RelationAlgebra (Rel α α) :=
  let _ : Monoid (Rel α α) :=
    { mul := PaperLib.Data.Rel.FreydAllegoryRiguet.relComp
      one := PaperLib.Data.Rel.FreydAllegoryRiguet.relId α
      mul_assoc := PaperLib.Data.Rel.FreydAllegoryRiguet.relComp_assoc
      one_mul := PaperLib.Data.Rel.FreydAllegoryRiguet.relId_relComp
      mul_one := PaperLib.Data.Rel.FreydAllegoryRiguet.relComp_relId }
  let _ : Star (Rel α α) := ⟨PaperLib.Data.Rel.FreydAllegoryRiguet.relConv⟩
  relationAlgebraOfSchroder (Rel α α)
    PaperLib.Data.Rel.FreydAllegoryRiguet.relConv_sup
    PaperLib.Data.Rel.FreydAllegoryRiguet.relConv_relComp
    PaperLib.Data.Rel.FreydAllegoryRiguet.relConv_relConv
    fun R S T => by
      change PaperLib.Data.Rel.FreydAllegoryRiguet.relComp R S ⊓ T = ⊥ ↔
        PaperLib.Data.Rel.FreydAllegoryRiguet.relComp
          (PaperLib.Data.Rel.FreydAllegoryRiguet.relConv R) T ⊓ S = ⊥
      constructor <;> intro h <;> funext x z <;> apply propext
      · change (PaperLib.Data.Rel.FreydAllegoryRiguet.relComp
          (PaperLib.Data.Rel.FreydAllegoryRiguet.relConv R) T x z ∧ S x z) ↔ False
        rw [PaperLib.Data.Rel.FreydAllegoryRiguet.relComp_apply]
        refine ⟨fun ⟨⟨a, har, hac⟩, hbc⟩ => ?_, False.elim⟩
        rw [PaperLib.Data.Rel.FreydAllegoryRiguet.relConv_apply] at har
        have h0 := congrFun (congrFun h a) z
        simp only [Pi.inf_apply, Pi.bot_apply, inf_Prop_eq] at h0
        exact of_eq_false h0
          ⟨(PaperLib.Data.Rel.FreydAllegoryRiguet.relComp_apply R S a z).mpr ⟨x, har, hbc⟩, hac⟩
      · change (PaperLib.Data.Rel.FreydAllegoryRiguet.relComp R S x z ∧ T x z) ↔ False
        rw [PaperLib.Data.Rel.FreydAllegoryRiguet.relComp_apply]
        refine ⟨fun ⟨⟨b, hab, hbc⟩, hac⟩ => ?_, False.elim⟩
        have h0 := congrFun (congrFun h b) z
        simp only [Pi.inf_apply, Pi.bot_apply, inf_Prop_eq] at h0
        exact of_eq_false h0
          ⟨(PaperLib.Data.Rel.FreydAllegoryRiguet.relComp_apply _ T b z).mpr
            ⟨x, (PaperLib.Data.Rel.FreydAllegoryRiguet.relConv_apply R b x).mpr hab, hac⟩, hbc⟩

theorem relRelationAlgebra_ops (α : Type u) (R S : Rel α α) :
    (relRelationAlgebra α).toMonoid.mul R S = PaperLib.Data.Rel.FreydAllegoryRiguet.relComp R S ∧
    (relRelationAlgebra α).toStar.star R = PaperLib.Data.Rel.FreydAllegoryRiguet.relConv R ∧
    (relRelationAlgebra α).toMonoid.one = PaperLib.Data.Rel.FreydAllegoryRiguet.relId α :=
  ⟨rfl, rfl, rfl⟩

theorem nontrivial_rel_iff (α : Type u) : Nontrivial (Rel α α) ↔ Nonempty α := by
  refine ⟨fun ⟨⟨R, S, hRS⟩⟩ => ?_, fun ⟨a₀⟩ => ⟨⟨⊤, ⊥, fun h => ?_⟩⟩⟩
  · by_contra hne; rw [not_nonempty_iff] at hne
    exact hRS (funext fun a => IsEmpty.elim hne a)
  · exact show (⊥ : Rel α α) a₀ a₀ from h ▸ (trivial : (⊤ : Rel α α) a₀ a₀)

theorem isSimple_relRelationAlgebra (α : Type u) [Nonempty α] :
    @RelationAlgebra.IsSimple (Rel α α) (relRelationAlgebra α) :=
  let _ := relRelationAlgebra α
  { toNontrivial := (nontrivial_rel_iff α).mpr ‹Nonempty α›
    top_mul_mul_top := fun {R} hR => le_antisymm le_top fun x y _ => by
      have hex : ∃ a b, R a b := by
        by_contra hne; apply hR; funext a b; apply propext
        exact ⟨fun hab => absurd ⟨a, b, hab⟩ hne, False.elim⟩
      rcases hex with ⟨a, b, hab⟩
      change PaperLib.Data.Rel.FreydAllegoryRiguet.relComp
        (PaperLib.Data.Rel.FreydAllegoryRiguet.relComp ⊤ R) ⊤ x y
      rw [PaperLib.Data.Rel.FreydAllegoryRiguet.relComp_apply]
      exact ⟨b, (PaperLib.Data.Rel.FreydAllegoryRiguet.relComp_apply _ _ _ _).mpr ⟨a, trivial, hab⟩,
        trivial⟩ }

theorem not_isSimple_relRelationAlgebra_empty :
    ¬ @RelationAlgebra.IsSimple (Rel Empty Empty) (relRelationAlgebra Empty) := by
  intro h
  let _ := relRelationAlgebra Empty
  have hnt : Nontrivial (Rel Empty Empty) := h.toNontrivial
  exact isEmptyElim ((nontrivial_rel_iff Empty).mp hnt).some

/-- Order and relation-algebra isomorphism `Rel α α ≃o FullRelAlgebra α`. -/
@[expose] def relToFullRelOrderIso (α : Type u) : Rel α α ≃o FullRelAlgebra α where
  toFun R := FullRelAlgebra.ofSetRel (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel R)
  invFun R := PaperLib.Data.Rel.FreydAllegoryRiguet.setRelToRel R.toSetRel
  left_inv := PaperLib.Data.Rel.FreydAllegoryRiguet.setRelToRel_relToSetRel
  right_inv R :=
    FullRelAlgebra.ext (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel_setRelToRel R.toSetRel)
  map_rel_iff' := PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel_le_iff

@[simp] theorem relToFullRelOrderIso_apply (α : Type u) (R : Rel α α) :
    relToFullRelOrderIso α R =
      FullRelAlgebra.ofSetRel (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel R) := by rfl
@[simp] theorem relToFullRelOrderIso_symm_apply (α : Type u) (R : FullRelAlgebra α) :
    (relToFullRelOrderIso α).symm R =
      PaperLib.Data.Rel.FreydAllegoryRiguet.setRelToRel R.toSetRel := by
  rfl
theorem relToFullRelOrderIso_relId (α : Type u) :
    relToFullRelOrderIso α (PaperLib.Data.Rel.FreydAllegoryRiguet.relId α) = 1 :=
  FullRelAlgebra.ext PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel_relId
theorem relToFullRelOrderIso_relComp {α : Type u} (R S : Rel α α) :
    relToFullRelOrderIso α (PaperLib.Data.Rel.FreydAllegoryRiguet.relComp R S) =
      relToFullRelOrderIso α R * relToFullRelOrderIso α S :=
  FullRelAlgebra.ext (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel_relComp R S)
theorem relToFullRelOrderIso_relConv {α : Type u} (R : Rel α α) :
    relToFullRelOrderIso α (PaperLib.Data.Rel.FreydAllegoryRiguet.relConv R) =
      star (relToFullRelOrderIso α R) :=
  FullRelAlgebra.ext (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel_relConv R)

theorem isSimple_bool : RelationAlgebra.IsSimple Bool := inferInstance
theorem nontrivial_fullRelAlgebra_fin2 : Nontrivial (FullRelAlgebra (Fin 2)) :=
  FullRelAlgebra.nontrivial_fullRelAlgebra_iff.mpr inferInstance
theorem isSimple_fullRelAlgebra_fin2 : RelationAlgebra.IsSimple (FullRelAlgebra (Fin 2)) :=
  inferInstance
theorem not_isSimple_fullRelAlgebra_empty : ¬ RelationAlgebra.IsSimple (FullRelAlgebra Empty) :=
  fun h => isEmptyElim (FullRelAlgebra.nontrivial_fullRelAlgebra_iff.mp h.toNontrivial).some

end ConcreteTarskiModels

/-! ### Part II: Heterogeneous `SetRel` Schröder, Dedekind, Residuals, and Core WLP -/

section HeterogeneousSchroderDedekind

variable {α : Type u} {β : Type v} {γ : Type w}

theorem setRel_schroder_compl_left_iff (R : SetRel α β) (S : SetRel β γ) (T : SetRel α γ) :
    R ○ S ⊆ Tᶜ ↔ R.inv ○ T ⊆ Sᶜ := by
  simp only [Set.subset_def, Prod.forall, SetRel.mem_comp, SetRel.mem_inv, Set.mem_compl_iff]
  exact ⟨fun h b c ⟨a, hab, hac⟩ hbc => h a c ⟨b, hab, hbc⟩ hac,
    fun h a c ⟨b, hab, hbc⟩ hac => h b c ⟨a, hab, hac⟩ hbc⟩
theorem setRel_schroder_compl_right_iff (R : SetRel α β) (S : SetRel β γ) (T : SetRel α γ) :
    R ○ S ⊆ Tᶜ ↔ T ○ S.inv ⊆ Rᶜ := by
  simp only [Set.subset_def, Prod.forall, SetRel.mem_comp, SetRel.mem_inv, Set.mem_compl_iff]
  exact ⟨fun h a b ⟨c, hac, hbc⟩ hab => h a c ⟨b, hab, hbc⟩ hac,
    fun h a c ⟨b, hab, hbc⟩ hac => h a b ⟨c, hac, hbc⟩ hab⟩
theorem setRel_schroder_compl_cyclic (R : SetRel α β) (S : SetRel β γ) (T : SetRel α γ) :
    (R ○ S ⊆ Tᶜ ↔ R.inv ○ T ⊆ Sᶜ) ∧ (R.inv ○ T ⊆ Sᶜ ↔ T ○ S.inv ⊆ Rᶜ) :=
  ⟨setRel_schroder_compl_left_iff R S T,
    (setRel_schroder_compl_left_iff R S T).symm.trans (setRel_schroder_compl_right_iff R S T)⟩
theorem setRel_schroder_left_iff (R : SetRel α β) (S : SetRel β γ) (T : SetRel α γ) :
    R ○ S ⊆ T ↔ R.inv ○ Tᶜ ⊆ Sᶜ := by
  simpa only [compl_compl] using setRel_schroder_compl_left_iff R S Tᶜ
theorem setRel_schroder_right_iff (R : SetRel α β) (S : SetRel β γ) (T : SetRel α γ) :
    R ○ S ⊆ T ↔ Tᶜ ○ S.inv ⊆ Rᶜ := by
  simpa only [compl_compl] using setRel_schroder_compl_right_iff R S Tᶜ
theorem setRel_schroder_cyclic (R : SetRel α β) (S : SetRel β γ) (T : SetRel α γ) :
    (R ○ S ⊆ T ↔ R.inv ○ Tᶜ ⊆ Sᶜ) ∧ (R.inv ○ Tᶜ ⊆ Sᶜ ↔ Tᶜ ○ S.inv ⊆ Rᶜ) :=
  ⟨setRel_schroder_left_iff R S T,
    (setRel_schroder_left_iff R S T).symm.trans (setRel_schroder_right_iff R S T)⟩

theorem setRel_dedekindModular (R : SetRel α β) (S : SetRel β γ) (T : SetRel α γ) :
    (R ○ S) ∩ T ⊆ (R ∩ (T ○ S.inv)) ○ (S ∩ (R.inv ○ T)) := by
  rintro ⟨a, c⟩ ⟨⟨b, hab, hbc⟩, hac⟩
  exact ⟨b, ⟨hab, ⟨c, hac, hbc⟩⟩, ⟨hbc, ⟨a, hab, hac⟩⟩⟩
theorem setRel_dedekindModular_left (R : SetRel α β) (S : SetRel β γ) (T : SetRel α γ) :
    (R ○ S) ∩ T ⊆ (R ∩ (T ○ S.inv)) ○ S :=
  (setRel_dedekindModular R S T).trans (SetRel.comp_subset_comp_right Set.inter_subset_left)
theorem setRel_dedekindModular_right (R : SetRel α β) (S : SetRel β γ) (T : SetRel α γ) :
    (R ○ S) ∩ T ⊆ R ○ (S ∩ (R.inv ○ T)) :=
  (setRel_dedekindModular R S T).trans (SetRel.comp_subset_comp_left Set.inter_subset_left)
theorem setRel_dedekindModular_eq (R : SetRel α β) (S : SetRel β γ) (T : SetRel α γ) :
    (R ○ S) ∩ T = ((R ∩ (T ○ S.inv)) ○ (S ∩ (R.inv ○ T))) ∩ T :=
  Set.Subset.antisymm (Set.subset_inter (setRel_dedekindModular R S T) Set.inter_subset_right)
    (Set.inter_subset_inter_left T
      (SetRel.comp_subset_comp Set.inter_subset_left Set.inter_subset_left))

theorem relToSetRel_schroder_cyclic (R : Rel α β) (S : Rel β γ) (T : Rel α γ) :
    ((PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel R) ○
        (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel S) ⊆
        (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel T)ᶜ ↔
      (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel R).inv ○
        PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel T ⊆
        (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel S)ᶜ) ∧
      ((PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel R).inv ○
          PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel T ⊆
          (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel S)ᶜ ↔
        (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel T) ○
          (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel S).inv ⊆
          (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel R)ᶜ) :=
  setRel_schroder_compl_cyclic (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel R)
    (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel S)
    (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel T)

theorem relToSetRel_dedekindModular (R : Rel α β) (S : Rel β γ) (T : Rel α γ) :
    (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel R ○
        PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel S) ∩
        PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel T ⊆
      (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel R ∩
        (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel T ○
          (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel S).inv)) ○
        (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel S ∩
          ((PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel R).inv ○
            PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel T)) := by
  have h := PaperLib.Data.Rel.FreydAllegoryRiguet.dedekindModularLaw_rel R S T
  rintro ⟨a, c⟩ ⟨⟨b, hab, hbc⟩, hac⟩
  have h0 := h a c ⟨(PaperLib.Data.Rel.FreydAllegoryRiguet.relComp_apply R S a c).mpr
    ⟨b, (PaperLib.Data.Rel.FreydAllegoryRiguet.mem_relToSetRel R _).mp hab,
      (PaperLib.Data.Rel.FreydAllegoryRiguet.mem_relToSetRel S _).mp hbc⟩,
    (PaperLib.Data.Rel.FreydAllegoryRiguet.mem_relToSetRel T _).mp hac⟩
  rw [PaperLib.Data.Rel.FreydAllegoryRiguet.relComp_apply] at h0
  rcases h0 with ⟨b', ⟨hb'1, hc1⟩, ⟨hb'2, ha1⟩⟩
  rw [PaperLib.Data.Rel.FreydAllegoryRiguet.relComp_apply] at hc1 ha1
  rcases hc1 with ⟨c', hc'1, hc'2⟩; rcases ha1 with ⟨a', ha'1, ha'2⟩
  rw [PaperLib.Data.Rel.FreydAllegoryRiguet.relConv_apply] at hc'2 ha'1
  exact ⟨b', ⟨(PaperLib.Data.Rel.FreydAllegoryRiguet.mem_relToSetRel R _).mpr hb'1,
    ⟨c', (PaperLib.Data.Rel.FreydAllegoryRiguet.mem_relToSetRel T _).mpr hc'1,
      (PaperLib.Data.Rel.FreydAllegoryRiguet.mem_relToSetRel S _).mpr hc'2⟩⟩,
    ⟨(PaperLib.Data.Rel.FreydAllegoryRiguet.mem_relToSetRel S _).mpr hb'2,
      ⟨a', (PaperLib.Data.Rel.FreydAllegoryRiguet.mem_relToSetRel R _).mpr ha'1,
        (PaperLib.Data.Rel.FreydAllegoryRiguet.mem_relToSetRel T _).mpr ha'2⟩⟩⟩

theorem fullRelAlgebra_schroder_cyclic (R S T : SetRel α α) :
    (FullRelAlgebra.ofSetRel R * FullRelAlgebra.ofSetRel S ≤ FullRelAlgebra.ofSetRel T ↔
      R.inv ○ Tᶜ ⊆ Sᶜ) ∧
      (R.inv ○ Tᶜ ⊆ Sᶜ ↔ Tᶜ ○ S.inv ⊆ Rᶜ) := by
  change (R ○ S ⊆ T ↔ R.inv ○ Tᶜ ⊆ Sᶜ) ∧ (R.inv ○ Tᶜ ⊆ Sᶜ ↔ Tᶜ ○ S.inv ⊆ Rᶜ)
  exact setRel_schroder_cyclic R S T

theorem fullRelAlgebra_dedekind_modular (R S T : SetRel α α) :
    (FullRelAlgebra.ofSetRel R * FullRelAlgebra.ofSetRel S ⊓ FullRelAlgebra.ofSetRel T).toSetRel ⊆
      (R ∩ (T ○ S.inv)) ○ (S ∩ (R.inv ○ T)) :=
  setRel_dedekindModular R S T

/-- **Headline Theorem 1**: 3-way Schröder equivalences, symmetric and equality forms of
Dedekind's modular law on heterogeneous `SetRel`, and bridge to `Rel` composition. -/
theorem rel_schroderEquivalences_dedekindModular
    (R : SetRel α β) (S : SetRel β γ) (T : SetRel α γ) :
    ((R ○ S ⊆ T ↔ R.inv ○ Tᶜ ⊆ Sᶜ) ∧
      (R.inv ○ Tᶜ ⊆ Sᶜ ↔ Tᶜ ○ S.inv ⊆ Rᶜ)) ∧
    ((R ○ S) ∩ T ⊆ (R ∩ (T ○ S.inv)) ○ (S ∩ (R.inv ○ T))) ∧
    ((R ○ S) ∩ T = ((R ∩ (T ○ S.inv)) ○ (S ∩ (R.inv ○ T))) ∩ T) ∧
    (PaperLib.Data.Rel.FreydAllegoryRiguet.relComp
        (PaperLib.Data.Rel.FreydAllegoryRiguet.setRelToRel R)
        (PaperLib.Data.Rel.FreydAllegoryRiguet.setRelToRel S) ≤
        PaperLib.Data.Rel.FreydAllegoryRiguet.setRelToRel T ↔
      R ○ S ⊆ T) := by
  refine ⟨setRel_schroder_cyclic R S T, setRel_dedekindModular R S T,
    setRel_dedekindModular_eq R S T, ?_⟩
  rw [← PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel_le_iff,
    PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel_relComp,
    PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel_setRelToRel,
    PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel_setRelToRel,
    PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel_setRelToRel]

end HeterogeneousSchroderDedekind

section ResidualsAndSymQuot

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type u₁}

/-- Left relational residual on `SetRel`: `(b, c) ∈ R \ T ↔ ∀ a, (a, b) ∈ R → (a, c) ∈ T`. -/
def setRelLeftRes (R : SetRel α β) (T : SetRel α γ) : SetRel β γ :=
  { p | ∀ a, (a, p.1) ∈ R → (a, p.2) ∈ T }
theorem setRelLeftRes_def (R : SetRel α β) (T : SetRel α γ) :
    setRelLeftRes R T = { p | ∀ a, (a, p.1) ∈ R → (a, p.2) ∈ T } := by rfl
@[simp] theorem mem_setRelLeftRes (R : SetRel α β) (T : SetRel α γ) (b : β) (c : γ) :
    (b, c) ∈ setRelLeftRes R T ↔ ∀ a, (a, b) ∈ R → (a, c) ∈ T := by exact Iff.rfl

/-- Right relational residual on `SetRel`: `(a, b) ∈ T / S ↔ ∀ c, (b, c) ∈ S → (a, c) ∈ T`. -/
def setRelRightRes (T : SetRel α γ) (S : SetRel β γ) : SetRel α β :=
  { p | ∀ c, (p.2, c) ∈ S → (p.1, c) ∈ T }
theorem setRelRightRes_def (T : SetRel α γ) (S : SetRel β γ) :
    setRelRightRes T S = { p | ∀ c, (p.2, c) ∈ S → (p.1, c) ∈ T } := by rfl
@[simp] theorem mem_setRelRightRes (T : SetRel α γ) (S : SetRel β γ) (a : α) (b : β) :
    (a, b) ∈ setRelRightRes T S ↔ ∀ c, (b, c) ∈ S → (a, c) ∈ T := by exact Iff.rfl

/-- Symmetric quotient: `setRelSymQuot R S := setRelLeftRes R S ∩ setRelLeftRes Rᶜ Sᶜ`. -/
def setRelSymQuot (R : SetRel α β) (S : SetRel α γ) : SetRel β γ :=
  setRelLeftRes R S ∩ setRelLeftRes Rᶜ Sᶜ
theorem setRelSymQuot_def (R : SetRel α β) (S : SetRel α γ) :
    setRelSymQuot R S = setRelLeftRes R S ∩ setRelLeftRes Rᶜ Sᶜ := by rfl
@[simp] theorem mem_setRelSymQuot (R : SetRel α β) (S : SetRel α γ) (b : β) (c : γ) :
    (b, c) ∈ setRelSymQuot R S ↔ ∀ a, (a, b) ∈ R ↔ (a, c) ∈ S := by
  simp only [setRelSymQuot_def, Set.mem_inter_iff, mem_setRelLeftRes, Set.mem_compl_iff]
  exact ⟨fun ⟨h1, h2⟩ a => ⟨h1 a, fun hca => by by_contra hba; exact h2 a hba hca⟩,
    fun h => ⟨fun a hab => (h a).mp hab, fun a hnab hca => hnab ((h a).mpr hca)⟩⟩

theorem setRelComp_subset_iff_subset_leftRes (R : SetRel α β) (S : SetRel β γ) (T : SetRel α γ) :
    R ○ S ⊆ T ↔ S ⊆ setRelLeftRes R T := by
  simp only [Set.subset_def, Prod.forall, SetRel.mem_comp, mem_setRelLeftRes]
  exact ⟨fun h b c hbc a hab => h a c ⟨b, hab, hbc⟩,
    fun h a c ⟨b, hab, hbc⟩ => h b c hbc a hab⟩
theorem setRelComp_subset_iff_subset_rightRes (R : SetRel α β) (S : SetRel β γ) (T : SetRel α γ) :
    R ○ S ⊆ T ↔ R ⊆ setRelRightRes T S := by
  simp only [Set.subset_def, Prod.forall, SetRel.mem_comp, mem_setRelRightRes]
  exact ⟨fun h a b hab c hbc => h a c ⟨b, hab, hbc⟩,
    fun h a c ⟨b, hab, hbc⟩ => h a b hab c hbc⟩
theorem galoisConnection_setRelComp_leftRes (R : SetRel α β) :
    GaloisConnection (R ○ ·) (setRelLeftRes R : SetRel α γ → SetRel β γ) :=
  fun S T => setRelComp_subset_iff_subset_leftRes R S T
theorem galoisConnection_setRelComp_rightRes (S : SetRel β γ) :
    GaloisConnection (· ○ S) (fun T : SetRel α γ => setRelRightRes T S) :=
  fun R T => setRelComp_subset_iff_subset_rightRes R S T

theorem setRelLeftRes_eq_compl_comp (R : SetRel α β) (T : SetRel α γ) :
    setRelLeftRes R T = (R.inv ○ Tᶜ)ᶜ := by
  ext ⟨b, c⟩; simp only [mem_setRelLeftRes, Set.mem_compl_iff, SetRel.mem_comp, SetRel.mem_inv,
    not_exists, not_and]
  exact ⟨fun h a hab hnt => hnt (h a hab), fun h a hab => by by_contra hnt; exact h a hab hnt⟩
theorem setRelRightRes_eq_compl_comp (T : SetRel α γ) (S : SetRel β γ) :
    setRelRightRes T S = (Tᶜ ○ S.inv)ᶜ := by
  ext ⟨a, b⟩; simp only [mem_setRelRightRes, Set.mem_compl_iff, SetRel.mem_comp, SetRel.mem_inv,
    not_exists, not_and]
  exact ⟨fun h c hnt hbc => hnt (h c hbc), fun h c hbc => by by_contra hnt; exact h c hnt hbc⟩
theorem setRelLeftRes_comp (R : SetRel α β) (S : SetRel β γ) (T : SetRel α δ) :
    setRelLeftRes (R ○ S) T = setRelLeftRes S (setRelLeftRes R T) := by
  ext ⟨c, d⟩; simp only [mem_setRelLeftRes, SetRel.mem_comp, forall_exists_index, and_imp]
  exact ⟨fun h b hbc a hab => h a b hab hbc, fun h a b hab hbc => h b hbc a hab⟩
theorem setRelRightRes_comp (T : SetRel α δ) (R : SetRel β γ) (S : SetRel γ δ) :
    setRelRightRes T (R ○ S) = setRelRightRes (setRelRightRes T S) R := by
  ext ⟨a, b⟩; simp only [mem_setRelRightRes, SetRel.mem_comp, forall_exists_index, and_imp]
  exact ⟨fun h c hbc d hcd => h d c hbc hcd, fun h d c hbc hcd => h c hbc d hcd⟩
theorem setRelRightRes_leftRes_assoc (R : SetRel α β) (T : SetRel α δ) (S : SetRel γ δ) :
    setRelRightRes (setRelLeftRes R T) S = setRelLeftRes R (setRelRightRes T S) := by
  ext ⟨b, c⟩; simp only [mem_setRelRightRes, mem_setRelLeftRes]
  exact ⟨fun h a hab d hcd => h d hcd a hab, fun h d hcd a hab => h a hab d hcd⟩

@[simp] theorem setRelLeftRes_id (T : SetRel α γ) : setRelLeftRes SetRel.id T = T := by
  ext ⟨a, c⟩; simp only [mem_setRelLeftRes, SetRel.mem_id]
  exact ⟨fun h => h a rfl, fun h _ hx => hx ▸ h⟩
@[simp] theorem setRelRightRes_id (T : SetRel α γ) : setRelRightRes T SetRel.id = T := by
  ext ⟨a, c⟩; simp only [mem_setRelRightRes, SetRel.mem_id]
  exact ⟨fun h => h c rfl, fun h _ hx => hx ▸ h⟩
@[simp] theorem setRelLeftRes_empty (T : SetRel α γ) :
    setRelLeftRes (∅ : SetRel α β) T = Set.univ := by ext ⟨_, _⟩; simp
@[simp] theorem setRelRightRes_empty (T : SetRel α γ) :
    setRelRightRes T (∅ : SetRel β γ) = Set.univ := by ext ⟨_, _⟩; simp
@[simp] theorem setRelLeftRes_univ (R : SetRel α β) :
    setRelLeftRes R (Set.univ : SetRel α γ) = Set.univ := by ext ⟨_, _⟩; simp
@[simp] theorem setRelRightRes_univ (S : SetRel β γ) :
    setRelRightRes (Set.univ : SetRel α γ) S = Set.univ := by ext ⟨_, _⟩; simp

theorem setRelLeftRes_mono_right (R : SetRel α β) {T₁ T₂ : SetRel α γ} (hT : T₁ ⊆ T₂) :
    setRelLeftRes R T₁ ⊆ setRelLeftRes R T₂ :=
  (galoisConnection_setRelComp_leftRes R).monotone_u hT
theorem setRelLeftRes_anti_left {R₁ R₂ : SetRel α β} (hR : R₁ ⊆ R₂) (T : SetRel α γ) :
    setRelLeftRes R₂ T ⊆ setRelLeftRes R₁ T := fun ⟨_, _⟩ h a hab =>
  (mem_setRelLeftRes R₂ T _ _).mp h a (hR hab)
theorem setRelRightRes_mono_left {T₁ T₂ : SetRel α γ} (hT : T₁ ⊆ T₂) (S : SetRel β γ) :
    setRelRightRes T₁ S ⊆ setRelRightRes T₂ S :=
  (galoisConnection_setRelComp_rightRes S).monotone_u hT
theorem setRelRightRes_anti_right (T : SetRel α γ) {S₁ S₂ : SetRel β γ} (hS : S₁ ⊆ S₂) :
    setRelRightRes T S₂ ⊆ setRelRightRes T S₁ := fun ⟨_, _⟩ h c hbc =>
  (mem_setRelRightRes T S₂ _ _).mp h c (hS hbc)
theorem setRelLeftRes_inter (R : SetRel α β) (T₁ T₂ : SetRel α γ) :
    setRelLeftRes R (T₁ ∩ T₂) = setRelLeftRes R T₁ ∩ setRelLeftRes R T₂ :=
  (galoisConnection_setRelComp_leftRes R).u_inf
theorem setRelRightRes_inter (T₁ T₂ : SetRel α γ) (S : SetRel β γ) :
    setRelRightRes (T₁ ∩ T₂) S = setRelRightRes T₁ S ∩ setRelRightRes T₂ S :=
  (galoisConnection_setRelComp_rightRes S).u_inf
theorem setRelLeftRes_union_left (R₁ R₂ : SetRel α β) (T : SetRel α γ) :
    setRelLeftRes (R₁ ∪ R₂) T = setRelLeftRes R₁ T ∩ setRelLeftRes R₂ T := by
  ext ⟨b, c⟩; simp only [mem_setRelLeftRes, Set.mem_inter_iff, Set.mem_union]
  exact ⟨fun h => ⟨fun a h1 => h a (Or.inl h1), fun a h2 => h a (Or.inr h2)⟩,
    fun ⟨h1, h2⟩ a h => h.elim (h1 a) (h2 a)⟩
theorem setRelRightRes_union_right (T : SetRel α γ) (S₁ S₂ : SetRel β γ) :
    setRelRightRes T (S₁ ∪ S₂) = setRelRightRes T S₁ ∩ setRelRightRes T S₂ := by
  ext ⟨a, b⟩; simp only [mem_setRelRightRes, Set.mem_inter_iff, Set.mem_union]
  exact ⟨fun h => ⟨fun c h1 => h c (Or.inl h1), fun c h2 => h c (Or.inr h2)⟩,
    fun ⟨h1, h2⟩ c h => h.elim (h1 c) (h2 c)⟩
@[simp] theorem setRelInv_leftRes (R : SetRel α β) (T : SetRel α γ) :
    (setRelLeftRes R T).inv = setRelRightRes T.inv R.inv := by ext ⟨_, _⟩; simp
@[simp] theorem setRelInv_rightRes (T : SetRel α γ) (S : SetRel β γ) :
    (setRelRightRes T S).inv = setRelLeftRes S.inv T.inv := by ext ⟨_, _⟩; simp
@[simp] theorem setRelSymQuot_inv (R : SetRel α β) (S : SetRel α γ) :
    (setRelSymQuot R S).inv = setRelSymQuot S R := by
  ext ⟨_, _⟩; simp only [SetRel.mem_inv, mem_setRelSymQuot]; exact forall_congr' fun _ => iff_comm

theorem id_subset_setRelSymQuot (R : SetRel α β) : SetRel.id ⊆ setRelSymQuot R R := by
  rintro ⟨b, b'⟩ h; simp only [SetRel.mem_id] at h; subst h; simp
theorem setRelSymQuot_comp_subset (R : SetRel α β) (S : SetRel α γ) (T : SetRel α δ) :
    setRelSymQuot R S ○ setRelSymQuot S T ⊆ setRelSymQuot R T := by
  rintro ⟨b, d⟩ ⟨c, hbc, hcd⟩; rw [mem_setRelSymQuot] at hbc hcd ⊢
  exact fun a => (hbc a).trans (hcd a)

@[simp] theorem setRelLeftRes_relToSetRel (R : Rel α β) (T : Rel α γ) :
    setRelLeftRes (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel R)
        (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel T) =
      PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel
        (PaperLib.Data.Rel.FreydAllegoryRiguet.relLeftRes R T) := by ext ⟨_, _⟩; simp
@[simp] theorem setRelRightRes_relToSetRel (T : Rel α γ) (S : Rel β γ) :
    setRelRightRes (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel T)
        (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel S) =
      PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel
        (PaperLib.Data.Rel.FreydAllegoryRiguet.relRightRes T S) := by ext ⟨_, _⟩; simp
@[simp] theorem setRelToRel_leftRes (R : SetRel α β) (T : SetRel α γ) :
    PaperLib.Data.Rel.FreydAllegoryRiguet.setRelToRel (setRelLeftRes R T) =
      PaperLib.Data.Rel.FreydAllegoryRiguet.relLeftRes
        (PaperLib.Data.Rel.FreydAllegoryRiguet.setRelToRel R)
        (PaperLib.Data.Rel.FreydAllegoryRiguet.setRelToRel T) := by funext _ _; apply propext; simp
@[simp] theorem setRelToRel_rightRes (T : SetRel α γ) (S : SetRel β γ) :
    PaperLib.Data.Rel.FreydAllegoryRiguet.setRelToRel (setRelRightRes T S) =
      PaperLib.Data.Rel.FreydAllegoryRiguet.relRightRes
        (PaperLib.Data.Rel.FreydAllegoryRiguet.setRelToRel T)
        (PaperLib.Data.Rel.FreydAllegoryRiguet.setRelToRel S) := by funext _ _; apply propext; simp

@[simp] theorem fullRelAlgebra_leftRes (R T : SetRel α α) :
    tarskiLeftRes (FullRelAlgebra.ofSetRel R) (FullRelAlgebra.ofSetRel T) =
      FullRelAlgebra.ofSetRel (setRelLeftRes R T) := by
  ext ⟨b, c⟩; simp [tarskiLeftRes_def, setRelLeftRes_eq_compl_comp]

@[simp] theorem fullRelAlgebra_rightRes (T S : SetRel α α) :
    tarskiRightRes (FullRelAlgebra.ofSetRel T) (FullRelAlgebra.ofSetRel S) =
      FullRelAlgebra.ofSetRel (setRelRightRes T S) := by
  ext ⟨a, b⟩; simp [tarskiRightRes_def, setRelRightRes_eq_compl_comp]

/-- Weakest liberal precondition (`SetRel.core`) via right residual of a horizontal vector. -/
theorem setRelRightRes_univ_prod (R : SetRel α β) (Q : Set β) :
    setRelRightRes ((Set.univ : Set γ) ×ˢ Q) R = (Set.univ : Set γ) ×ˢ R.core Q := by
  ext ⟨_, _⟩; simp only [mem_setRelRightRes, Set.mem_prod, Set.mem_univ, true_and, SetRel.mem_core]
theorem mem_core_iff_setRelRightRes (R : SetRel α β) (Q : Set β) (a : α) :
    a ∈ R.core Q ↔ (PUnit.unit, a) ∈ setRelRightRes ((Set.univ : Set PUnit) ×ˢ Q) R := by
  simp [SetRel.mem_core]
/-- Weakest liberal precondition (`SetRel.core`) via left residual of `R.inv`. -/
theorem setRelLeftRes_inv_prod_univ (R : SetRel α β) (Q : Set β) :
    setRelLeftRes R.inv (Q ×ˢ (Set.univ : Set γ)) = R.core Q ×ˢ (Set.univ : Set γ) := by
  ext ⟨_, _⟩
  simp only [mem_setRelLeftRes, SetRel.mem_inv, Set.mem_prod, Set.mem_univ, and_true,
    SetRel.mem_core]
theorem mem_core_iff_setRelLeftRes_inv (R : SetRel α β) (Q : Set β) (a : α) :
    a ∈ R.core Q ↔ (a, PUnit.unit) ∈ setRelLeftRes R.inv (Q ×ˢ (Set.univ : Set PUnit)) := by
  simp [SetRel.mem_core]
theorem setRelLeftRes_univ_prod (R : SetRel α β) (Q : Set γ) :
    setRelLeftRes R ((Set.univ : Set α) ×ˢ Q) =
      (R.cod)ᶜ ×ˢ (Set.univ : Set γ) ∪ (Set.univ : Set β) ×ˢ Q := by
  ext ⟨b, c⟩
  simp only [mem_setRelLeftRes, Set.mem_prod, Set.mem_univ, true_and, Set.mem_union,
    Set.mem_compl_iff, SetRel.mem_cod, not_exists, and_true]
  constructor
  · intro h
    by_cases hb : ∃ a, (a, b) ∈ R
    · exact Or.inr (let ⟨a, hab⟩ := hb; h a hab)
    · exact Or.inl (not_exists.mp hb)
  · intro h a hab; exact h.elim (fun hnb => absurd hab (hnb a)) id
theorem setRelLeftRes_prod_univ (R : SetRel α β) (P : Set α) :
    setRelLeftRes R (P ×ˢ (Set.univ : Set γ)) = R.inv.core P ×ˢ (Set.univ : Set γ) := by
  ext ⟨_, _⟩
  simp only [mem_setRelLeftRes, Set.mem_prod, Set.mem_univ, and_true, SetRel.mem_core,
    SetRel.mem_inv]

/-- Hoare relational triple equivalence: `R.image P ⊆ Q ↔ P ×ˢ Set.univ ∩ R ⊆ Set.univ ×ˢ Q`. -/
theorem setRel_hoare_triple_iff (R : SetRel α β) (P : Set α) (Q : Set β) :
    R.image P ⊆ Q ↔ P ×ˢ (Set.univ : Set β) ∩ R ⊆ (Set.univ : Set α) ×ˢ Q :=
  ⟨fun h ⟨_, _⟩ ⟨⟨ha, _⟩, hab⟩ => ⟨Set.mem_univ _, h ⟨_, ha, hab⟩⟩,
    fun h _ ⟨_, ha, hab⟩ => (h ⟨⟨ha, Set.mem_univ _⟩, hab⟩).2⟩
theorem setRel_hoare_triple_rightRes_iff (R : SetRel α β) (P : Set α) (Q : Set β) :
    R.image P ⊆ Q ↔
      (Set.univ : Set PUnit) ×ˢ P ⊆ setRelRightRes ((Set.univ : Set PUnit) ×ˢ Q) R := by
  rw [setRelRightRes_univ_prod, SetRel.image_subset_iff]
  exact ⟨fun h ⟨_, _⟩ ⟨_, ha⟩ => ⟨Set.mem_univ _, h ha⟩,
    fun h a ha => (h (show (PUnit.unit, a) ∈ (Set.univ : Set PUnit) ×ˢ P from
      ⟨Set.mem_univ _, ha⟩)).2⟩

/-- **Headline Theorem 2**: Left/right residual Galois connections, Schröder complement laws,
currying, middle associativity, symmetric quotient membership, core weakest precondition, and
Hoare triple equivalence on heterogeneous `SetRel`. -/
theorem rel_leftRightResidual_galoisDivision_simp
    (R : SetRel α β) (S : SetRel β γ) (T : SetRel α δ) (U : SetRel γ δ)
    (A : SetRel α γ) (P : Set α) (Q : Set β) :
    ((R ○ S ⊆ A ↔ S ⊆ setRelLeftRes R A) ∧
      (R ○ S ⊆ A ↔ R ⊆ setRelRightRes A S)) ∧
    (setRelLeftRes R A = (R.inv ○ Aᶜ)ᶜ ∧
      setRelRightRes A S = (Aᶜ ○ S.inv)ᶜ) ∧
    (setRelLeftRes (R ○ S) T = setRelLeftRes S (setRelLeftRes R T) ∧
      setRelRightRes T (S ○ U) = setRelRightRes (setRelRightRes T U) S ∧
      setRelRightRes (setRelLeftRes R T) U = setRelLeftRes R (setRelRightRes T U)) ∧
    (∀ b c, (b, c) ∈ setRelSymQuot R A ↔ ∀ a, (a, b) ∈ R ↔ (a, c) ∈ A) ∧
    (setRelRightRes ((Set.univ : Set δ) ×ˢ Q) R = (Set.univ : Set δ) ×ˢ R.core Q ∧
      setRelLeftRes R.inv (Q ×ˢ (Set.univ : Set δ)) = R.core Q ×ˢ (Set.univ : Set δ)) ∧
    (R.image P ⊆ Q ↔ P ×ˢ (Set.univ : Set β) ∩ R ⊆ (Set.univ : Set α) ×ˢ Q) :=
  ⟨⟨setRelComp_subset_iff_subset_leftRes R S A,
      setRelComp_subset_iff_subset_rightRes R S A⟩,
    ⟨setRelLeftRes_eq_compl_comp R A, setRelRightRes_eq_compl_comp A S⟩,
    ⟨setRelLeftRes_comp R S T, setRelRightRes_comp T S U,
      setRelRightRes_leftRes_assoc R T U⟩,
    fun b c => mem_setRelSymQuot R A b c,
    ⟨setRelRightRes_univ_prod R Q, setRelLeftRes_inv_prod_univ R Q⟩,
    setRel_hoare_triple_iff R P Q⟩

end ResidualsAndSymQuot

/-! ### Part III: Functional Classes, Riguet Difunctionality, and `PartialEquiv` Witnesses -/

section FunctionalSetRel

variable {α : Type u} {β : Type v} {γ : Type w}

/-- A `SetRel α β` is univalent if `R.inv ○ R ⊆ SetRel.id`. -/
def IsUnivalentSetRel (R : SetRel α β) : Prop := R.inv ○ R ⊆ SetRel.id
theorem isUnivalentSetRel_def (R : SetRel α β) :
    IsUnivalentSetRel R ↔ R.inv ○ R ⊆ SetRel.id := by rfl
theorem isUnivalentSetRel_iff (R : SetRel α β) :
    IsUnivalentSetRel R ↔ ∀ a b₁ b₂, (a, b₁) ∈ R → (a, b₂) ∈ R → b₁ = b₂ := by
  rw [isUnivalentSetRel_def]
  exact ⟨fun h a b₁ b₂ h₁ h₂ => @h (b₁, b₂) ⟨a, h₁, h₂⟩, fun h _ ⟨a, h₁, h₂⟩ => h a _ _ h₁ h₂⟩

/-- A `SetRel α β` is total if `SetRel.id ⊆ R ○ R.inv`. -/
def IsTotalSetRel (R : SetRel α β) : Prop := SetRel.id ⊆ R ○ R.inv
theorem isTotalSetRel_def (R : SetRel α β) :
    IsTotalSetRel R ↔ SetRel.id ⊆ R ○ R.inv := by rfl
theorem isTotalSetRel_iff (R : SetRel α β) :
    IsTotalSetRel R ↔ ∀ a, ∃ b, (a, b) ∈ R := by
  rw [isTotalSetRel_def]
  constructor
  · intro h a; obtain ⟨b, hab, _⟩ := @h (a, a) rfl; exact ⟨b, hab⟩
  · rintro h ⟨a, a'⟩ haa; simp only [SetRel.mem_id] at haa; subst haa
    obtain ⟨b, hab⟩ := h a; exact ⟨b, hab, hab⟩
theorem isTotalSetRel_iff_dom (R : SetRel α β) : IsTotalSetRel R ↔ R.dom = Set.univ := by
  rw [isTotalSetRel_iff, Set.eq_univ_iff_forall]; rfl

/-- A `SetRel α β` is injective if `R ○ R.inv ⊆ SetRel.id`. -/
def IsInjectiveSetRel (R : SetRel α β) : Prop := R ○ R.inv ⊆ SetRel.id
theorem isInjectiveSetRel_def (R : SetRel α β) :
    IsInjectiveSetRel R ↔ R ○ R.inv ⊆ SetRel.id := by rfl
theorem isInjectiveSetRel_iff (R : SetRel α β) :
    IsInjectiveSetRel R ↔ ∀ a₁ a₂ b, (a₁, b) ∈ R → (a₂, b) ∈ R → a₁ = a₂ := by
  rw [isInjectiveSetRel_def]
  exact ⟨fun h a₁ a₂ b h₁ h₂ => @h (a₁, a₂) ⟨b, h₁, h₂⟩, fun h _ ⟨b, h₁, h₂⟩ => h _ _ b h₁ h₂⟩

/-- A `SetRel α β` is surjective if `SetRel.id ⊆ R.inv ○ R`. -/
def IsSurjectiveSetRel (R : SetRel α β) : Prop := SetRel.id ⊆ R.inv ○ R
theorem isSurjectiveSetRel_def (R : SetRel α β) :
    IsSurjectiveSetRel R ↔ SetRel.id ⊆ R.inv ○ R := by rfl
theorem isSurjectiveSetRel_iff (R : SetRel α β) :
    IsSurjectiveSetRel R ↔ ∀ b, ∃ a, (a, b) ∈ R := by
  rw [isSurjectiveSetRel_def]
  constructor
  · intro h b; obtain ⟨a, hab, _⟩ := @h (b, b) rfl; exact ⟨a, hab⟩
  · rintro h ⟨b, b'⟩ hbb; simp only [SetRel.mem_id] at hbb; subst hbb
    obtain ⟨a, hab⟩ := h b; exact ⟨a, hab, hab⟩
theorem isSurjectiveSetRel_iff_cod (R : SetRel α β) : IsSurjectiveSetRel R ↔ R.cod = Set.univ := by
  rw [isSurjectiveSetRel_iff, Set.eq_univ_iff_forall]; rfl

/-- A `SetRel α β` is a map (total function) if it is univalent and total. -/
def IsMapSetRel (R : SetRel α β) : Prop := IsUnivalentSetRel R ∧ IsTotalSetRel R
theorem isMapSetRel_def (R : SetRel α β) :
    IsMapSetRel R ↔ IsUnivalentSetRel R ∧ IsTotalSetRel R := by rfl
theorem isMapSetRel_iff (R : SetRel α β) : IsMapSetRel R ↔ ∀ a, ∃! b, (a, b) ∈ R := by
  rw [isMapSetRel_def, isUnivalentSetRel_iff, isTotalSetRel_iff]
  constructor
  · rintro ⟨hu, ht⟩ a; obtain ⟨b, hab⟩ := ht a; exact ⟨b, hab, fun b' hb' => hu a b' b hb' hab⟩
  · intro h; refine ⟨fun a b₁ b₂ h₁ h₂ => ?_, fun a => ?_⟩
    · obtain ⟨b, _, hu⟩ := h a; exact (hu b₁ h₁).trans (hu b₂ h₂).symm
    · obtain ⟨b, hb, _⟩ := h a; exact ⟨b, hb⟩

/-- A `SetRel α β` is a bijective map if it is a map, injective, and surjective. -/
def IsBijectiveSetRel (R : SetRel α β) : Prop :=
  IsMapSetRel R ∧ IsInjectiveSetRel R ∧ IsSurjectiveSetRel R
theorem isBijectiveSetRel_def (R : SetRel α β) :
    IsBijectiveSetRel R ↔ IsMapSetRel R ∧ IsInjectiveSetRel R ∧ IsSurjectiveSetRel R := by rfl

@[simp] theorem isUnivalentSetRel_inv_iff (R : SetRel α β) :
    IsUnivalentSetRel R.inv ↔ IsInjectiveSetRel R := by
  rw [isUnivalentSetRel_def, isInjectiveSetRel_def, SetRel.inv_inv]
@[simp] theorem isInjectiveSetRel_inv_iff (R : SetRel α β) :
    IsInjectiveSetRel R.inv ↔ IsUnivalentSetRel R := by
  rw [isInjectiveSetRel_def, isUnivalentSetRel_def, SetRel.inv_inv]
@[simp] theorem isTotalSetRel_inv_iff (R : SetRel α β) :
    IsTotalSetRel R.inv ↔ IsSurjectiveSetRel R := by
  rw [isTotalSetRel_def, isSurjectiveSetRel_def, SetRel.inv_inv]
@[simp] theorem isSurjectiveSetRel_inv_iff (R : SetRel α β) :
    IsSurjectiveSetRel R.inv ↔ IsTotalSetRel R := by
  rw [isSurjectiveSetRel_def, isTotalSetRel_def, SetRel.inv_inv]
@[simp] theorem isBijectiveSetRel_inv_iff (R : SetRel α β) :
    IsBijectiveSetRel R.inv ↔ IsBijectiveSetRel R := by
  simp only [isBijectiveSetRel_def, isMapSetRel_def, isUnivalentSetRel_inv_iff,
    isTotalSetRel_inv_iff, isInjectiveSetRel_inv_iff, isSurjectiveSetRel_inv_iff]
  tauto

@[simp] theorem isUnivalentSetRel_relToSetRel_iff (R : Rel α β) :
    IsUnivalentSetRel (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel R) ↔
      PaperLib.Data.Rel.FreydAllegoryRiguet.IsUnivalentRel R := by
  rw [isUnivalentSetRel_iff, PaperLib.Data.Rel.FreydAllegoryRiguet.isUnivalentRel_iff]
  simp only [PaperLib.Data.Rel.FreydAllegoryRiguet.mem_relToSetRel]
@[simp] theorem isTotalSetRel_relToSetRel_iff (R : Rel α β) :
    IsTotalSetRel (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel R) ↔
      PaperLib.Data.Rel.FreydAllegoryRiguet.IsTotalRel R := by
  rw [isTotalSetRel_iff, PaperLib.Data.Rel.FreydAllegoryRiguet.isTotalRel_iff]
  simp only [PaperLib.Data.Rel.FreydAllegoryRiguet.mem_relToSetRel]
@[simp] theorem isInjectiveSetRel_relToSetRel_iff (R : Rel α β) :
    IsInjectiveSetRel (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel R) ↔
      PaperLib.Data.Rel.FreydAllegoryRiguet.IsInjectiveRel R := by
  rw [isInjectiveSetRel_iff, PaperLib.Data.Rel.FreydAllegoryRiguet.isInjectiveRel_iff]
  simp only [PaperLib.Data.Rel.FreydAllegoryRiguet.mem_relToSetRel]
@[simp] theorem isSurjectiveSetRel_relToSetRel_iff (R : Rel α β) :
    IsSurjectiveSetRel (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel R) ↔
      PaperLib.Data.Rel.FreydAllegoryRiguet.IsSurjectiveRel R := by
  rw [isSurjectiveSetRel_iff, PaperLib.Data.Rel.FreydAllegoryRiguet.isSurjectiveRel_iff]
  simp only [PaperLib.Data.Rel.FreydAllegoryRiguet.mem_relToSetRel]
@[simp] theorem isMapSetRel_relToSetRel_iff (R : Rel α β) :
    IsMapSetRel (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel R) ↔
      PaperLib.Data.Rel.FreydAllegoryRiguet.IsMapRel R := by
  rw [isMapSetRel_def, PaperLib.Data.Rel.FreydAllegoryRiguet.isMapRel_def,
    isUnivalentSetRel_relToSetRel_iff, isTotalSetRel_relToSetRel_iff]
@[simp] theorem isBijectiveSetRel_relToSetRel_iff (R : Rel α β) :
    IsBijectiveSetRel (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel R) ↔
      PaperLib.Data.Rel.FreydAllegoryRiguet.IsBijectiveMapRel R := by
  rw [isBijectiveSetRel_def, PaperLib.Data.Rel.FreydAllegoryRiguet.isBijectiveMapRel_def,
    isMapSetRel_relToSetRel_iff, isInjectiveSetRel_relToSetRel_iff,
    isSurjectiveSetRel_relToSetRel_iff]

theorem isUnivalentSetRel_id : IsUnivalentSetRel (SetRel.id : SetRel α α) := by
  rw [isUnivalentSetRel_iff]; rintro _ _ _ rfl rfl; rfl
theorem isTotalSetRel_id : IsTotalSetRel (SetRel.id : SetRel α α) := by
  rw [isTotalSetRel_iff]; exact fun a => ⟨a, rfl⟩
theorem isInjectiveSetRel_id : IsInjectiveSetRel (SetRel.id : SetRel α α) := by
  rw [isInjectiveSetRel_iff]; rintro _ _ _ rfl rfl; rfl
theorem isSurjectiveSetRel_id : IsSurjectiveSetRel (SetRel.id : SetRel α α) := by
  rw [isSurjectiveSetRel_iff]; exact fun a => ⟨a, rfl⟩
theorem isMapSetRel_id : IsMapSetRel (SetRel.id : SetRel α α) :=
  ⟨isUnivalentSetRel_id, isTotalSetRel_id⟩
theorem isBijectiveSetRel_id : IsBijectiveSetRel (SetRel.id : SetRel α α) :=
  ⟨isMapSetRel_id, isInjectiveSetRel_id, isSurjectiveSetRel_id⟩
theorem isUnivalentSetRel_graph (f : α → β) : IsUnivalentSetRel (Function.graph f) := by
  rw [isUnivalentSetRel_iff]; rintro _ _ _ rfl rfl; rfl
theorem isTotalSetRel_graph (f : α → β) : IsTotalSetRel (Function.graph f) := by
  rw [isTotalSetRel_iff]; exact fun a => ⟨f a, rfl⟩
theorem isMapSetRel_graph (f : α → β) : IsMapSetRel (Function.graph f) :=
  ⟨isUnivalentSetRel_graph f, isTotalSetRel_graph f⟩

theorem IsUnivalentSetRel.comp {R : SetRel α β} {S : SetRel β γ}
    (hR : IsUnivalentSetRel R) (hS : IsUnivalentSetRel S) : IsUnivalentSetRel (R ○ S) := by
  rw [isUnivalentSetRel_iff] at hR hS ⊢
  rintro a c₁ c₂ ⟨b₁, hab₁, hbc₁⟩ ⟨b₂, hab₂, hbc₂⟩
  obtain rfl := hR a b₁ b₂ hab₁ hab₂; exact hS b₁ c₁ c₂ hbc₁ hbc₂
theorem IsTotalSetRel.comp {R : SetRel α β} {S : SetRel β γ}
    (hR : IsTotalSetRel R) (hS : IsTotalSetRel S) : IsTotalSetRel (R ○ S) := by
  rw [isTotalSetRel_iff] at hR hS ⊢
  intro a; obtain ⟨b, hab⟩ := hR a; obtain ⟨c, hbc⟩ := hS b; exact ⟨c, b, hab, hbc⟩
theorem IsInjectiveSetRel.comp {R : SetRel α β} {S : SetRel β γ}
    (hR : IsInjectiveSetRel R) (hS : IsInjectiveSetRel S) : IsInjectiveSetRel (R ○ S) := by
  rw [isInjectiveSetRel_iff] at hR hS ⊢
  rintro a₁ a₂ c ⟨b₁, hab₁, hbc₁⟩ ⟨b₂, hab₂, hbc₂⟩
  obtain rfl := hS b₁ b₂ c hbc₁ hbc₂; exact hR a₁ a₂ b₁ hab₁ hab₂
theorem IsSurjectiveSetRel.comp {R : SetRel α β} {S : SetRel β γ}
    (hR : IsSurjectiveSetRel R) (hS : IsSurjectiveSetRel S) : IsSurjectiveSetRel (R ○ S) := by
  rw [isSurjectiveSetRel_iff] at hR hS ⊢
  intro c; obtain ⟨b, hbc⟩ := hS c; obtain ⟨a, hab⟩ := hR b; exact ⟨a, b, hab, hbc⟩
theorem IsMapSetRel.comp {R : SetRel α β} {S : SetRel β γ}
    (hR : IsMapSetRel R) (hS : IsMapSetRel S) : IsMapSetRel (R ○ S) :=
  ⟨hR.1.comp hS.1, hR.2.comp hS.2⟩

theorem isMapSetRel_iff_exists_graph (R : SetRel α β) :
    IsMapSetRel R ↔ ∃ f : α → β, R = Function.graph f := by
  rw [isMapSetRel_iff, ← SetRel.exists_graph_eq_iff]
  exact ⟨fun ⟨f, hf, _⟩ => ⟨f, hf.symm⟩,
    fun ⟨f, hf⟩ => ⟨f, hf.symm, fun g hg => Function.graph_injective (hg.trans hf)⟩⟩
theorem isBijectiveSetRel_iff_exists_equiv (R : SetRel α β) :
    IsBijectiveSetRel R ↔ ∃ e : α ≃ β, R = Function.graph e := by
  have h := PaperLib.Data.Rel.FreydAllegoryRiguet.isBijectiveMapRel_iff_exists_equiv
    (PaperLib.Data.Rel.FreydAllegoryRiguet.setRelToRel R)
  rw [← isBijectiveSetRel_relToSetRel_iff,
    PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel_setRelToRel]
    at h
  constructor
  · intro hR; obtain ⟨e, he⟩ := h.mp hR
    exact ⟨e, by simpa using congrArg PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel he⟩
  · rintro ⟨e, rfl⟩; exact h.mpr ⟨e, by ext a b; simp [Function.graph]⟩

theorem setRelComp_inter_right_of_isUnivalent {R : SetRel α β} (hR : IsUnivalentSetRel R)
    (S₁ S₂ : SetRel β γ) : R ○ (S₁ ∩ S₂) = (R ○ S₁) ∩ (R ○ S₂) := by
  apply Set.Subset.antisymm
  · exact Set.subset_inter (SetRel.comp_subset_comp_right Set.inter_subset_left)
      (SetRel.comp_subset_comp_right Set.inter_subset_right)
  · rintro ⟨a, c⟩ ⟨⟨b₁, hab₁, hs₁⟩, ⟨b₂, hab₂, hs₂⟩⟩
    obtain rfl := (isUnivalentSetRel_iff R).mp hR a b₁ b₂ hab₁ hab₂; exact ⟨b₁, hab₁, hs₁, hs₂⟩
theorem setRelComp_inter_left_of_isInjective {S : SetRel β γ} (hS : IsInjectiveSetRel S)
    (R₁ R₂ : SetRel α β) : (R₁ ∩ R₂) ○ S = (R₁ ○ S) ∩ (R₂ ○ S) := by
  apply Set.Subset.antisymm
  · exact Set.subset_inter (SetRel.comp_subset_comp_left Set.inter_subset_left)
      (SetRel.comp_subset_comp_left Set.inter_subset_right)
  · rintro ⟨a, c⟩ ⟨⟨b₁, hr₁, hbc₁⟩, ⟨b₂, hr₂, hbc₂⟩⟩
    obtain rfl := (isInjectiveSetRel_iff S).mp hS b₁ b₂ c hbc₁ hbc₂
    exact ⟨b₁, ⟨hr₁, hr₂⟩, hbc₁⟩
theorem setRelComp_inter_push_of_isUnivalent {f : SetRel β γ} (hf : IsUnivalentSetRel f)
    (R : SetRel α β) (T : SetRel α γ) : (R ∩ (T ○ f.inv)) ○ f = (R ○ f) ∩ T := by
  apply Set.Subset.antisymm _ (setRel_dedekindModular_left R f T)
  refine Set.subset_inter (SetRel.comp_subset_comp_left Set.inter_subset_left) ?_
  calc (R ∩ (T ○ f.inv)) ○ f ⊆ (T ○ f.inv) ○ f :=
        SetRel.comp_subset_comp_left Set.inter_subset_right
    _ = T ○ (f.inv ○ f) := SetRel.comp_assoc T f.inv f
    _ ⊆ T ○ SetRel.id := SetRel.comp_subset_comp_right hf
    _ = T := SetRel.comp_id T
theorem setRelComp_inv_inter_push_of_isUnivalent {f : SetRel α β} (hf : IsUnivalentSetRel f)
    (R : SetRel α γ) (T : SetRel β γ) : f.inv ○ (R ∩ (f ○ T)) = (f.inv ○ R) ∩ T := by
  apply Set.Subset.antisymm _ (by simpa only [SetRel.inv_inv] using
      setRel_dedekindModular_right f.inv R T)
  refine Set.subset_inter (SetRel.comp_subset_comp_right Set.inter_subset_left) ?_
  calc f.inv ○ (R ∩ (f ○ T)) ⊆ f.inv ○ (f ○ T) :=
        SetRel.comp_subset_comp_right Set.inter_subset_right
    _ = (f.inv ○ f) ○ T := (SetRel.comp_assoc f.inv f T).symm
    _ ⊆ SetRel.id ○ T := SetRel.comp_subset_comp_left hf
    _ = T := SetRel.id_comp T

/-- Right residual by a map equals composition with its converse. -/
theorem setRelRightRes_eq_comp_inv_of_isMap {R : SetRel β γ} (hR : IsMapSetRel R)
    (T : SetRel α γ) : setRelRightRes T R = T ○ R.inv := by
  ext ⟨a, b⟩; simp only [mem_setRelRightRes, SetRel.mem_comp, SetRel.mem_inv]
  refine ⟨fun h => let ⟨c, hbc⟩ := (isTotalSetRel_iff R).mp hR.2 b; ⟨c, h c hbc, hbc⟩,
    fun ⟨c, hac, hbc⟩ c' hbc' => (isUnivalentSetRel_iff R).mp hR.1 b c c' hbc hbc' ▸ hac⟩
/-- Left residual by the converse of a map equals left composition by that map. -/
theorem setRelLeftRes_inv_eq_comp_of_isMap {R : SetRel α β} (hR : IsMapSetRel R)
    (S : SetRel β γ) : setRelLeftRes R.inv S = R ○ S := by
  ext ⟨a, c⟩; simp only [mem_setRelLeftRes, SetRel.mem_inv, SetRel.mem_comp]
  refine ⟨fun h => let ⟨b, hab⟩ := (isTotalSetRel_iff R).mp hR.2 a; ⟨b, hab, h b hab⟩,
    fun ⟨b, hab, hbc⟩ b' hab' => (isUnivalentSetRel_iff R).mp hR.1 a b b' hab hab' ▸ hbc⟩
/-- When `R` is injective and surjective, `setRelLeftRes R S = R.inv ○ S`. -/
theorem setRelLeftRes_eq_inv_comp_of_isInjective_surjective {R : SetRel α β}
    (hinj : IsInjectiveSetRel R) (hsurj : IsSurjectiveSetRel R) (S : SetRel α γ) :
    setRelLeftRes R S = R.inv ○ S := by
  have hinv : IsMapSetRel R.inv := ⟨by simpa, by simpa⟩
  simpa only [SetRel.inv_inv] using setRelLeftRes_inv_eq_comp_of_isMap hinv S
/-- Tarski's residual-equals-converse law for bijective maps. -/
theorem setRelLeftRes_eq_inv_comp_of_isBijective {R : SetRel α β}
    (hR : IsBijectiveSetRel R) (S : SetRel α γ) : setRelLeftRes R S = R.inv ○ S :=
  setRelLeftRes_eq_inv_comp_of_isInjective_surjective hR.2.1 hR.2.2 S
theorem setRelComp_compl_of_isMap {R : SetRel α β} (hR : IsMapSetRel R) (S : SetRel β γ) :
    R ○ Sᶜ = (R ○ S)ᶜ := by
  rw [← setRelLeftRes_inv_eq_comp_of_isMap hR Sᶜ, setRelLeftRes_eq_compl_comp,
    SetRel.inv_inv, compl_compl]
theorem setRelRightRes_compl_of_isMap {R : SetRel β γ} (hR : IsMapSetRel R) (T : SetRel α γ) :
    setRelRightRes Tᶜ R = (setRelRightRes T R)ᶜ := by
  rw [setRelRightRes_eq_compl_comp, compl_compl, setRelRightRes_eq_comp_inv_of_isMap hR]
theorem setRelRightRes_union_of_isMap {R : SetRel β γ} (hR : IsMapSetRel R)
    (T₁ T₂ : SetRel α γ) :
    setRelRightRes (T₁ ∪ T₂) R = setRelRightRes T₁ R ∪ setRelRightRes T₂ R := by
  rw [setRelRightRes_eq_comp_inv_of_isMap hR, setRelRightRes_eq_comp_inv_of_isMap hR,
    setRelRightRes_eq_comp_inv_of_isMap hR]
  ext ⟨a, b⟩; simp only [SetRel.mem_comp, SetRel.mem_inv, Set.mem_union]
  exact ⟨fun ⟨c, h12, hbc⟩ => h12.elim (fun h1 => Or.inl ⟨c, h1, hbc⟩)
      (fun h2 => Or.inr ⟨c, h2, hbc⟩),
    fun h => h.elim (fun ⟨c, h1, hbc⟩ => ⟨c, Or.inl h1, hbc⟩)
      (fun ⟨c, h2, hbc⟩ => ⟨c, Or.inr h2, hbc⟩)⟩
/-- Sharpness witness: `IsMapSetRel R` alone does not yield `setRelLeftRes R S = R.inv ○ S`
without surjectivity of `R`. -/
theorem exists_isMapSetRel_leftRes_ne_inv_comp :
    ∃ (R : SetRel (Fin 1) (Fin 2)) (S : SetRel (Fin 1) (Fin 1)),
      IsMapSetRel R ∧ setRelLeftRes R S ≠ R.inv ○ S := by
  refine ⟨Function.graph (fun _ : Fin 1 => (0 : Fin 2)), ∅, isMapSetRel_graph _, ?_⟩
  intro heq
  have hmem : ((1 : Fin 2), (0 : Fin 1)) ∈
      setRelLeftRes (Function.graph fun _ : Fin 1 => (0 : Fin 2)) (∅ : SetRel (Fin 1) (Fin 1)) := by
    intro a ha; rw [Function.mem_graph] at ha; exact absurd ha (by decide)
  rw [heq, SetRel.comp_empty] at hmem; exact hmem

end FunctionalSetRel

section DifunctionalAndRiguet

variable {α : Type u} {β : Type v}

/-- A `SetRel α β` is difunctional if `R ○ R.inv ○ R ⊆ R`. -/
def IsDifunctionalSetRel (R : SetRel α β) : Prop := R ○ R.inv ○ R ⊆ R
theorem isDifunctionalSetRel_def (R : SetRel α β) :
    IsDifunctionalSetRel R ↔ R ○ R.inv ○ R ⊆ R := by rfl
theorem isDifunctionalSetRel_iff (R : SetRel α β) :
    IsDifunctionalSetRel R ↔
      ∀ a₁ a₂ b₁ b₂, (a₁, b₁) ∈ R → (a₂, b₁) ∈ R → (a₂, b₂) ∈ R → (a₁, b₂) ∈ R := by
  rw [isDifunctionalSetRel_def]
  exact ⟨fun h a₁ a₂ b₁ b₂ h₁ h₂ h₃ => @h (a₁, b₂) ⟨a₂, ⟨b₁, h₁, h₂⟩, h₃⟩,
    fun h _ ⟨a₂, ⟨b₁, h₁, h₂⟩, h₃⟩ => h _ a₂ b₁ _ h₁ h₂ h₃⟩
@[simp] theorem isDifunctionalSetRel_relToSetRel_iff (R : Rel α β) :
    IsDifunctionalSetRel (PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel R) ↔
      PaperLib.Data.Rel.FreydAllegoryRiguet.IsDifunctionalRel R := by
  rw [isDifunctionalSetRel_iff, PaperLib.Data.Rel.FreydAllegoryRiguet.isDifunctionalRel_iff]
  simp only [PaperLib.Data.Rel.FreydAllegoryRiguet.mem_relToSetRel]
theorem subset_setRelComp_inv_self (R : SetRel α β) : R ⊆ R ○ R.inv ○ R :=
  fun ⟨_, _⟩ hab => ⟨_, ⟨_, hab, hab⟩, hab⟩
theorem isDifunctionalSetRel_iff_eq (R : SetRel α β) :
    IsDifunctionalSetRel R ↔ R ○ R.inv ○ R = R := by
  rw [isDifunctionalSetRel_def]
  exact ⟨fun h => Set.Subset.antisymm h (subset_setRelComp_inv_self R), fun h => h.subset⟩
@[simp] theorem isDifunctionalSetRel_inv_iff (R : SetRel α β) :
    IsDifunctionalSetRel R.inv ↔ IsDifunctionalSetRel R := by
  rw [isDifunctionalSetRel_iff, isDifunctionalSetRel_iff]
  exact ⟨fun h a₁ a₂ b₁ b₂ h₁ h₂ h₃ => h b₂ b₁ a₂ a₁ h₃ h₂ h₁,
    fun h b₁ b₂ a₁ a₂ h₁ h₂ h₃ => h a₂ a₁ b₂ b₁ h₃ h₂ h₁⟩
theorem IsUnivalentSetRel.isDifunctional {R : SetRel α β} (hR : IsUnivalentSetRel R) :
    IsDifunctionalSetRel R := by
  rw [isDifunctionalSetRel_def, SetRel.comp_assoc]
  exact (SetRel.comp_subset_comp_right hR).trans (SetRel.comp_id R).subset
theorem IsInjectiveSetRel.isDifunctional {R : SetRel α β} (hR : IsInjectiveSetRel R) :
    IsDifunctionalSetRel R := by
  rw [isDifunctionalSetRel_def]
  exact (SetRel.comp_subset_comp_left hR).trans (SetRel.id_comp R).subset
theorem IsMapSetRel.isDifunctional {R : SetRel α β} (hR : IsMapSetRel R) :
    IsDifunctionalSetRel R := hR.1.isDifunctional

theorem isDifunctionalSetRel_iff_exists_disjoint_rectangles (R : SetRel α β) :
    IsDifunctionalSetRel R ↔
      ∃ (ι : Type max u v) (A : ι → Set α) (B : ι → Set β),
        Pairwise (fun i j => Disjoint (A i) (A j)) ∧
        Pairwise (fun i j => Disjoint (B i) (B j)) ∧
        ∀ a b, (a, b) ∈ R ↔ ∃ i, a ∈ A i ∧ b ∈ B i := by
  have h := PaperLib.Data.Rel.FreydAllegoryRiguet.isDifunctionalRel_iff_exists_disjoint_rectangles
    (PaperLib.Data.Rel.FreydAllegoryRiguet.setRelToRel R)
  rw [← isDifunctionalSetRel_relToSetRel_iff,
    PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel_setRelToRel]
    at h
  simpa only [PaperLib.Data.Rel.FreydAllegoryRiguet.setRelToRel_apply] using h
theorem isDifunctionalSetRel_iff_exists_quotient_equiv (R : SetRel α β) :
    IsDifunctionalSetRel R ↔
      ∃ (D : Set α) (C : Set β) (sD : Setoid D) (sC : Setoid C)
        (e : Quotient sD ≃ Quotient sC),
        ∀ a b, (a, b) ∈ R ↔
          ∃ (ha : a ∈ D) (hb : b ∈ C),
            e (Quotient.mk sD ⟨a, ha⟩) = Quotient.mk sC ⟨b, hb⟩ := by
  have h := PaperLib.Data.Rel.FreydAllegoryRiguet.riguet_difunctional_partialBijection_factor
    (PaperLib.Data.Rel.FreydAllegoryRiguet.setRelToRel R)
  rw [← isDifunctionalSetRel_relToSetRel_iff,
    PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel_setRelToRel]
    at h
  simpa only [PaperLib.Data.Rel.FreydAllegoryRiguet.setRelToRel_apply] using h
theorem isDifunctionalSetRel_iff_exists_partialEquiv_subquotient (R : SetRel α β) :
    IsDifunctionalSetRel R ↔
      ∃ (D : Set α) (C : Set β) (sD : Setoid D) (sC : Setoid C)
        (e : PartialEquiv (Quotient sD) (Quotient sC)),
        e.source = Set.univ ∧ e.target = Set.univ ∧
        ∀ a b, (a, b) ∈ R ↔
          ∃ (ha : a ∈ D) (hb : b ∈ C),
            e (Quotient.mk sD ⟨a, ha⟩) = Quotient.mk sC ⟨b, hb⟩ := by
  rw [isDifunctionalSetRel_iff_exists_quotient_equiv]
  constructor
  · rintro ⟨D, C, sD, sC, e, he⟩; exact ⟨D, C, sD, sC, e.toPartialEquiv, rfl, rfl, he⟩
  · rintro ⟨D, C, sD, sC, e, hsrc, htrg, he⟩
    let f : Quotient sD ≃ Quotient sC :=
      ⟨e, e.symm, fun q => e.left_inv (hsrc ▸ Set.mem_univ q),
        fun q => e.right_inv (htrg ▸ Set.mem_univ q)⟩
    exact ⟨D, C, sD, sC, f, he⟩

/-- Left block equivalence predicate on `α` induced by `R : SetRel α β`. -/
def setRelLeftBlockRel (R : SetRel α β) (a₁ a₂ : α) : Prop := a₁ = a₂ ∨ (a₁, a₂) ∈ R ○ R.inv
/-- Right block equivalence predicate on `β` induced by `R : SetRel α β`. -/
def setRelRightBlockRel (R : SetRel α β) (b₁ b₂ : β) : Prop := b₁ = b₂ ∨ (b₁, b₂) ∈ R.inv ○ R

theorem setRelLeftBlockRel_equivalence {R : SetRel α β} (hR : IsDifunctionalSetRel R) :
    Equivalence (setRelLeftBlockRel R) where
  refl _ := Or.inl rfl
  symm
    | Or.inl h => Or.inl h.symm
    | Or.inr ⟨b, h1, h2⟩ => Or.inr ⟨b, h2, h1⟩
  trans
    | Or.inl h1, h2 => h1 ▸ h2
    | h1, Or.inl h2 => h2 ▸ h1
    | Or.inr ⟨b₁, ha₁, ha₂⟩, Or.inr ⟨b₂, ha₂', ha₃⟩ =>
      Or.inr ⟨b₂, (isDifunctionalSetRel_iff R).mp hR _ _ b₁ b₂ ha₁ ha₂ ha₂', ha₃⟩
theorem setRelRightBlockRel_equivalence {R : SetRel α β} (hR : IsDifunctionalSetRel R) :
    Equivalence (setRelRightBlockRel R) where
  refl _ := Or.inl rfl
  symm
    | Or.inl h => Or.inl h.symm
    | Or.inr ⟨a, h1, h2⟩ => Or.inr ⟨a, h2, h1⟩
  trans
    | Or.inl h1, h2 => h1 ▸ h2
    | h1, Or.inl h2 => h2 ▸ h1
    | Or.inr ⟨a₁, hb₁, hb₂⟩, Or.inr ⟨a₂, hb₂', hb₃⟩ =>
      Or.inr ⟨a₂, (isDifunctionalSetRel_iff R).mp hR a₂ a₁ _ _ hb₂' hb₂ hb₁, hb₃⟩

/-- Setoid on `α` formed by domain quotient blocks of a difunctional `SetRel`. -/
def setRelLeftBlockSetoid {R : SetRel α β} (hR : IsDifunctionalSetRel R) : Setoid α :=
  ⟨setRelLeftBlockRel R, setRelLeftBlockRel_equivalence hR⟩
/-- Setoid on `β` formed by codomain quotient blocks of a difunctional `SetRel`. -/
def setRelRightBlockSetoid {R : SetRel α β} (hR : IsDifunctionalSetRel R) : Setoid β :=
  ⟨setRelRightBlockRel R, setRelRightBlockRel_equivalence hR⟩

private noncomputable def quotRightLift [Nonempty β]
    {R : SetRel α β} (hR : IsDifunctionalSetRel R) :
    Quotient (setRelLeftBlockSetoid hR) → Quotient (setRelRightBlockSetoid hR) :=
  Quotient.lift (fun a => by
    classical
    exact if ha : a ∈ R.dom then Quotient.mk (setRelRightBlockSetoid hR) (Classical.choose ha)
      else Quotient.mk (setRelRightBlockSetoid hR) (Classical.arbitrary β)) (by
    intro a₁ a₂ ha; classical
    rcases ha with rfl | ⟨b, ha₁b, ha₂b⟩
    · rfl
    · have h1 : a₁ ∈ R.dom := ⟨b, ha₁b⟩; have h2 : a₂ ∈ R.dom := ⟨b, ha₂b⟩
      rw [dite_eq_left h1, dite_eq_left h2]
      exact Quotient.sound (Or.inr ⟨a₂, (isDifunctionalSetRel_iff R).mp hR _ _ b _
        ha₂b ha₁b (Classical.choose_spec h1), Classical.choose_spec h2⟩))
private noncomputable def quotLeftLift [Nonempty α]
    {R : SetRel α β} (hR : IsDifunctionalSetRel R) :
    Quotient (setRelRightBlockSetoid hR) → Quotient (setRelLeftBlockSetoid hR) :=
  Quotient.lift (fun b => by
    classical
    exact if hb : b ∈ R.cod then Quotient.mk (setRelLeftBlockSetoid hR) (Classical.choose hb)
      else Quotient.mk (setRelLeftBlockSetoid hR) (Classical.arbitrary α)) (by
    intro b₁ b₂ hb; classical
    rcases hb with rfl | ⟨a, hab₁, hab₂⟩
    · rfl
    · have h1 : b₁ ∈ R.cod := ⟨a, hab₁⟩; have h2 : b₂ ∈ R.cod := ⟨a, hab₂⟩
      rw [dite_eq_left h1, dite_eq_left h2]
      exact Quotient.sound (Or.inr ⟨b₂, (isDifunctionalSetRel_iff R).mp hR _ a _ _
        (Classical.choose_spec h1) hab₁ hab₂, Classical.choose_spec h2⟩))
private theorem quotRightLift_mk [Nonempty β] {R : SetRel α β} (hR : IsDifunctionalSetRel R)
    {a : α} (ha : a ∈ R.dom) :
    quotRightLift hR (Quotient.mk (setRelLeftBlockSetoid hR) a) =
      Quotient.mk (setRelRightBlockSetoid hR) (Classical.choose ha) := by
  classical
  change (if ha' : a ∈ R.dom then Quotient.mk (setRelRightBlockSetoid hR) (Classical.choose ha')
    else Quotient.mk (setRelRightBlockSetoid hR) (Classical.arbitrary β)) = _
  rw [dite_eq_left ha]
private theorem quotLeftLift_mk [Nonempty α] {R : SetRel α β} (hR : IsDifunctionalSetRel R)
    {b : β} (hb : b ∈ R.cod) :
    quotLeftLift hR (Quotient.mk (setRelRightBlockSetoid hR) b) =
      Quotient.mk (setRelLeftBlockSetoid hR) (Classical.choose hb) := by
  classical
  change (if hb' : b ∈ R.cod then Quotient.mk (setRelLeftBlockSetoid hR) (Classical.choose hb')
    else Quotient.mk (setRelLeftBlockSetoid hR) (Classical.arbitrary α)) = _
  rw [dite_eq_left hb]

/-- Explicit `PartialEquiv` between quotient blocks on `α` and `β` induced by a difunctional
`SetRel α β` when `α` and `β` are nonempty. -/
noncomputable def setRelQuotientPartialEquiv [Nonempty α] [Nonempty β]
    {R : SetRel α β} (hR : IsDifunctionalSetRel R) :
    PartialEquiv (Quotient (setRelLeftBlockSetoid hR))
      (Quotient (setRelRightBlockSetoid hR)) where
  toFun := quotRightLift hR
  invFun := quotLeftLift hR
  source := Quotient.mk (setRelLeftBlockSetoid hR) '' R.dom
  target := Quotient.mk (setRelRightBlockSetoid hR) '' R.cod
  map_source' := by
    rintro _ ⟨a, ha, rfl⟩; rw [quotRightLift_mk hR ha]
    exact ⟨Classical.choose ha, ⟨a, Classical.choose_spec ha⟩, rfl⟩
  map_target' := by
    rintro _ ⟨b, hb, rfl⟩; rw [quotLeftLift_mk hR hb]
    exact ⟨Classical.choose hb, ⟨b, Classical.choose_spec hb⟩, rfl⟩
  left_inv' := by
    rintro _ ⟨a, ha, rfl⟩
    have hb : Classical.choose ha ∈ R.cod := ⟨a, Classical.choose_spec ha⟩
    rw [quotRightLift_mk hR ha, quotLeftLift_mk hR hb]
    exact Quotient.sound (Or.inr ⟨Classical.choose ha, Classical.choose_spec hb,
      Classical.choose_spec ha⟩)
  right_inv' := by
    rintro _ ⟨b, hb, rfl⟩
    have ha : Classical.choose hb ∈ R.dom := ⟨b, Classical.choose_spec hb⟩
    rw [quotLeftLift_mk hR hb, quotRightLift_mk hR ha]
    exact Quotient.sound (Or.inr ⟨Classical.choose hb, Classical.choose_spec ha,
      Classical.choose_spec hb⟩)

theorem setRelQuotientPartialEquiv_iff [Nonempty α] [Nonempty β]
    {R : SetRel α β} (hR : IsDifunctionalSetRel R) (a : α) (b : β) :
    (a, b) ∈ R ↔
      Quotient.mk (setRelLeftBlockSetoid hR) a ∈ (setRelQuotientPartialEquiv hR).source ∧
      Quotient.mk (setRelRightBlockSetoid hR) b ∈ (setRelQuotientPartialEquiv hR).target ∧
      setRelQuotientPartialEquiv hR (Quotient.mk (setRelLeftBlockSetoid hR) a) =
        Quotient.mk (setRelRightBlockSetoid hR) b := by
  constructor
  · intro hab
    have ha : a ∈ R.dom := ⟨b, hab⟩
    refine ⟨⟨a, ha, rfl⟩, ⟨b, ⟨a, hab⟩, rfl⟩, ?_⟩
    change quotRightLift hR (Quotient.mk (setRelLeftBlockSetoid hR) a) = _
    rw [quotRightLift_mk hR ha]
    exact Quotient.sound (Or.inr ⟨a, Classical.choose_spec ha, hab⟩)
  · rintro ⟨⟨a₀, ha₀, haeq⟩, _, hfeq⟩
    have ha : a ∈ R.dom := by
      rcases Quotient.exact haeq with rfl | ⟨b₀, _, hb₀⟩
      · exact ha₀
      · exact ⟨b₀, hb₀⟩
    change quotRightLift hR (Quotient.mk (setRelLeftBlockSetoid hR) a) = _ at hfeq
    rw [quotRightLift_mk hR ha] at hfeq
    rcases Quotient.exact hfeq with heq | ⟨a', ha'₁, ha'₂⟩
    · exact heq ▸ Classical.choose_spec ha
    · exact (isDifunctionalSetRel_iff R).mp hR a a' _ b (Classical.choose_spec ha) ha'₁ ha'₂

theorem isDifunctionalSetRel_iff_exists_partialEquiv_quotient [Nonempty α] [Nonempty β]
    (R : SetRel α β) :
    IsDifunctionalSetRel R ↔
      ∃ (sA : Setoid α) (sB : Setoid β) (e : PartialEquiv (Quotient sA) (Quotient sB)),
        ∀ a b, (a, b) ∈ R ↔
          Quotient.mk sA a ∈ e.source ∧
          Quotient.mk sB b ∈ e.target ∧
          e (Quotient.mk sA a) = Quotient.mk sB b := by
  constructor
  · intro hR
    exact ⟨setRelLeftBlockSetoid hR, setRelRightBlockSetoid hR,
      setRelQuotientPartialEquiv hR, setRelQuotientPartialEquiv_iff hR⟩
  · rintro ⟨sA, sB, e, he⟩
    rw [isDifunctionalSetRel_iff]
    intro a₁ a₂ b₁ b₂ h₁ h₂ h₃
    rcases (he a₁ b₁).mp h₁ with ⟨hs₁, _, he₁⟩
    rcases (he a₂ b₁).mp h₂ with ⟨_, _, he₂⟩
    rcases (he a₂ b₂).mp h₃ with ⟨_, ht₂, he₃⟩
    exact (he a₁ b₂).mpr ⟨hs₁, ht₂, (he₁.trans he₂.symm).trans he₃⟩

/-- Concrete two-block difunctional `SetRel` on `Fin 4`, reusing `twoBlockFin4Rel`. -/
def twoBlockFin4SetRel : SetRel (Fin 4) (Fin 4) :=
  PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel
    PaperLib.Data.Rel.FreydAllegoryRiguet.twoBlockFin4Rel
theorem twoBlockFin4SetRel_def :
    twoBlockFin4SetRel =
      PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel
        PaperLib.Data.Rel.FreydAllegoryRiguet.twoBlockFin4Rel := by
  rfl
@[simp] theorem mem_twoBlockFin4SetRel (a b : Fin 4) :
    (a, b) ∈ twoBlockFin4SetRel ↔ (a.val < 2 ∧ b.val < 2) ∨ (2 ≤ a.val ∧ 2 ≤ b.val) := by
  simp only [twoBlockFin4SetRel_def, PaperLib.Data.Rel.FreydAllegoryRiguet.mem_relToSetRel,
    PaperLib.Data.Rel.FreydAllegoryRiguet.twoBlockFin4Rel_apply]
theorem isDifunctionalSetRel_twoBlockFin4SetRel : IsDifunctionalSetRel twoBlockFin4SetRel := by
  rw [twoBlockFin4SetRel_def, isDifunctionalSetRel_relToSetRel_iff]
  exact PaperLib.Data.Rel.FreydAllegoryRiguet.isDifunctionalRel_twoBlockFin4Rel
theorem fullRelAlgebra_twoBlockFin4_isDifunctional :
    let a : FullRelAlgebra (Fin 4) := FullRelAlgebra.ofSetRel twoBlockFin4SetRel
    a * star a * a = a ∧ a ≠ ⊥ ∧ a ≠ ⊤ := by
  refine ⟨FullRelAlgebra.ext ((isDifunctionalSetRel_iff_eq _).mp
    isDifunctionalSetRel_twoBlockFin4SetRel), fun h => ?_, fun h => ?_⟩
  · have h0 : ((0 : Fin 4), (0 : Fin 4)) ∈ (⊥ : FullRelAlgebra (Fin 4)) :=
      h ▸ (mem_twoBlockFin4SetRel 0 0).mpr (Or.inl ⟨by decide, by decide⟩)
    exact FullRelAlgebra.mem_bot.mp h0
  · have h1 : ((0 : Fin 4), (2 : Fin 4)) ∈ FullRelAlgebra.ofSetRel twoBlockFin4SetRel :=
      h.symm ▸ FullRelAlgebra.mem_top.mpr trivial
    exact (by decide : ¬ (((0 : Fin 4).val < 2 ∧ (2 : Fin 4).val < 2) ∨
      (2 ≤ (0 : Fin 4).val ∧ 2 ≤ (2 : Fin 4).val))) ((mem_twoBlockFin4SetRel 0 2).mp h1)
theorem not_isUnivalentSetRel_twoBlockFin4SetRel : ¬ IsUnivalentSetRel twoBlockFin4SetRel := by
  rw [twoBlockFin4SetRel_def, isUnivalentSetRel_relToSetRel_iff]
  exact PaperLib.Data.Rel.FreydAllegoryRiguet.not_isUnivalentRel_twoBlockFin4Rel
theorem not_isInjectiveSetRel_twoBlockFin4SetRel : ¬ IsInjectiveSetRel twoBlockFin4SetRel := by
  rw [twoBlockFin4SetRel_def, isInjectiveSetRel_relToSetRel_iff]
  exact PaperLib.Data.Rel.FreydAllegoryRiguet.not_isInjectiveRel_twoBlockFin4Rel
theorem not_isDifunctionalSetRel_le_fin2 :
    ¬ IsDifunctionalSetRel ({ p : Fin 2 × Fin 2 | p.1 ≤ p.2 }) := by
  have heq : ({ p : Fin 2 × Fin 2 | p.1 ≤ p.2 } : SetRel (Fin 2) (Fin 2)) =
      PaperLib.Data.Rel.FreydAllegoryRiguet.relToSetRel (fun a b : Fin 2 => a ≤ b) := by
    ext ⟨a, b⟩; simp only [Set.mem_ofPred_eq, PaperLib.Data.Rel.FreydAllegoryRiguet.mem_relToSetRel]
  rw [heq, isDifunctionalSetRel_relToSetRel_iff]
  exact PaperLib.Data.Rel.FreydAllegoryRiguet.not_isDifunctionalRel_le_fin2

/-- **Headline Theorem 3**: Riguet's characterizations of difunctional `SetRel` relations via
`R ○ R.inv ○ R = R`, disjoint rectangular blocks, `PartialEquiv` quotient representations, and
concrete `Fin 4` and `Fin 2` non-vacuity and sharpness witnesses. -/
theorem rel_difunctionalRiguet_partialEquiv (R : SetRel α β) :
    (IsDifunctionalSetRel R ↔ R ○ R.inv ○ R = R) ∧
    (IsDifunctionalSetRel R ↔
      ∃ (ι : Type max u v) (A : ι → Set α) (B : ι → Set β),
        Pairwise (fun i j => Disjoint (A i) (A j)) ∧
        Pairwise (fun i j => Disjoint (B i) (B j)) ∧
        ∀ a b, (a, b) ∈ R ↔ ∃ i, a ∈ A i ∧ b ∈ B i) ∧
    (IsDifunctionalSetRel R ↔
      ∃ (D : Set α) (C : Set β) (sD : Setoid D) (sC : Setoid C)
        (e : PartialEquiv (Quotient sD) (Quotient sC)),
        e.source = Set.univ ∧ e.target = Set.univ ∧
        ∀ a b, (a, b) ∈ R ↔
          ∃ (ha : a ∈ D) (hb : b ∈ C),
            e (Quotient.mk sD ⟨a, ha⟩) = Quotient.mk sC ⟨b, hb⟩) ∧
    (Nonempty α → Nonempty β →
      (IsDifunctionalSetRel R ↔
        ∃ (sA : Setoid α) (sB : Setoid β) (e : PartialEquiv (Quotient sA) (Quotient sB)),
          ∀ a b, (a, b) ∈ R ↔
            Quotient.mk sA a ∈ e.source ∧
            Quotient.mk sB b ∈ e.target ∧
            e (Quotient.mk sA a) = Quotient.mk sB b)) ∧
    (IsDifunctionalSetRel twoBlockFin4SetRel ∧
      ¬ IsUnivalentSetRel twoBlockFin4SetRel ∧
      ¬ IsInjectiveSetRel twoBlockFin4SetRel) ∧
    (∃ (sA : Setoid (Fin 4)) (sB : Setoid (Fin 4))
        (e : PartialEquiv (Quotient sA) (Quotient sB)),
      ∀ a b, (a, b) ∈ twoBlockFin4SetRel ↔
        Quotient.mk sA a ∈ e.source ∧
        Quotient.mk sB b ∈ e.target ∧
        e (Quotient.mk sA a) = Quotient.mk sB b) ∧
    ¬ IsDifunctionalSetRel ({ p : Fin 2 × Fin 2 | p.1 ≤ p.2 }) :=
  ⟨isDifunctionalSetRel_iff_eq R,
    isDifunctionalSetRel_iff_exists_disjoint_rectangles R,
    isDifunctionalSetRel_iff_exists_partialEquiv_subquotient R,
    fun _ _ => isDifunctionalSetRel_iff_exists_partialEquiv_quotient R,
    ⟨isDifunctionalSetRel_twoBlockFin4SetRel,
      not_isUnivalentSetRel_twoBlockFin4SetRel,
      not_isInjectiveSetRel_twoBlockFin4SetRel⟩,
    (isDifunctionalSetRel_iff_exists_partialEquiv_quotient twoBlockFin4SetRel).mp
      isDifunctionalSetRel_twoBlockFin4SetRel,
    not_isDifunctionalSetRel_le_fin2⟩

end DifunctionalAndRiguet

end PaperLib.Data.Rel.SchroderDedekindResidual
