module

public import PaperLib.Algebra.Quandle.Quotient
public import PaperLib.Algebra.Quandle.Constructions

import Mathlib.Tactic.Group

/-!
# Rack and Quandle Coverings

Building on `PaperLib.Algebra.Quandle.Basic`, `PaperLib.Algebra.Quandle.Quotient`, and
`PaperLib.Algebra.Quandle.Constructions`, this module formalizes Eisermann's notion of rack and
quandle coverings in the left-action convention, establishes closure properties and the retraction
quotient covering, analyzes composition of coverings (`IsCovering.comp`, with a concrete
non-composition witness `R_4 →◃ R_2 →◃ Shelf.Trivial PUnit`), and characterizes coverings of
conjugation quandles, core quandles, and dihedral quandles (`R_{2n} → R_n`).

## Main declarations
- `ShelfHom.IsCovering`, `ShelfHom.isCovering_def`, `ShelfHom.isCovering_iff`,
  `ShelfHom.IsCovering.surjective`, `ShelfHom.IsCovering.act_eq_of_map_eq`,
  `ShelfHom.IsCovering.invAct_eq_of_map_eq`, `ShelfHom.IsCovering.innerAut_eq_of_map_eq`,
  `ShelfHom.isCovering_iff_ker_le_retractSetoid`: covering morphisms, fiberwise constancy of left
  translations and inner automorphisms, and kernel characterization via `Rack.retractSetoid`.
- `ShelfHom.isCovering_id`, `ShelfEquiv.isCovering`, `ShelfHom.IsCovering.comp`,
  `ShelfHom.IsCovering.comp_of_isFaithful`, `Rack.isCovering_retHom`,
  `ShelfHom.isCovering_fst_trivial`: identity, equivalence, composition (with central/faithful
  intermediate codomain), retraction quotient, and trivial-fiber product coverings, plus the
  non-composition witness `Quandle.exists_isCovering_not_comp`.
- `Quandle.isCovering_conjMap_iff`, `Quandle.isCovering_coreMap_iff`: exact covering criteria for
  group homomorphisms on conjugation quandles (`Function.Surjective f ∧ f.ker ≤ Subgroup.center G`)
  and Takasaki--Joyce core quandles
  (`Function.Surjective f ∧ f.ker ≤ Subgroup.center G ∧ ∀ z ∈ f.ker, z ^ 2 = 1`).
- `Quandle.dihedralModHom`, `Quandle.toZMod_dihedralModHom`, `Quandle.dihedralModHom_ofZMod`,
  `Quandle.isCovering_dihedralModHom_two_mul`: modular dihedral projections `R_m →◃ R_n` for
  `n ∣ m` and proof that `R_{2n} →◃ R_n` is a covering, together with `[Nontrivial]` positive
  (`R_6 →◃ R_3`) and negative (`R_9 →◃ R_3`) witnesses.
-/

@[expose] public section

open scoped Quandles

/-! ### Covering Morphisms of Shelves, Racks, and Quandles -/

namespace ShelfHom

section Shelf

variable {S₁ S₂ S₃ : Type*} [Shelf S₁] [Shelf S₂] [Shelf S₃]

/-- A shelf homomorphism `p : S₁ →◃ S₂` is a **covering** (Eisermann) if `p` is surjective and
elements in the same fiber induce identical left translations
(`p x = p x' → ∀ y, x ◃ y = x' ◃ y`). -/
def IsCovering (p : S₁ →◃ S₂) : Prop :=
  Function.Surjective p ∧ ∀ ⦃x x' : S₁⦄, p x = p x' → ∀ y : S₁, x ◃ y = x' ◃ y

/-- Definitional unfolding of `ShelfHom.IsCovering`. -/
theorem isCovering_def (p : S₁ →◃ S₂) :
    p.IsCovering =
      (Function.Surjective p ∧ ∀ ⦃x x' : S₁⦄, p x = p x' → ∀ y : S₁, x ◃ y = x' ◃ y) := rfl

/-- Characterization of `ShelfHom.IsCovering p` via surjectivity and fiberwise left-action
constancy. -/
@[simp, grind =] theorem isCovering_iff (p : S₁ →◃ S₂) :
    p.IsCovering ↔
      Function.Surjective p ∧ ∀ ⦃x x' : S₁⦄, p x = p x' → ∀ y : S₁, x ◃ y = x' ◃ y :=
  Iff.rfl

/-- Surjectivity of a covering morphism `p : S₁ →◃ S₂`. -/
theorem IsCovering.surjective {p : S₁ →◃ S₂} (hp : p.IsCovering) : Function.Surjective p := hp.1

/-- Elements in the same fiber of a covering `p : S₁ →◃ S₂` act identically by `◃` on `S₁`. -/
theorem IsCovering.act_eq_of_map_eq {p : S₁ →◃ S₂} (hp : p.IsCovering) {x x' : S₁}
    (h : p x = p x') (y : S₁) : x ◃ y = x' ◃ y :=
  hp.2 h y

/-- The identity shelf homomorphism `ShelfHom.id S` is a covering. -/
theorem isCovering_id (S : Type*) [Shelf S] : (ShelfHom.id S).IsCovering :=
  ⟨Function.surjective_id, fun _ _ h _ ↦ congrArg (· ◃ _) h⟩

/-- Composition of two covering morphisms `p : S₁ →◃ S₂` and `q : S₂ →◃ S₃` is a covering
whenever `q` has trivial fibers (`Function.Injective q`, i.e., `q` is an isomorphism). -/
theorem IsCovering.comp {q : S₂ →◃ S₃} {p : S₁ →◃ S₂}
    (hq : q.IsCovering) (hqinj : Function.Injective q) (hp : p.IsCovering) :
    (q.comp p).IsCovering :=
  ⟨hq.surjective.comp hp.surjective, fun _ _ hxx' y ↦ hp.act_eq_of_map_eq (hqinj hxx') y⟩

/-- Composition of two rack coverings `p : R₁ →◃ R₂` and `q : R₂ →◃ R₃` is a covering whenever
the intermediate rack `R₂` is faithful. -/
theorem IsCovering.comp_of_isFaithful {R₁ R₂ R₃ : Type*} [Rack R₁] [Rack R₂] [Rack R₃]
    (hR₂ : Rack.IsFaithful R₂) {q : R₂ →◃ R₃} {p : R₁ →◃ R₂}
    (hq : q.IsCovering) (hp : p.IsCovering) : (q.comp p).IsCovering := by
  refine ⟨hq.surjective.comp hp.surjective, fun {x x'} hxx' y ↦ ?_⟩
  have hp_eq : p x = p x' := (Rack.isFaithful_iff.mp hR₂) _ _ (hq.act_eq_of_map_eq hxx')
  exact hp.act_eq_of_map_eq hp_eq y

end Shelf

end ShelfHom

namespace ShelfEquiv

/-- Every shelf equivalence `e : S₁ ≃◃ S₂` has underlying covering morphism `e.toShelfHom`. -/
theorem isCovering {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂] (e : S₁ ≃◃ S₂) :
    e.toShelfHom.IsCovering :=
  ⟨e.surjective, fun _ _ h _ ↦ congrArg (· ◃ _) (e.injective h)⟩

end ShelfEquiv

namespace ShelfHom

section Rack

variable {R₁ R₂ : Type*} [Rack R₁] [Rack R₂]

/-- Elements in the same fiber of a rack covering `p : R₁ →◃ R₂` induce identical inverse left
actions `◃⁻¹` on `R₁`. -/
theorem IsCovering.invAct_eq_of_map_eq {p : R₁ →◃ R₂} (hp : p.IsCovering) {x x' : R₁}
    (h : p x = p x') (y : R₁) : x ◃⁻¹ y = x' ◃⁻¹ y := by
  refine (Rack.left_cancel x).mp ?_
  rw [Rack.act_invAct_eq, hp.act_eq_of_map_eq h, Rack.act_invAct_eq]

/-- Elements in the same fiber of a rack covering `p : R₁ →◃ R₂` induce the same inner
automorphism `Rack.innerAut`. -/
theorem IsCovering.innerAut_eq_of_map_eq {p : R₁ →◃ R₂} (hp : p.IsCovering) {x x' : R₁}
    (h : p x = p x') : Rack.innerAut x = Rack.innerAut x' :=
  ShelfEquiv.ext fun y ↦ hp.act_eq_of_map_eq h y

/-- A rack homomorphism `p : R₁ →◃ R₂` is a covering iff `p` is surjective and its kernel
equivalence relation is contained in `Rack.retractSetoid R₁`. -/
theorem isCovering_iff_ker_le_retractSetoid (p : R₁ →◃ R₂) :
    p.IsCovering ↔ Function.Surjective p ∧ Setoid.ker p ≤ Rack.retractSetoid R₁ :=
  Iff.rfl

/-- First projection `S × Shelf.Trivial X →◃ S` is a covering whenever `X` is nonempty. -/
theorem isCovering_fst_trivial (S X : Type*) [Shelf S] [Nonempty X] :
    (ShelfHom.fst S (Shelf.Trivial X)).IsCovering := by
  refine ⟨fun s ↦ ?_, fun {p p'} h y ↦ Prod.ext (congrArg (· ◃ y.1) h) rfl⟩
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨(s, Shelf.Trivial.ofVal x), rfl⟩

end Rack

end ShelfHom

namespace Rack

/-- The canonical retraction quotient homomorphism `Rack.retHom R : R →◃ Rack.Ret R` is a
covering. -/
theorem isCovering_retHom (R : Type*) [Rack R] : (retHom R).IsCovering :=
  ⟨surjective_retHom R, fun {_ _} h z ↦
    (retMk_eq_iff.mp (by simpa only [retHom_apply] using h)) z⟩

end Rack

/-! ### Group Conjugation, Core, and Dihedral Coverings -/

namespace Quandle

section GroupCoverings

/-- A conjugation quandle homomorphism `Quandle.Conj.map f : Conj G →◃ Conj H` induced by a group
homomorphism `f : G →* H` is a covering iff `f` is surjective and `f.ker ≤ Subgroup.center G`. -/
theorem isCovering_conjMap_iff {G H : Type*} [Group G] [Group H] (f : G →* H) :
    (Conj.map f).IsCovering ↔ Function.Surjective f ∧ f.ker ≤ Subgroup.center G := by
  rw [ShelfHom.isCovering_iff]
  refine and_congr Iff.rfl ⟨fun hker z hz ↦ Subgroup.mem_center_iff.mpr fun y ↦ ?_,
    fun hle x x' hxx' y ↦ ?_⟩
  · have hzf : Conj.map f (z : Conj G) = Conj.map f (1 : Conj G) :=
      (map_one f).symm ▸ (f.mem_ker.mp hz)
    have hact := hker hzf (y : Conj G)
    simp only [conj_act_eq_conj, one_mul, inv_one, mul_one] at hact
    exact eq_mul_inv_iff_mul_eq.mp hact.symm
  · have hmem : x'⁻¹ * x ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv]
      have hf : f x = f x' := hxx'
      rw [hf, inv_mul_cancel]
    have hcenter : ∀ g : G, g * (x'⁻¹ * x) = (x'⁻¹ * x) * g :=
      Subgroup.mem_center_iff.mp (hle hmem)
    change (x : G) * (y : G) * (x : G)⁻¹ = (x' : G) * (y : G) * (x' : G)⁻¹
    calc (x : G) * y * x⁻¹
        = (x' * (x'⁻¹ * x)) * y * (x' * (x'⁻¹ * x))⁻¹ := by group
      _ = x' * ((x'⁻¹ * x) * y) * ((x'⁻¹ * x)⁻¹ * x'⁻¹) := by group
      _ = x' * (y * (x'⁻¹ * x)) * ((x'⁻¹ * x)⁻¹ * x'⁻¹) := by rw [← hcenter y]
      _ = x' * y * x'⁻¹ := by group

/-- A core quandle homomorphism `Quandle.Core.map f : Core G →◃ Core H` induced by a group
homomorphism `f : G →* H` is a covering iff `f` is surjective, `f.ker ≤ Subgroup.center G`, and
every `z ∈ f.ker` satisfies `z ^ 2 = 1`. -/
theorem isCovering_coreMap_iff {G H : Type*} [Group G] [Group H] (f : G →* H) :
    (Core.map f).IsCovering ↔
      Function.Surjective f ∧ f.ker ≤ Subgroup.center G ∧ ∀ z ∈ f.ker, z ^ 2 = 1 := by
  rw [ShelfHom.isCovering_iff]
  have hsurj : Function.Surjective (Core.map f) ↔ Function.Surjective f :=
    ⟨fun h y ↦ let ⟨x, hx⟩ := h (.ofVal y); ⟨x.val, congrArg Core.val hx⟩,
      fun h y ↦ let ⟨g, hg⟩ := h y.val; ⟨.ofVal g, Core.ext hg⟩⟩
  refine and_congr hsurj ⟨fun hker ↦ ?_, fun ⟨hcenter, hsq⟩ x x' hxx' y ↦ ?_⟩
  · have hfib : ∀ z ∈ f.ker, ∀ y : G, z * y⁻¹ * z = y⁻¹ := fun z hz y ↦ by
      have hzf : Core.map f (.ofVal z) = Core.map f (.ofVal 1) := by
        ext; simp [f.mem_ker.mp hz]
      have hact := congrArg Core.val (hker hzf (.ofVal y))
      simpa only [Core.act_eq, Core.val_ofVal, one_mul, mul_one] using hact
    refine ⟨fun z hz ↦ Subgroup.mem_center_iff.mpr fun g ↦ ?_, fun z hz ↦ ?_⟩
    · have hz2 : z ^ 2 = 1 := by simpa only [sq, inv_one, mul_one] using hfib z hz 1
      have h1 := hfib z hz g⁻¹
      rw [inv_inv] at h1
      calc g * z = (z * g * z) * z := by rw [h1]
        _ = z * g * (z * z) := by group
        _ = z * g * 1 := by rw [← sq, hz2]
        _ = z * g := mul_one _
    · simpa only [sq, inv_one, mul_one] using hfib z hz 1
  · have hmem : x.val⁻¹ * x'.val ∈ f.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv]
      have hf : f x.val = f x'.val := congrArg Core.val hxx'
      rw [hf, inv_mul_cancel]
    have hc : x.val⁻¹ * x'.val ∈ Subgroup.center G := hcenter hmem
    have hsqz : (x.val⁻¹ * x'.val) ^ 2 = 1 := hsq _ hmem
    have hcomm : ∀ g : G, g * (x.val⁻¹ * x'.val) = (x.val⁻¹ * x'.val) * g :=
      Subgroup.mem_center_iff.mp hc
    ext
    simp only [Core.act_eq, Core.val_ofVal]
    calc x.val * y.val⁻¹ * x.val
        = x.val * y.val⁻¹ * x.val * (x.val⁻¹ * x'.val) ^ 2 := by rw [hsqz, mul_one]
      _ = x.val * y.val⁻¹ * (x.val * (x.val⁻¹ * x'.val)) * (x.val⁻¹ * x'.val) := by
          rw [sq]; group
      _ = x.val * y.val⁻¹ * ((x.val⁻¹ * x'.val) * x.val) * (x.val⁻¹ * x'.val) := by
          rw [← hcomm x.val]
      _ = x.val * (y.val⁻¹ * (x.val⁻¹ * x'.val)) * (x.val * (x.val⁻¹ * x'.val)) := by group
      _ = x.val * ((x.val⁻¹ * x'.val) * y.val⁻¹) * x'.val := by
          rw [hcomm y.val⁻¹]; group
      _ = x'.val * y.val⁻¹ * x'.val := by
          calc x.val * ((x.val⁻¹ * x'.val) * y.val⁻¹) * x'.val
              = (x.val * (x.val⁻¹ * x'.val)) * y.val⁻¹ * x'.val := by group
            _ = x'.val * y.val⁻¹ * x'.val := by group

end GroupCoverings

section DihedralCoverings

/-- Modular projection homomorphism `Quandle.Dihedral m →◃ Quandle.Dihedral n` induced by
`ZMod.castHom h (ZMod n)` whenever `n ∣ m`. -/
def dihedralModHom (m n : ℕ) (h : n ∣ m) : Dihedral m →◃ Dihedral n where
  toFun x := Dihedral.ofZMod (ZMod.castHom h (ZMod n) (Dihedral.toZMod x))
  map_act' {x y} := Dihedral.ext <| by
    simp only [Dihedral.toZMod_act, Dihedral.toZMod_ofZMod, map_sub, map_mul, map_ofNat]

/-- Definitional unfolding of `Quandle.dihedralModHom`. -/
theorem dihedralModHom_def (m n : ℕ) (h : n ∣ m) :
    ⇑(dihedralModHom m n h) = fun x ↦
      Dihedral.ofZMod (ZMod.castHom h (ZMod n) (Dihedral.toZMod x)) := rfl

/-- Coordinate evaluation of `Quandle.dihedralModHom m n h x` in `ZMod n`. -/
@[simp, grind =] theorem toZMod_dihedralModHom (m n : ℕ) (h : n ∣ m) (x : Dihedral m) :
    Dihedral.toZMod (dihedralModHom m n h x) = ZMod.castHom h (ZMod n) (Dihedral.toZMod x) :=
  rfl

/-- Evaluation of `Quandle.dihedralModHom m n h` on `Dihedral.ofZMod a`. -/
@[simp, grind =] theorem dihedralModHom_ofZMod (m n : ℕ) (h : n ∣ m) (a : ZMod m) :
    dihedralModHom m n h (Dihedral.ofZMod a) = Dihedral.ofZMod (ZMod.castHom h (ZMod n) a) :=
  rfl

/-- `Quandle.dihedralModHom m n h` is always surjective. -/
theorem surjective_dihedralModHom (m n : ℕ) (h : n ∣ m) :
    Function.Surjective (dihedralModHom m n h) := fun y ↦ by
  obtain ⟨x, hx⟩ := ZMod.castHom_surjective h (Dihedral.toZMod y)
  exact ⟨Dihedral.ofZMod x, Dihedral.ext hx⟩

/-- For every `n : ℕ` (both `n = 0` and `n ≠ 0`), the canonical halving projection
`dihedralModHom (2 * n) n : Dihedral (2 * n) →◃ Dihedral n` is a quandle covering. -/
theorem isCovering_dihedralModHom_two_mul (n : ℕ) :
    (dihedralModHom (2 * n) n (dvd_mul_left n 2)).IsCovering := by
  rw [ShelfHom.isCovering_iff]
  refine ⟨surjective_dihedralModHom (2 * n) n (dvd_mul_left n 2), fun {x x'} hxx' y ↦ ?_⟩
  have hcast :
      ZMod.castHom (dvd_mul_left n 2) (ZMod n) (Dihedral.toZMod x - Dihedral.toZMod x') = 0 := by
    rw [map_sub, sub_eq_zero]
    simpa only [toZMod_dihedralModHom] using congrArg Dihedral.toZMod hxx'
  have htwo : 2 * (Dihedral.toZMod x - Dihedral.toZMod x') = 0 := by
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Dihedral.toZMod x - Dihedral.toZMod x')
    rw [← hk, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hcast
    obtain ⟨q, hq⟩ := hcast
    rw [← hk, ← Int.cast_ofNat (n := 2), ← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
    refine ⟨q, ?_⟩
    push_cast
    rw [hq]
    ring
  have hmul : 2 * Dihedral.toZMod x = 2 * Dihedral.toZMod x' :=
    sub_eq_zero.mp (by rw [mul_sub] at htwo; exact htwo)
  ext
  simp only [Dihedral.toZMod_act, hmul]

/-- Positive `[Nontrivial]` covering witness: `dihedralModHom 6 3 : Dihedral 6 →◃ Dihedral 3`
is a covering onto a nontrivial quandle. -/
theorem isCovering_dihedralModHom_six_three :
    (dihedralModHom 6 3 ⟨2, rfl⟩).IsCovering := by
  rw [ShelfHom.isCovering_iff]
  refine ⟨surjective_dihedralModHom 6 3 ⟨2, rfl⟩, fun {x x'} hxx' y ↦ ?_⟩
  have h23 := (isCovering_dihedralModHom_two_mul 3).act_eq_of_map_eq
    (x := Dihedral.ofZMod (Dihedral.toZMod x : ZMod 6))
    (x' := Dihedral.ofZMod (Dihedral.toZMod x' : ZMod 6))
    (by
      ext
      simpa only [toZMod_dihedralModHom, Dihedral.toZMod_ofZMod] using
        congrArg Dihedral.toZMod hxx')
    (Dihedral.ofZMod (Dihedral.toZMod y : ZMod 6))
  exact Dihedral.ext (congrArg Dihedral.toZMod h23)

/-- Negative `[Nontrivial]` witness: `dihedralModHom 9 3 : Dihedral 9 →◃ Dihedral 3` is
surjective yet not a covering (`0` and `3` lie in the same fiber, yet `0 ◃ 0 = 0 ≠ 6 = 3 ◃ 0`). -/
theorem not_isCovering_dihedralModHom_nine_three :
    ¬ (dihedralModHom 9 3 ⟨3, rfl⟩).IsCovering := by
  rw [ShelfHom.isCovering_iff]
  rintro ⟨_, hcov⟩
  have h03 : dihedralModHom 9 3 ⟨3, rfl⟩ (Dihedral.ofZMod 0) =
      dihedralModHom 9 3 ⟨3, rfl⟩ (Dihedral.ofZMod 3) := by
    ext; decide
  have hbad := congrArg Dihedral.toZMod (hcov h03 (Dihedral.ofZMod 0))
  simp only [Dihedral.toZMod_act, Dihedral.toZMod_ofZMod] at hbad
  exact absurd hbad (by decide)

/-- Witness showing that covering morphisms do not compose unconditionally when the intermediate
rack is not faithful: `dihedralModHom 4 2` and `Dihedral 2 →◃ Shelf.Trivial PUnit` are coverings,
whereas their composite is not (`0` and `1` map to `()` yet `0 ◃ 0 = 0 ≠ 2 = 1 ◃ 0`). -/
theorem exists_isCovering_not_comp :
    ∃ (Q₁ Q₂ Q₃ : Type) (_ : Quandle Q₁) (_ : Quandle Q₂) (_ : Quandle Q₃)
      (p : Q₁ →◃ Q₂) (q : Q₂ →◃ Q₃),
      p.IsCovering ∧ q.IsCovering ∧ ¬ (q.comp p).IsCovering := by
  let p : Dihedral 4 →◃ Dihedral 2 := dihedralModHom 4 2 ⟨2, rfl⟩
  let q : Dihedral 2 →◃ Shelf.Trivial PUnit := ⟨fun _ ↦ Shelf.Trivial.ofVal .unit, rfl⟩
  refine ⟨Dihedral 4, Dihedral 2, Shelf.Trivial PUnit,
    inferInstance, inferInstance, inferInstance, p, q, ?_, ?_, ?_⟩
  · rw [ShelfHom.isCovering_iff]
    refine ⟨surjective_dihedralModHom 4 2 ⟨2, rfl⟩, fun {x x'} hxx' y ↦ ?_⟩
    have h22 := (isCovering_dihedralModHom_two_mul 2).act_eq_of_map_eq
      (x := Dihedral.ofZMod (Dihedral.toZMod x : ZMod 4))
      (x' := Dihedral.ofZMod (Dihedral.toZMod x' : ZMod 4))
      (by
        ext
        simpa only [toZMod_dihedralModHom, Dihedral.toZMod_ofZMod] using
          congrArg Dihedral.toZMod (show dihedralModHom 4 2 ⟨2, rfl⟩ x =
            dihedralModHom 4 2 ⟨2, rfl⟩ x' from hxx'))
      (Dihedral.ofZMod (Dihedral.toZMod y : ZMod 4))
    exact Dihedral.ext (congrArg Dihedral.toZMod h22)
  · refine ⟨fun u ↦ ⟨Dihedral.ofZMod 0, Subsingleton.elim _ _⟩, fun {x x'} _ y ↦ ?_⟩
    ext
    simp only [Dihedral.toZMod_act]
    generalize Dihedral.toZMod x = a, Dihedral.toZMod x' = b, Dihedral.toZMod y = c
    revert a b c; decide
  · rw [ShelfHom.isCovering_iff]
    rintro ⟨_, hcov⟩
    have h01 : q.comp p (Dihedral.ofZMod 0) = q.comp p (Dihedral.ofZMod 1) := rfl
    have hbad := congrArg Dihedral.toZMod (hcov h01 (Dihedral.ofZMod 0))
    simp only [Dihedral.toZMod_act, Dihedral.toZMod_ofZMod] at hbad
    exact absurd hbad (by decide)

end DihedralCoverings

end Quandle

namespace ShelfHom

/-- Nontrivial positive and negative witnesses for `ShelfHom.IsCovering`:
`dihedralModHom 6 3` is a covering between nontrivial quandles, whereas `dihedralModHom 9 3` is a
surjective quandle homomorphism between nontrivial quandles that is not a covering. -/
theorem exists_nontrivial_isCovering_and_not :
    (∃ (Q₁ Q₂ : Type) (_ : Quandle Q₁) (_ : Quandle Q₂) (_ : Nontrivial Q₁) (_ : Nontrivial Q₂)
      (p : Q₁ →◃ Q₂), p.IsCovering) ∧
    (∃ (Q₁ Q₂ : Type) (_ : Quandle Q₁) (_ : Quandle Q₂) (_ : Nontrivial Q₁) (_ : Nontrivial Q₂)
      (p : Q₁ →◃ Q₂), Function.Surjective p ∧ ¬ p.IsCovering) :=
  have : Fact (1 < 6) := ⟨by decide⟩
  have : Fact (1 < 3) := ⟨by decide⟩
  have : Fact (1 < 9) := ⟨by decide⟩
  ⟨⟨Quandle.Dihedral 6, Quandle.Dihedral 3, inferInstance, inferInstance, inferInstance,
      inferInstance, Quandle.dihedralModHom 6 3 ⟨2, rfl⟩,
      Quandle.isCovering_dihedralModHom_six_three⟩,
   ⟨Quandle.Dihedral 9, Quandle.Dihedral 3, inferInstance, inferInstance, inferInstance,
      inferInstance, Quandle.dihedralModHom 9 3 ⟨3, rfl⟩,
      Quandle.surjective_dihedralModHom 9 3 ⟨3, rfl⟩,
      Quandle.not_isCovering_dihedralModHom_nine_three⟩⟩

end ShelfHom

end
