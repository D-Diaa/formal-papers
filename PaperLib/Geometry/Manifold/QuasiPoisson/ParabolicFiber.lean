module

public import Mathlib.Algebra.Lie.Prod
public import TauCeti.Algebra.Lie.Killing.Duality
public import TauCeti.Algebra.Lie.Sl2.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Prod
import Mathlib.Algebra.Lie.CartanCriterion
import TauCeti.Algebra.Lie.GeneralLinear.Radical

/-!
# Parabolic Fiber Products, Universal Torus Transfer, and Split-Killing Leaf Subspaces

This module develops the group-theoretic and Lie-algebraic parabolic fiber-product infrastructure
underlying logarithmic doubles, boundary orbit stabilizers on wonderful compactifications,
conjugation-invariant universal torus maps, and vertical quasi-Poisson leaf tangent spaces:

1. **Group-theoretic parabolic fiber product (`parabolicFiberProduct`)**: for `P P_opp : Subgroup G`
   and Levi homomorphisms `π_P : P →* L`, `π_opp : P_opp →* L`, constructs `P ×_L P_opp ≤ G × G`
   with projections `fstHom`, `sndHom`, `leviHom`, kernel identification `ker_leviHom_eq_prod`, and
   conjugation action `conjAutOfBasepointStabilizer` of `basepointStabilizer`.
2. **Universal torus transfer (`conjAbelianize`)**: defines `conjSubgroup g P` and
   `conjAbelianize P g : conjSubgroup g P →* Abelianization P`, proving left-coset invariance
   `conjAbelianize_eq_of_leftCoset_eq`, equivariance `conjAbelianize_conj`, commutator kernel
   characterization `conjAbelianize_one_eq_iff`, and `abelianizationMulEquivOfLevi`.
3. **Lie parabolic fiber, split-Killing Lagrangianity, and vertical leaf subspaces**: defines
   `lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos ≤ 𝔤 × 𝔤`, proves `finrank_lieParabolicFiber` and Lagrangian
   self-orthogonality `killingSplitOrthogonal_lieParabolicFiber` under `killingSplitForm` (paired
   via `TauCeti.killingDuality`), unconditional vertical log-nondegeneracy surjectivity
   `range_rhoVert_sup_piVert_eq_top` for `rhoVert A = id - A` and `piVert A = id + A`, and the
   vertical leaf tangent space identity `verticalLeafSubspace_eq_derived` on `lieParabolicDerived`.
4. **Domain-authentic `[Nontrivial]` witnesses**: opposite Borel subgroups in
   `Matrix.GeneralLinearGroup (Fin 2) ℚ` and the root decomposition of
   `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ`.

## Main declarations

* `QuasiPoisson.ParabolicFiber.parabolicFiberProduct`, `QuasiPoisson.ParabolicFiber.fstHom`,
  `QuasiPoisson.ParabolicFiber.sndHom`, `QuasiPoisson.ParabolicFiber.leviHom`,
  `QuasiPoisson.ParabolicFiber.ker_leviHom_eq_prod`,
  `QuasiPoisson.ParabolicFiber.surjective_fstHom_of_surjective`,
  `QuasiPoisson.ParabolicFiber.mem_ker_fstHom_iff`,
  `QuasiPoisson.ParabolicFiber.fstHom_mem_commutator_iff`,
  `QuasiPoisson.ParabolicFiber.basepointStabilizer`,
  `QuasiPoisson.ParabolicFiber.conjAutOfBasepointStabilizer`.
* `QuasiPoisson.ParabolicFiber.conjSubgroup`, `QuasiPoisson.ParabolicFiber.conjHom`,
  `QuasiPoisson.ParabolicFiber.conjAbelianize`,
  `QuasiPoisson.ParabolicFiber.conjAbelianize_eq_of_leftCoset_eq`,
  `QuasiPoisson.ParabolicFiber.conjAbelianize_conj`,
  `QuasiPoisson.ParabolicFiber.conjAbelianize_one_eq_iff`,
  `QuasiPoisson.ParabolicFiber.abelianizationMulEquivOfLevi`,
  `QuasiPoisson.ParabolicFiber.conjAbelianize_one_eq_iff_levi_commutator`.
* `QuasiPoisson.ParabolicFiber.lieParabolicFiber`,
  `QuasiPoisson.ParabolicFiber.lieParabolicSubalgebra`,
  `QuasiPoisson.ParabolicFiber.finrank_lieParabolicFiber`,
  `QuasiPoisson.ParabolicFiber.killingSplitForm`, `QuasiPoisson.ParabolicFiber.killingSplitDuality`,
  `QuasiPoisson.ParabolicFiber.killingSplitOrthogonal_lieParabolicFiber`,
  `QuasiPoisson.ParabolicFiber.rhoVert`, `QuasiPoisson.ParabolicFiber.piVert`,
  `QuasiPoisson.ParabolicFiber.range_rhoVert_sup_piVert_eq_top`,
  `QuasiPoisson.ParabolicFiber.lieBasepointStabilizer`,
  `QuasiPoisson.ParabolicFiber.killingSplitOrthogonal_lieBasepointStabilizer`,
  `QuasiPoisson.ParabolicFiber.vertical_compensation_identity`,
  `QuasiPoisson.ParabolicFiber.vertical_compensation_pos`,
  `QuasiPoisson.ParabolicFiber.vertical_compensation_neg`,
  `QuasiPoisson.ParabolicFiber.lieParabolicDerived`,
  `QuasiPoisson.ParabolicFiber.verticalLeafSubspace_eq_derived`.
-/

public section

namespace QuasiPoisson.ParabolicFiber

open LieAlgebra Module

/-! ### Group-theoretic parabolic fiber product `P ×_L P⁻` -/

section ParabolicFiberProduct

variable {G L : Type*} [Group G] [Group L] {P P_opp : Subgroup G}

/-- The fiber product `P ×_L P_opp` of two subgroups `P, P_opp ≤ G` over a common Levi target `L`
along group homomorphisms `π_P : P →* L` and `π_opp : P_opp →* L`, realized as a subgroup of
`G × G`. -/
def parabolicFiberProduct (π_P : P →* L) (π_opp : P_opp →* L) : Subgroup (G × G) where
  carrier := {p : G × G | ∃ (hx : p.1 ∈ P) (hy : p.2 ∈ P_opp), π_P ⟨p.1, hx⟩ = π_opp ⟨p.2, hy⟩}
  one_mem' := ⟨P.one_mem, P_opp.one_mem, by change π_P 1 = π_opp 1; rw [map_one, map_one]⟩
  mul_mem' {a b} := fun ⟨ha₁, ha₂, ha⟩ ⟨hb₁, hb₂, hb⟩ ↦ ⟨P.mul_mem ha₁ hb₁, P_opp.mul_mem ha₂ hb₂,
    by change π_P (⟨a.1, ha₁⟩ * ⟨b.1, hb₁⟩) = π_opp (⟨a.2, ha₂⟩ * ⟨b.2, hb₂⟩)
       rw [map_mul, map_mul, ha, hb]⟩
  inv_mem' {a} := fun ⟨ha₁, ha₂, ha⟩ ↦ ⟨P.inv_mem ha₁, P_opp.inv_mem ha₂,
    by change π_P ⟨a.1, ha₁⟩⁻¹ = π_opp ⟨a.2, ha₂⟩⁻¹; rw [map_inv, map_inv, ha]⟩

theorem parabolicFiberProduct_def (π_P : P →* L) (π_opp : P_opp →* L) :
    (parabolicFiberProduct π_P π_opp : Set (G × G)) =
      {p : G × G | ∃ (hx : p.1 ∈ P) (hy : p.2 ∈ P_opp), π_P ⟨p.1, hx⟩ = π_opp ⟨p.2, hy⟩} := (rfl)

@[simp, grind =] theorem mem_parabolicFiberProduct_iff {π_P : P →* L} {π_opp : P_opp →* L}
    {p : G × G} : p ∈ parabolicFiberProduct π_P π_opp ↔
      ∃ (hx : p.1 ∈ P) (hy : p.2 ∈ P_opp), π_P ⟨p.1, hx⟩ = π_opp ⟨p.2, hy⟩ := Iff.rfl

/-- Every element of `parabolicFiberProduct π_P π_opp` lies in `P.prod P_opp`. -/
theorem parabolicFiberProduct_le_prod (π_P : P →* L) (π_opp : P_opp →* L) :
    parabolicFiberProduct π_P π_opp ≤ P.prod P_opp := fun _ ⟨hx, hy, _⟩ ↦ ⟨hx, hy⟩

/-- First projection homomorphism `P ×_L P_opp →* P`. -/
def fstHom (π_P : P →* L) (π_opp : P_opp →* L) : parabolicFiberProduct π_P π_opp →* P where
  toFun z := ⟨z.1.1, (mem_parabolicFiberProduct_iff.mp z.2).choose⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem fstHom_def (π_P : P →* L) (π_opp : P_opp →* L) (z : parabolicFiberProduct π_P π_opp) :
    fstHom π_P π_opp z = ⟨z.1.1, (mem_parabolicFiberProduct_iff.mp z.2).choose⟩ := (rfl)

@[simp, grind =] theorem coe_fstHom_apply (π_P : P →* L) (π_opp : P_opp →* L)
    (z : parabolicFiberProduct π_P π_opp) : ((fstHom π_P π_opp z : P) : G) = z.1.1 := (rfl)

/-- Second projection homomorphism `P ×_L P_opp →* P_opp`. -/
def sndHom (π_P : P →* L) (π_opp : P_opp →* L) : parabolicFiberProduct π_P π_opp →* P_opp where
  toFun z := ⟨z.1.2, (mem_parabolicFiberProduct_iff.mp z.2).choose_spec.choose⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem sndHom_def (π_P : P →* L) (π_opp : P_opp →* L) (z : parabolicFiberProduct π_P π_opp) :
    sndHom π_P π_opp z = ⟨z.1.2, (mem_parabolicFiberProduct_iff.mp z.2).choose_spec.choose⟩ := (rfl)

@[simp, grind =] theorem coe_sndHom_apply (π_P : P →* L) (π_opp : P_opp →* L)
    (z : parabolicFiberProduct π_P π_opp) : ((sndHom π_P π_opp z : P_opp) : G) = z.1.2 := (rfl)

/-- The two Levi projections agree on `parabolicFiberProduct π_P π_opp`. -/
theorem comp_fstHom_eq_comp_sndHom (π_P : P →* L) (π_opp : P_opp →* L) :
    π_P.comp (fstHom π_P π_opp) = π_opp.comp (sndHom π_P π_opp) :=
  MonoidHom.ext fun z ↦ (mem_parabolicFiberProduct_iff.mp z.2).choose_spec.choose_spec

/-- Common Levi projection homomorphism `P ×_L P_opp →* L`. -/
def leviHom (π_P : P →* L) (π_opp : P_opp →* L) : parabolicFiberProduct π_P π_opp →* L :=
  π_P.comp (fstHom π_P π_opp)

theorem leviHom_def (π_P : P →* L) (π_opp : P_opp →* L) :
    leviHom π_P π_opp = π_P.comp (fstHom π_P π_opp) := (rfl)

@[simp, grind =] theorem leviHom_apply (π_P : P →* L) (π_opp : P_opp →* L)
    (z : parabolicFiberProduct π_P π_opp) : leviHom π_P π_opp z = π_P (fstHom π_P π_opp z) := (rfl)

/-- `leviHom` agrees with `π_opp` composed with `sndHom`. -/
theorem leviHom_eq_comp_sndHom (π_P : P →* L) (π_opp : P_opp →* L) :
    leviHom π_P π_opp = π_opp.comp (sndHom π_P π_opp) := comp_fstHom_eq_comp_sndHom π_P π_opp

/-- Pointwise evaluation of `leviHom` via the opposite projection `sndHom`. -/
theorem leviHom_apply_eq_sndHom (π_P : P →* L) (π_opp : P_opp →* L)
    (z : parabolicFiberProduct π_P π_opp) : leviHom π_P π_opp z = π_opp (sndHom π_P π_opp z) :=
  DFunLike.congr_fun (leviHom_eq_comp_sndHom π_P π_opp) z

/-- The product of the kernels of `π_P` and `π_opp` lies inside
`parabolicFiberProduct π_P π_opp`. -/
theorem prod_ker_le_parabolicFiberProduct (π_P : P →* L) (π_opp : P_opp →* L) :
    (π_P.ker.map P.subtype).prod (π_opp.ker.map P_opp.subtype) ≤
      parabolicFiberProduct π_P π_opp := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rcases Subgroup.mem_map.mp hx with ⟨a, ha, rfl⟩
  rcases Subgroup.mem_map.mp hy with ⟨b, hb, rfl⟩
  exact ⟨a.2, b.2, by change π_P a = π_opp b; rw [MonoidHom.mem_ker.mp ha, MonoidHom.mem_ker.mp hb]⟩

/-- The kernel of `leviHom` embedded in `G × G` equals the product of the unipotent kernels
`(π_P.ker.map P.subtype).prod (π_opp.ker.map P_opp.subtype)`. -/
theorem ker_leviHom_eq_prod (π_P : P →* L) (π_opp : P_opp →* L) :
    (leviHom π_P π_opp).ker.map (parabolicFiberProduct π_P π_opp).subtype =
      (π_P.ker.map P.subtype).prod (π_opp.ker.map P_opp.subtype) := by
  ext ⟨x, y⟩
  simp only [Subgroup.mem_map, MonoidHom.mem_ker, Subgroup.coe_subtype, Subtype.exists,
    Subgroup.mem_prod]
  refine ⟨fun ⟨p, hp, hker, hp_eq⟩ ↦ ?_, fun ⟨⟨a, haP, ha, ha_eq⟩, ⟨b, hbP, hb, hb_eq⟩⟩ ↦ ?_⟩
  · have h₂ : π_opp (sndHom π_P π_opp ⟨p, hp⟩) = 1 := by rw [← leviHom_apply_eq_sndHom, hker]
    exact ⟨⟨p.1, hp.choose, hker, congrArg Prod.fst hp_eq⟩,
      ⟨p.2, hp.choose_spec.choose, h₂, congrArg Prod.snd hp_eq⟩⟩
  · subst ha_eq; subst hb_eq; exact ⟨(a, b), ⟨haP, hbP, by rw [ha, hb]⟩, ha, rfl⟩

/-- The central-quotient parabolic stabilizer subgroup
`{(x, y) ∈ P × P_opp | π_P x * (π_opp y)⁻¹ ∈ Subgroup.center L}`, modeling the `G × G`-stabilizer
of a boundary orbit basepoint in the wonderful compactification. -/
def basepointStabilizer (π_P : P →* L) (π_opp : P_opp →* L) : Subgroup (G × G) where
  carrier := {p : G × G | ∃ (hx : p.1 ∈ P) (hy : p.2 ∈ P_opp),
    π_P ⟨p.1, hx⟩ * (π_opp ⟨p.2, hy⟩)⁻¹ ∈ Subgroup.center L}
  one_mem' := ⟨P.one_mem, P_opp.one_mem, by change π_P 1 * (π_opp 1)⁻¹ ∈ Subgroup.center L; simp⟩
  mul_mem' {a b} := fun ⟨ha₁, ha₂, ha⟩ ⟨hb₁, hb₂, hb⟩ ↦
    ⟨P.mul_mem ha₁ hb₁, P_opp.mul_mem ha₂ hb₂, by
      change π_P (⟨a.1, ha₁⟩ * ⟨b.1, hb₁⟩) * (π_opp (⟨a.2, ha₂⟩ * ⟨b.2, hb₂⟩))⁻¹ ∈ Subgroup.center L
      rw [map_mul, map_mul, mul_inv_rev]
      set s₁ := π_P ⟨a.1, ha₁⟩; set s₂ := π_P ⟨b.1, hb₁⟩
      set t₁ := π_opp ⟨a.2, ha₂⟩; set t₂ := π_opp ⟨b.2, hb₂⟩
      have hrew : s₁ * s₂ * (t₂⁻¹ * t₁⁻¹) = (s₁ * t₁⁻¹) * (s₂ * t₂⁻¹) := by
        calc s₁ * s₂ * (t₂⁻¹ * t₁⁻¹) = s₁ * ((s₂ * t₂⁻¹) * t₁⁻¹) := by group
          _ = s₁ * (t₁⁻¹ * (s₂ * t₂⁻¹)) := by rw [(Subgroup.mem_center_iff.mp hb t₁⁻¹).symm]
          _ = (s₁ * t₁⁻¹) * (s₂ * t₂⁻¹) := by group
      exact hrew ▸ (Subgroup.center L).mul_mem ha hb⟩
  inv_mem' {a} := fun ⟨ha₁, ha₂, ha⟩ ↦
    ⟨P.inv_mem ha₁, P_opp.inv_mem ha₂, by
      change π_P ⟨a.1, ha₁⟩⁻¹ * (π_opp ⟨a.2, ha₂⟩⁻¹)⁻¹ ∈ Subgroup.center L
      rw [map_inv, map_inv, inv_inv]
      set s := π_P ⟨a.1, ha₁⟩; set t := π_opp ⟨a.2, ha₂⟩
      have hc := (Subgroup.center L).inv_mem ha
      have heq : s⁻¹ * t = (s * t⁻¹)⁻¹ := by
        calc s⁻¹ * t = t⁻¹ * ((s * t⁻¹)⁻¹ * t) := by group
          _ = t⁻¹ * (t * (s * t⁻¹)⁻¹) := by rw [(Subgroup.mem_center_iff.mp hc t).symm]
          _ = (s * t⁻¹)⁻¹ := by group
      rwa [heq]⟩

theorem basepointStabilizer_def (π_P : P →* L) (π_opp : P_opp →* L) :
    (basepointStabilizer π_P π_opp : Set (G × G)) =
      {p : G × G | ∃ (hx : p.1 ∈ P) (hy : p.2 ∈ P_opp),
        π_P ⟨p.1, hx⟩ * (π_opp ⟨p.2, hy⟩)⁻¹ ∈ Subgroup.center L} := (rfl)

@[simp, grind =] theorem mem_basepointStabilizer_iff {π_P : P →* L} {π_opp : P_opp →* L}
    {p : G × G} : p ∈ basepointStabilizer π_P π_opp ↔
      ∃ (hx : p.1 ∈ P) (hy : p.2 ∈ P_opp),
        π_P ⟨p.1, hx⟩ * (π_opp ⟨p.2, hy⟩)⁻¹ ∈ Subgroup.center L := Iff.rfl

/-- `parabolicFiberProduct` is contained in `basepointStabilizer`. -/
theorem parabolicFiberProduct_le_basepointStabilizer (π_P : P →* L) (π_opp : P_opp →* L) :
    parabolicFiberProduct π_P π_opp ≤ basepointStabilizer π_P π_opp := fun _ ⟨hx, hy, h⟩ ↦
  ⟨hx, hy, by rw [h, mul_inv_cancel]; exact (Subgroup.center L).one_mem⟩

/-- Conjugating `parabolicFiberProduct π_P π_opp` in `G × G` by any element of
`basepointStabilizer π_P π_opp` preserves `parabolicFiberProduct π_P π_opp`. -/
theorem conj_mem_parabolicFiberProduct_of_mem_basepointStabilizer
    {π_P : P →* L} {π_opp : P_opp →* L} {gh xy : G × G}
    (hgh : gh ∈ basepointStabilizer π_P π_opp) (hxy : xy ∈ parabolicFiberProduct π_P π_opp) :
    MulAut.conj gh xy ∈ parabolicFiberProduct π_P π_opp := by
  rcases hgh with ⟨hg, hh, hcent⟩; rcases hxy with ⟨hx, hy, hlevi⟩
  refine ⟨P.mul_mem (P.mul_mem hg hx) (P.inv_mem hg),
    P_opp.mul_mem (P_opp.mul_mem hh hy) (P_opp.inv_mem hh), ?_⟩
  change π_P (⟨gh.1, hg⟩ * ⟨xy.1, hx⟩ * ⟨gh.1, hg⟩⁻¹) =
    π_opp (⟨gh.2, hh⟩ * ⟨xy.2, hy⟩ * ⟨gh.2, hh⟩⁻¹)
  rw [map_mul, map_mul, map_inv, map_mul, map_mul, map_inv, hlevi]
  set s := π_P ⟨gh.1, hg⟩; set t := π_opp ⟨gh.2, hh⟩; set u := π_opp ⟨xy.2, hy⟩
  calc s * u * s⁻¹ = (s * t⁻¹) * (t * u * t⁻¹) * (s * t⁻¹)⁻¹ := by group
    _ = (t * u * t⁻¹) * (s * t⁻¹) * (s * t⁻¹)⁻¹ := by
        rw [(Subgroup.mem_center_iff.mp hcent (t * u * t⁻¹)).symm]
    _ = t * u * t⁻¹ := by group

/-- Conjugation action of `basepointStabilizer π_P π_opp` by group automorphisms on
`parabolicFiberProduct π_P π_opp`. -/
def conjAutOfBasepointStabilizer (π_P : P →* L) (π_opp : P_opp →* L) :
    basepointStabilizer π_P π_opp →* MulAut (parabolicFiberProduct π_P π_opp) where
  toFun gh :=
    { toFun := fun xy ↦ ⟨MulAut.conj gh.1 xy.1,
        conj_mem_parabolicFiberProduct_of_mem_basepointStabilizer gh.2 xy.2⟩
      invFun := fun xy ↦ ⟨MulAut.conj gh.1⁻¹ xy.1,
        conj_mem_parabolicFiberProduct_of_mem_basepointStabilizer
          ((basepointStabilizer π_P π_opp).inv_mem gh.2) xy.2⟩
      left_inv := fun _ ↦ Subtype.ext (by simp [MulAut.conj_apply, mul_assoc])
      right_inv := fun _ ↦ Subtype.ext (by simp [MulAut.conj_apply, mul_assoc])
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul (MulAut.conj gh.1) _ _) }
  map_one' := MulEquiv.ext fun _ ↦ Subtype.ext (by simp)
  map_mul' _ _ := MulEquiv.ext fun _ ↦ Subtype.ext (by simp [MulAut.conj_apply, mul_assoc])

theorem conjAutOfBasepointStabilizer_def (π_P : P →* L) (π_opp : P_opp →* L)
    (gh : basepointStabilizer π_P π_opp) (xy : parabolicFiberProduct π_P π_opp) :
    (conjAutOfBasepointStabilizer π_P π_opp gh xy : G × G) = MulAut.conj gh.1 xy.1 := (rfl)

@[simp, grind =] theorem coe_conjAutOfBasepointStabilizer_apply (π_P : P →* L) (π_opp : P_opp →* L)
    (gh : basepointStabilizer π_P π_opp) (xy : parabolicFiberProduct π_P π_opp) :
    (conjAutOfBasepointStabilizer π_P π_opp gh xy : G × G) = MulAut.conj gh.1 xy.1 := (rfl)

@[simp, grind =] theorem coe_conjAutOfBasepointStabilizer_symm_apply (π_P : P →* L)
    (π_opp : P_opp →* L) (gh : basepointStabilizer π_P π_opp)
    (xy : parabolicFiberProduct π_P π_opp) :
    ((conjAutOfBasepointStabilizer π_P π_opp gh).symm xy : G × G) = MulAut.conj gh.1⁻¹ xy.1 := (rfl)

/-- If `π_opp : P_opp →* L` is surjective, then `fstHom π_P π_opp : P ×_L P_opp →* P` is
surjective. -/
theorem surjective_fstHom_of_surjective {π_P : P →* L} {π_opp : P_opp →* L}
    (hsurj : Function.Surjective π_opp) : Function.Surjective (fstHom π_P π_opp) := by
  intro x
  obtain ⟨y, hy⟩ := hsurj (π_P x)
  exact ⟨⟨(x.1, y.1), ⟨x.2, y.2, hy.symm⟩⟩, Subtype.ext rfl⟩

/-- Characterization of the kernel of `fstHom π_P π_opp`. -/
theorem mem_ker_fstHom_iff {π_P : P →* L} {π_opp : P_opp →* L}
    {u : parabolicFiberProduct π_P π_opp} :
    u ∈ (fstHom π_P π_opp).ker ↔
      u.1.1 = 1 ∧ ∃ hy : u.1.2 ∈ P_opp, π_opp ⟨u.1.2, hy⟩ = 1 := by
  rw [MonoidHom.mem_ker, Subtype.ext_iff, coe_fstHom_apply, OneMemClass.coe_one]
  refine ⟨fun h1 ↦ ⟨h1, u.2.choose_spec.choose, ?_⟩, fun ⟨h1, _⟩ ↦ h1⟩
  have hlevi := u.2.choose_spec.choose_spec
  have hp1 : (⟨u.1.1, u.2.choose⟩ : P) = 1 := Subtype.ext h1
  rw [← hlevi, hp1, map_one]

/-- When `fstHom π_P π_opp` is surjective and its kernel lies inside `commutator (P ×_L P_opp)`,
membership in `commutator (P ×_L P_opp)` is characterized by `fstHom π_P π_opp u ∈ commutator P`. -/
theorem fstHom_mem_commutator_iff {π_P : P →* L} {π_opp : P_opp →* L}
    (hsurj : Function.Surjective (fstHom π_P π_opp))
    (hker : (fstHom π_P π_opp).ker ≤ commutator (parabolicFiberProduct π_P π_opp))
    (u : parabolicFiberProduct π_P π_opp) :
    u ∈ commutator (parabolicFiberProduct π_P π_opp) ↔ fstHom π_P π_opp u ∈ commutator P := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · rw [← _root_.map_commutator_of_surjective hsurj]
    exact Subgroup.mem_map_of_mem _ hu
  · rw [← _root_.map_commutator_of_surjective hsurj, Subgroup.mem_map] at hu
    obtain ⟨c, hc, hcu⟩ := hu
    have huc : u * c⁻¹ ∈ (fstHom π_P π_opp).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hcu, mul_inv_cancel]
    simpa using (commutator (parabolicFiberProduct π_P π_opp)).mul_mem (hker huc) hc

end ParabolicFiberProduct

/-! ### Universal torus `Abelianization P` and conjugation-invariant transfer `conjAbelianize` -/

section UniversalTorus

variable {G L : Type*} [Group G] [Group L]

/-- Conjugated subgroup `g P g⁻¹` of `P : Subgroup G` by `g : G`. -/
def conjSubgroup (g : G) (P : Subgroup G) : Subgroup G := P.map (MulAut.conj g).toMonoidHom

theorem conjSubgroup_def (g : G) (P : Subgroup G) :
    conjSubgroup g P = P.map (MulAut.conj g).toMonoidHom := (rfl)

@[simp, grind =] theorem mem_conjSubgroup_iff {g : G} {P : Subgroup G} {x : G} :
    x ∈ conjSubgroup g P ↔ g⁻¹ * x * g ∈ P := by
  rw [conjSubgroup_def, Subgroup.mem_map]
  refine ⟨?_, fun hx ↦ ⟨g⁻¹ * x * g, hx, by change g * (g⁻¹ * x * g) * g⁻¹ = x; group⟩⟩
  rintro ⟨y, hy, rfl⟩; change g⁻¹ * (g * y * g⁻¹) * g ∈ P; simpa [mul_assoc] using hy

@[simp] theorem conjSubgroup_one (P : Subgroup G) : conjSubgroup 1 P = P := by ext x; simp

/-- Every `x : P` belongs to `conjSubgroup 1 P`. -/
theorem mem_conjSubgroup_one {P : Subgroup G} (x : P) : (x : G) ∈ conjSubgroup 1 P := by simp

/-- Multiplicativity of subgroup conjugation:
`conjSubgroup (h * g) P = conjSubgroup h (conjSubgroup g P)`. -/
theorem conjSubgroup_mul (h g : G) (P : Subgroup G) :
    conjSubgroup (h * g) P = conjSubgroup h (conjSubgroup g P) := by ext x; simp [mul_assoc]

/-- Left-coset invariance of `conjSubgroup`: if `g₁⁻¹ * g₂ ∈ P`, then
`conjSubgroup g₁ P = conjSubgroup g₂ P`. -/
theorem conjSubgroup_eq_of_leftCoset_eq {g₁ g₂ : G} {P : Subgroup G} (h : g₁⁻¹ * g₂ ∈ P) :
    conjSubgroup g₁ P = conjSubgroup g₂ P := by
  ext x; simp only [mem_conjSubgroup_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hmem := P.mul_mem (P.mul_mem (P.inv_mem h) hx) h
    rwa [show (g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * x * g₁) * (g₁⁻¹ * g₂) = g₂⁻¹ * x * g₂ by group] at hmem
  · have hmem := P.mul_mem (P.mul_mem h hx) (P.inv_mem h)
    rwa [show (g₁⁻¹ * g₂) * (g₂⁻¹ * x * g₂) * (g₁⁻¹ * g₂)⁻¹ = g₁⁻¹ * x * g₁ by group] at hmem

/-- Transport of a homomorphism `π_P : P →* L` to `conjSubgroup g P` via `x ↦ π_P (g⁻¹ x g)`. -/
def conjHom {P : Subgroup G} (g : G) (π_P : P →* L) : conjSubgroup g P →* L where
  toFun z := π_P ⟨g⁻¹ * (z : G) * g, mem_conjSubgroup_iff.mp z.2⟩
  map_one' := by rw [← map_one π_P]; congr 1; ext; simp
  map_mul' _ _ := by rw [← map_mul π_P]; congr 1; ext; simp [mul_assoc]

theorem conjHom_def {P : Subgroup G} (g : G) (π_P : P →* L) (z : conjSubgroup g P) :
    conjHom g π_P z = π_P ⟨g⁻¹ * (z : G) * g, mem_conjSubgroup_iff.mp z.2⟩ := (rfl)

@[simp, grind =] theorem conjHom_apply {P : Subgroup G} (g : G) (π_P : P →* L)
    (z : conjSubgroup g P) :
    conjHom g π_P z = π_P ⟨g⁻¹ * (z : G) * g, mem_conjSubgroup_iff.mp z.2⟩ := (rfl)

/-- Ambient `(G × G)`-conjugation transports `parabolicFiberProduct π_P π_opp` to the parabolic
fiber product of the conjugated subgroups `conjSubgroup gh.1 P` and `conjSubgroup gh.2 P_opp`. -/
theorem map_conj_parabolicFiberProduct {P P_opp : Subgroup G} (gh : G × G)
    (π_P : P →* L) (π_opp : P_opp →* L) :
    (parabolicFiberProduct π_P π_opp).map (MulAut.conj gh).toMonoidHom =
      parabolicFiberProduct (conjHom gh.1 π_P) (conjHom gh.2 π_opp) := by
  ext ⟨x, y⟩
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, mem_parabolicFiberProduct_iff,
    mem_conjSubgroup_iff, conjHom_apply]
  refine ⟨?_, fun ⟨hx, hy, hxy⟩ ↦ ⟨(gh.1⁻¹ * x * gh.1, gh.2⁻¹ * y * gh.2), ⟨hx, hy, hxy⟩,
    by ext <;> dsimp [MulAut.conj_apply] <;> group⟩⟩
  rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, hconj⟩
  have h1 : gh.1 * a * gh.1⁻¹ = x := congrArg Prod.fst hconj
  have h2 : gh.2 * b * gh.2⁻¹ = y := congrArg Prod.snd hconj
  have hx : a = gh.1⁻¹ * x * gh.1 := by rw [← h1]; group
  have hy : b = gh.2⁻¹ * y * gh.2 := by rw [← h2]; group
  subst hx; subst hy; exact ⟨ha, hb, hab⟩

/-- Conjugation-transferred abelianization map `conjSubgroup g P →* Abelianization P` into the
universal torus `Abelianization P`, sending `x ∈ g P g⁻¹` to `Abelianization.of (g⁻¹ x g)`. -/
def conjAbelianize (P : Subgroup G) (g : G) : conjSubgroup g P →* Group.Abelianization P :=
  Group.Abelianization.of.comp (conjHom g (MonoidHom.id P))

theorem conjAbelianize_def (P : Subgroup G) (g : G) :
    conjAbelianize P g = Group.Abelianization.of.comp (conjHom g (MonoidHom.id P)) := (rfl)

@[simp, grind =] theorem conjAbelianize_apply (P : Subgroup G) (g : G) (z : conjSubgroup g P) :
    conjAbelianize P g z =
      Group.Abelianization.of ⟨g⁻¹ * (z : G) * g, mem_conjSubgroup_iff.mp z.2⟩ := (rfl)

/-- `conjAbelianize P g` is surjective onto the universal torus `Abelianization P`. -/
theorem conjAbelianize_surjective (P : Subgroup G) (g : G) :
    Function.Surjective (conjAbelianize P g) := fun w ↦
  QuotientGroup.induction_on w fun p ↦ by
    have hp : g * (p : G) * g⁻¹ ∈ conjSubgroup g P := by
      rw [mem_conjSubgroup_iff, show g⁻¹ * (g * (p : G) * g⁻¹) * g = p by group]; exact p.2
    refine ⟨⟨g * (p : G) * g⁻¹, hp⟩, ?_⟩
    change conjAbelianize P g ⟨g * (p : G) * g⁻¹, hp⟩ = Group.Abelianization.of p
    rw [conjAbelianize_apply]; apply congrArg Group.Abelianization.of; ext; dsimp; group

/-- Canonical left-coset invariance of `conjAbelianize`: if `g₁⁻¹ * g₂ ∈ P`, then
`conjAbelianize P g₁` and `conjAbelianize P g₂` agree at every common element `x`. -/
theorem conjAbelianize_eq_of_leftCoset_eq {P : Subgroup G} {g₁ g₂ x : G} (h : g₁⁻¹ * g₂ ∈ P)
    (hx₁ : x ∈ conjSubgroup g₁ P) (hx₂ : x ∈ conjSubgroup g₂ P) :
    conjAbelianize P g₁ ⟨x, hx₁⟩ = conjAbelianize P g₂ ⟨x, hx₂⟩ := by
  rw [conjAbelianize_apply, conjAbelianize_apply]
  let p : P := ⟨g₁⁻¹ * g₂, h⟩; let q₂ : P := ⟨g₂⁻¹ * x * g₂, mem_conjSubgroup_iff.mp hx₂⟩
  have hconj : (⟨g₁⁻¹ * x * g₁, mem_conjSubgroup_iff.mp hx₁⟩ : P) = p * q₂ * p⁻¹ :=
    Subtype.ext (by dsimp [p, q₂]; group)
  rw [hconj, map_mul, map_mul, map_inv, mul_comm (Group.Abelianization.of p), mul_assoc,
    mul_inv_cancel, mul_one]

/-- Conjugating `x ∈ conjSubgroup g P` by `h` lands in `conjSubgroup (h * g) P`. -/
theorem conj_mem_conjSubgroup_mul {P : Subgroup G} (h g : G) {x : G}
    (hx : x ∈ conjSubgroup g P) : h * x * h⁻¹ ∈ conjSubgroup (h * g) P := by
  rw [mem_conjSubgroup_iff] at hx ⊢
  rwa [show (h * g)⁻¹ * (h * x * h⁻¹) * (h * g) = g⁻¹ * x * g by group]

/-- Equivariance of `conjAbelianize` under left multiplication of the conjugating representative
coupled with group conjugation of the argument. -/
theorem conjAbelianize_conj (P : Subgroup G) (h g : G) {x : G}
    (hx : x ∈ conjSubgroup g P) (hx' : h * x * h⁻¹ ∈ conjSubgroup (h * g) P) :
    conjAbelianize P (h * g) ⟨h * x * h⁻¹, hx'⟩ = conjAbelianize P g ⟨x, hx⟩ := by
  rw [conjAbelianize_apply, conjAbelianize_apply]
  apply congrArg Group.Abelianization.of; ext; dsimp; group

/-- At `g = 1`, `conjAbelianize P 1` agrees with `Abelianization.of` on `P`. -/
theorem conjAbelianize_one_of_mem (P : Subgroup G) (x : P) (hx : (x : G) ∈ conjSubgroup 1 P) :
    conjAbelianize P 1 ⟨(x : G), hx⟩ = Group.Abelianization.of x := by
  rw [conjAbelianize_apply]; apply congrArg Group.Abelianization.of; ext; simp

/-- Kernel and commutator characterization at `g = 1`: two elements `x, y : P` have the same image
under `conjAbelianize P 1` if and only if `x * y⁻¹ ∈ commutator P`. -/
theorem conjAbelianize_one_eq_iff {P : Subgroup G} {x y : P}
    (hx : (x : G) ∈ conjSubgroup 1 P) (hy : (y : G) ∈ conjSubgroup 1 P) :
    conjAbelianize P 1 ⟨(x : G), hx⟩ = conjAbelianize P 1 ⟨(y : G), hy⟩ ↔
      x * y⁻¹ ∈ commutator P := by
  rw [conjAbelianize_one_of_mem P x hx, conjAbelianize_one_of_mem P y hy,
    ← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, Group.Abelianization.ker_of]

private lemma comap_commutator_eq_of_surjective {P : Subgroup G} {π_P : P →* L}
    (hsurj : Function.Surjective π_P) (hker : π_P.ker ≤ commutator P) :
    (commutator L).comap π_P = commutator P := by
  ext x; rw [Subgroup.mem_comap, ← map_commutator_of_surjective hsurj, Subgroup.mem_map]
  refine ⟨fun ⟨c, hc, hcx⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hxc : x * c⁻¹ ∈ π_P.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, hcx, mul_inv_cancel]
  simpa using (commutator P).mul_mem (hker hxc) hc

/-- When `π_P : P →* L` is surjective with `π_P.ker ≤ commutator P` (modeling `U_P ≤ [P, P]` for a
parabolic `P = L ⋉ U_P`), `Abelianization.map π_P` is a multiplicative isomorphism
`Abelianization P ≃* Abelianization L`. -/
noncomputable def abelianizationMulEquivOfLevi {P : Subgroup G} (π_P : P →* L)
    (hsurj : Function.Surjective π_P) (hker : π_P.ker ≤ commutator P) :
    Group.Abelianization P ≃* Group.Abelianization L :=
  MulEquiv.ofBijective (Group.Abelianization.map π_P) ⟨by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro z hz
    refine QuotientGroup.induction_on z (fun x hx ↦ ?_) hz
    change Group.Abelianization.of x ∈ (Group.Abelianization.map π_P).ker at hx
    change Group.Abelianization.of x ∈ (⊥ : Subgroup (Group.Abelianization P))
    rw [MonoidHom.mem_ker, Group.Abelianization.map_of, ← MonoidHom.mem_ker,
      Group.Abelianization.ker_of] at hx
    have hx' : x ∈ commutator P := (comap_commutator_eq_of_surjective hsurj hker) ▸ hx
    rwa [Subgroup.mem_bot, ← MonoidHom.mem_ker, Group.Abelianization.ker_of],
  fun w ↦ QuotientGroup.induction_on w fun l ↦ by
    obtain ⟨x, rfl⟩ :=
      hsurj l; exact ⟨Group.Abelianization.of x, Group.Abelianization.map_of π_P x⟩⟩

theorem abelianizationMulEquivOfLevi_def {P : Subgroup G} (π_P : P →* L)
    (hsurj : Function.Surjective π_P) (hker : π_P.ker ≤ commutator P) (z : Group.Abelianization P) :
    abelianizationMulEquivOfLevi π_P hsurj hker z = Group.Abelianization.map π_P z := (rfl)

@[simp, grind =] theorem abelianizationMulEquivOfLevi_of {P : Subgroup G} (π_P : P →* L)
    (hsurj : Function.Surjective π_P) (hker : π_P.ker ≤ commutator P) (x : P) :
    abelianizationMulEquivOfLevi π_P hsurj hker (Group.Abelianization.of x) =
      Group.Abelianization.of (π_P x) := (rfl)

@[simp, grind =] theorem abelianizationMulEquivOfLevi_symm_of {P : Subgroup G} (π_P : P →* L)
    (hsurj : Function.Surjective π_P) (hker : π_P.ker ≤ commutator P) (x : P) :
    (abelianizationMulEquivOfLevi π_P hsurj hker).symm (Group.Abelianization.of (π_P x)) =
      Group.Abelianization.of x :=
  (abelianizationMulEquivOfLevi π_P hsurj hker).injective (by simp)

/-- When `π_P : P →* L` is surjective with `π_P.ker ≤ commutator P`, equality under
`conjAbelianize P 1` is detected purely on the Levi quotient modulo `commutator L`. -/
theorem conjAbelianize_one_eq_iff_levi_commutator {P : Subgroup G} {π_P : P →* L}
    (hsurj : Function.Surjective π_P) (hker : π_P.ker ≤ commutator P) {x y : P}
    (hx : (x : G) ∈ conjSubgroup 1 P) (hy : (y : G) ∈ conjSubgroup 1 P) :
    conjAbelianize P 1 ⟨(x : G), hx⟩ = conjAbelianize P 1 ⟨(y : G), hy⟩ ↔
      π_P x * (π_P y)⁻¹ ∈ commutator L := by
  rw [conjAbelianize_one_eq_iff hx hy, ← comap_commutator_eq_of_surjective hsurj hker,
    Subgroup.mem_comap, map_mul, map_inv]

/-- On `parabolicFiberProduct π_P π_opp`, when both Levi projections are surjective with kernels in
the respective commutator subgroups, positive and negative parabolic abelianizations induce the
exact same leaf equivalence relation. -/
theorem fstHom_abelianization_eq_iff_sndHom {P P_opp : Subgroup G}
    {π_P : P →* L} {π_opp : P_opp →* L}
    (hsurj_P : Function.Surjective π_P) (hker_P : π_P.ker ≤ commutator P)
    (hsurj_opp : Function.Surjective π_opp) (hker_opp : π_opp.ker ≤ commutator P_opp)
    (z₁ z₂ : parabolicFiberProduct π_P π_opp) :
    Group.Abelianization.of (fstHom π_P π_opp z₁) = Group.Abelianization.of (fstHom π_P π_opp z₂) ↔
      Group.Abelianization.of (sndHom π_P π_opp z₁) =
        Group.Abelianization.of (sndHom π_P π_opp z₂) := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, Group.Abelianization.ker_of,
    ← comap_commutator_eq_of_surjective hsurj_P hker_P, Subgroup.mem_comap, map_mul, map_inv,
    ← leviHom_apply, ← leviHom_apply, leviHom_apply_eq_sndHom, leviHom_apply_eq_sndHom,
    ← map_inv, ← map_mul, ← Subgroup.mem_comap,
    comap_commutator_eq_of_surjective hsurj_opp hker_opp,
    ← Group.Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]

end UniversalTorus

/-! ### Lie-algebraic parabolic fiber, split-Killing Lagrangianity, and leaf tangent spaces -/

section LieParabolicLinear

variable {K 𝔤 : Type*} [CommRing K] [AddCommGroup 𝔤] [Module K 𝔤]

/-- The Lie-algebraic parabolic fiber product `𝔭 ×_𝔩 𝔭⁻` inside `𝔤 × 𝔤` associated to submodules
`𝔲_neg 𝔩 𝔲_pos : Submodule K 𝔤`, consisting of pairs `(l + u, l + v)` with `l ∈ 𝔩`, `u ∈ 𝔲_pos`,
and `v ∈ 𝔲_neg`. -/
def lieParabolicFiber (𝔲_neg 𝔩 𝔲_pos : Submodule K 𝔤) : Submodule K (𝔤 × 𝔤) where
  carrier := {p : 𝔤 × 𝔤 | ∃ l ∈ 𝔩, ∃ u ∈ 𝔲_pos, ∃ v ∈ 𝔲_neg, p.1 = l + u ∧ p.2 = l + v}
  zero_mem' := ⟨0, 𝔩.zero_mem, 0, 𝔲_pos.zero_mem, 0, 𝔲_neg.zero_mem, by simp, by simp⟩
  add_mem' {a b} := fun ⟨l₁, hl₁, u₁, hu₁, v₁, hv₁, ha₁, ha₂⟩
      ⟨l₂, hl₂, u₂, hu₂, v₂, hv₂, hb₁, hb₂⟩ ↦
    ⟨l₁ + l₂, 𝔩.add_mem hl₁ hl₂, u₁ + u₂, 𝔲_pos.add_mem hu₁ hu₂, v₁ + v₂, 𝔲_neg.add_mem hv₁ hv₂,
      by rw [Prod.fst_add, ha₁, hb₁, add_add_add_comm],
      by rw [Prod.snd_add, ha₂, hb₂, add_add_add_comm]⟩
  smul_mem' c {a} := fun ⟨l, hl, u, hu, v, hv, ha₁, ha₂⟩ ↦
    ⟨c • l, 𝔩.smul_mem c hl, c • u, 𝔲_pos.smul_mem c hu, c • v, 𝔲_neg.smul_mem c hv,
      by rw [Prod.smul_fst, ha₁, smul_add], by rw [Prod.smul_snd, ha₂, smul_add]⟩

theorem lieParabolicFiber_def (𝔲_neg 𝔩 𝔲_pos : Submodule K 𝔤) :
    (lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos : Set (𝔤 × 𝔤)) =
      {p : 𝔤 × 𝔤 | ∃ l ∈ 𝔩, ∃ u ∈ 𝔲_pos, ∃ v ∈ 𝔲_neg, p.1 = l + u ∧ p.2 = l + v} := (rfl)

@[simp, grind =] theorem mem_lieParabolicFiber_iff {𝔲_neg 𝔩 𝔲_pos : Submodule K 𝔤} {p : 𝔤 × 𝔤} :
    p ∈ lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos ↔
      ∃ l ∈ 𝔩, ∃ u ∈ 𝔲_pos, ∃ v ∈ 𝔲_neg, p.1 = l + u ∧ p.2 = l + v := Iff.rfl

/-- Monotonicity of `lieParabolicFiber` in the Levi factor `𝔩`. -/
theorem lieParabolicFiber_mono_mid {𝔲_neg 𝔩₁ 𝔩₂ 𝔲_pos : Submodule K 𝔤} (h : 𝔩₁ ≤ 𝔩₂) :
    lieParabolicFiber 𝔲_neg 𝔩₁ 𝔲_pos ≤ lieParabolicFiber 𝔲_neg 𝔩₂ 𝔲_pos :=
  fun _ ⟨l, hl, u, hu, v, hv, h₁, h₂⟩ ↦ ⟨l, h hl, u, hu, v, hv, h₁, h₂⟩

/-- Basepoint stabilizer subspace `𝔰` inside `𝔤 × 𝔤` associated to submodules
`𝔲_neg 𝔩 𝔲_pos 𝔷_𝔩 : Submodule K 𝔤`, consisting of pairs `(l₁ + u, l₂ + v)` with `l₁, l₂ ∈ 𝔩`,
`u ∈ 𝔲_pos`, `v ∈ 𝔲_neg`, and `l₁ - l₂ ∈ 𝔷_𝔩`. -/
def lieBasepointStabilizer (𝔲_neg 𝔩 𝔲_pos 𝔷_𝔩 : Submodule K 𝔤) : Submodule K (𝔤 × 𝔤) where
  carrier := {p : 𝔤 × 𝔤 | ∃ l₁ ∈ 𝔩, ∃ l₂ ∈ 𝔩, ∃ u ∈ 𝔲_pos, ∃ v ∈ 𝔲_neg,
    l₁ - l₂ ∈ 𝔷_𝔩 ∧ p.1 = l₁ + u ∧ p.2 = l₂ + v}
  zero_mem' := ⟨0, 𝔩.zero_mem, 0, 𝔩.zero_mem, 0, 𝔲_pos.zero_mem, 0, 𝔲_neg.zero_mem,
    by rw [sub_zero]; exact 𝔷_𝔩.zero_mem, by simp, by simp⟩
  add_mem' {a b} := fun ⟨l₁, hl₁, l₂, hl₂, u₁, hu₁, v₁, hv₁, hz₁, ha₁, ha₂⟩
      ⟨l₁', hl₁', l₂', hl₂', u₂, hu₂, v₂, hv₂, hz₂, hb₁, hb₂⟩ ↦
    ⟨l₁ + l₁', 𝔩.add_mem hl₁ hl₁', l₂ + l₂', 𝔩.add_mem hl₂ hl₂',
      u₁ + u₂, 𝔲_pos.add_mem hu₁ hu₂, v₁ + v₂, 𝔲_neg.add_mem hv₁ hv₂,
      by rw [show l₁ + l₁' - (l₂ + l₂') = (l₁ - l₂) + (l₁' - l₂') by abel]
         exact 𝔷_𝔩.add_mem hz₁ hz₂,
      by rw [Prod.fst_add, ha₁, hb₁, add_add_add_comm],
      by rw [Prod.snd_add, ha₂, hb₂, add_add_add_comm]⟩
  smul_mem' c {a} := fun ⟨l₁, hl₁, l₂, hl₂, u, hu, v, hv, hz, ha₁, ha₂⟩ ↦
    ⟨c • l₁, 𝔩.smul_mem c hl₁, c • l₂, 𝔩.smul_mem c hl₂,
      c • u, 𝔲_pos.smul_mem c hu, c • v, 𝔲_neg.smul_mem c hv,
      by rw [← smul_sub]; exact 𝔷_𝔩.smul_mem c hz,
      by rw [Prod.smul_fst, ha₁, smul_add],
      by rw [Prod.smul_snd, ha₂, smul_add]⟩

theorem lieBasepointStabilizer_def (𝔲_neg 𝔩 𝔲_pos 𝔷_𝔩 : Submodule K 𝔤) :
    (lieBasepointStabilizer 𝔲_neg 𝔩 𝔲_pos 𝔷_𝔩 : Set (𝔤 × 𝔤)) =
      {p : 𝔤 × 𝔤 | ∃ l₁ ∈ 𝔩, ∃ l₂ ∈ 𝔩, ∃ u ∈ 𝔲_pos, ∃ v ∈ 𝔲_neg,
        l₁ - l₂ ∈ 𝔷_𝔩 ∧ p.1 = l₁ + u ∧ p.2 = l₂ + v} := (rfl)

@[simp, grind =] theorem mem_lieBasepointStabilizer_iff
    {𝔲_neg 𝔩 𝔲_pos 𝔷_𝔩 : Submodule K 𝔤} {p : 𝔤 × 𝔤} :
    p ∈ lieBasepointStabilizer 𝔲_neg 𝔩 𝔲_pos 𝔷_𝔩 ↔
      ∃ l₁ ∈ 𝔩, ∃ l₂ ∈ 𝔩, ∃ u ∈ 𝔲_pos, ∃ v ∈ 𝔲_neg,
        l₁ - l₂ ∈ 𝔷_𝔩 ∧ p.1 = l₁ + u ∧ p.2 = l₂ + v := Iff.rfl

/-- Inclusion of `lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos` into `lieBasepointStabilizer`. -/
theorem lieParabolicFiber_le_lieBasepointStabilizer (𝔲_neg 𝔩 𝔲_pos 𝔷_𝔩 : Submodule K 𝔤) :
    lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos ≤ lieBasepointStabilizer 𝔲_neg 𝔩 𝔲_pos 𝔷_𝔩 :=
  fun _ ⟨l, hl, u, hu, v, hv, h₁, h₂⟩ ↦
    ⟨l, hl, l, hl, u, hu, v, hv, by rw [sub_self]; exact 𝔷_𝔩.zero_mem, h₁, h₂⟩

/-- Linear isomorphism `(𝔩 × 𝔲_pos × 𝔲_neg) ≃ₗ[K] lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos` when `𝔲_neg ⊔ 𝔩`
is disjoint from `𝔲_pos`. -/
noncomputable def lieParabolicFiberLinearEquiv {𝔲_neg 𝔩 𝔲_pos : Submodule K 𝔤}
    (hdisj : Disjoint (𝔲_neg ⊔ 𝔩) 𝔲_pos) :
    (𝔩 × 𝔲_pos × 𝔲_neg) ≃ₗ[K] lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos :=
  LinearEquiv.ofBijective
    { toFun := fun x ↦ ⟨((x.1 : 𝔤) + (x.2.1 : 𝔤), (x.1 : 𝔤) + (x.2.2 : 𝔤)),
        ⟨x.1, x.1.2, x.2.1, x.2.1.2, x.2.2, x.2.2.2, rfl, rfl⟩⟩
      map_add' := fun _ _ ↦ Subtype.ext <| Prod.ext
        (by simp [add_add_add_comm]) (by simp [add_add_add_comm])
      map_smul' := fun _ _ ↦ Subtype.ext <| Prod.ext (by simp [smul_add]) (by simp [smul_add]) }
    ⟨fun x y hxy ↦ by
      have hfst : (x.1 : 𝔤) + x.2.1 = (y.1 : 𝔤) + y.2.1 :=
        congrArg (fun z : lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos ↦ z.1.1) hxy
      have hsnd : (x.1 : 𝔤) + x.2.2 = (y.1 : 𝔤) + y.2.2 :=
        congrArg (fun z : lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos ↦ z.1.2) hxy
      have hu_eq : (x.2.1 : 𝔤) - y.2.1 = (y.1 : 𝔤) - x.1 := by
        calc (x.2.1 : 𝔤) - y.2.1 = ((x.1 : 𝔤) + x.2.1) - x.1 - y.2.1 := by abel
          _ = ((y.1 : 𝔤) + y.2.1) - x.1 - y.2.1 := by rw [hfst]
          _ = (y.1 : 𝔤) - x.1 := by abel
      have hu0 : (x.2.1 : 𝔤) - y.2.1 = 0 := (Submodule.mem_bot K).mp <| hdisj.le_bot
        ⟨hu_eq ▸ Submodule.mem_sup_right (𝔩.sub_mem y.1.2 x.1.2), 𝔲_pos.sub_mem x.2.1.2 y.2.1.2⟩
      have hu : x.2.1 = y.2.1 := Subtype.ext (sub_eq_zero.mp hu0)
      have hl : x.1 = y.1 := Subtype.ext <| add_right_cancel (congrArg Subtype.val hu ▸ hfst)
      have hv : x.2.2 = y.2.2 := Subtype.ext <| add_left_cancel (congrArg Subtype.val hl ▸ hsnd)
      exact Prod.ext hl (Prod.ext hu hv),
    fun z ↦ by
      rcases mem_lieParabolicFiber_iff.mp z.2 with ⟨l, hl, u, hu, v, hv, h₁, h₂⟩
      exact ⟨(⟨l, hl⟩, ⟨u, hu⟩, ⟨v, hv⟩), Subtype.ext (Prod.ext h₁.symm h₂.symm)⟩⟩

theorem lieParabolicFiberLinearEquiv_def {𝔲_neg 𝔩 𝔲_pos : Submodule K 𝔤}
    (hdisj : Disjoint (𝔲_neg ⊔ 𝔩) 𝔲_pos) (x : 𝔩 × 𝔲_pos × 𝔲_neg) :
    (lieParabolicFiberLinearEquiv hdisj x : 𝔤 × 𝔤) =
      ((x.1 : 𝔤) + (x.2.1 : 𝔤), (x.1 : 𝔤) + (x.2.2 : 𝔤)) := (rfl)

@[simp, grind =] theorem coe_lieParabolicFiberLinearEquiv_apply {𝔲_neg 𝔩 𝔲_pos : Submodule K 𝔤}
    (hdisj : Disjoint (𝔲_neg ⊔ 𝔩) 𝔲_pos) (x : 𝔩 × 𝔲_pos × 𝔲_neg) :
    (lieParabolicFiberLinearEquiv hdisj x : 𝔤 × 𝔤) =
      ((x.1 : 𝔤) + (x.2.1 : 𝔤), (x.1 : 𝔤) + (x.2.2 : 𝔤)) := (rfl)

@[simp, grind =] theorem lieParabolicFiberLinearEquiv_symm_apply {𝔲_neg 𝔩 𝔲_pos : Submodule K 𝔤}
    (hdisj : Disjoint (𝔲_neg ⊔ 𝔩) 𝔲_pos) (l : 𝔩) (u : 𝔲_pos) (v : 𝔲_neg)
    (hp : ((l : 𝔤) + (u : 𝔤), (l : 𝔤) + (v : 𝔤)) ∈ lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos) :
    (lieParabolicFiberLinearEquiv hdisj).symm ⟨((l : 𝔤) + (u : 𝔤), (l : 𝔤) + (v : 𝔤)), hp⟩ =
      (l, u, v) := (lieParabolicFiberLinearEquiv hdisj).injective (by ext <;> simp)

end LieParabolicLinear

section LieParabolicSubalgebra

variable {K 𝔤 : Type*} [CommRing K] [LieRing 𝔤] [LieAlgebra K 𝔤]

/-- When `𝔩`, `𝔲_pos`, and `𝔲_neg` are closed under Lie brackets and `𝔩` normalizes both `𝔲_pos`
and `𝔲_neg`, `lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos` forms a `LieSubalgebra K (𝔤 × 𝔤)`. -/
def lieParabolicSubalgebra (𝔲_neg 𝔩 𝔲_pos : Submodule K 𝔤)
    (h𝔩 : ∀ x ∈ 𝔩, ∀ y ∈ 𝔩, ⁅x, y⁆ ∈ 𝔩) (hpos : ∀ x ∈ 𝔲_pos, ∀ y ∈ 𝔲_pos, ⁅x, y⁆ ∈ 𝔲_pos)
    (hneg : ∀ x ∈ 𝔲_neg, ∀ y ∈ 𝔲_neg, ⁅x, y⁆ ∈ 𝔲_neg)
    (h𝔩_pos : ∀ l ∈ 𝔩, ∀ u ∈ 𝔲_pos, ⁅l, u⁆ ∈ 𝔲_pos)
    (h𝔩_neg : ∀ l ∈ 𝔩, ∀ v ∈ 𝔲_neg, ⁅l, v⁆ ∈ 𝔲_neg) : LieSubalgebra K (𝔤 × 𝔤) where
  __ := lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos
  lie_mem' {a b} ha hb := by
    rcases mem_lieParabolicFiber_iff.mp ha with ⟨l₁, hl₁, u₁, hu₁, v₁, hv₁, ha₁, ha₂⟩
    rcases mem_lieParabolicFiber_iff.mp hb with ⟨l₂, hl₂, u₂, hu₂, v₂, hv₂, hb₁, hb₂⟩
    have hul : ⁅u₁, l₂⁆ ∈ 𝔲_pos := by rw [← lie_skew]; exact 𝔲_pos.neg_mem (h𝔩_pos l₂ hl₂ u₁ hu₁)
    have hvl : ⁅v₁, l₂⁆ ∈ 𝔲_neg := by rw [← lie_skew]; exact 𝔲_neg.neg_mem (h𝔩_neg l₂ hl₂ v₁ hv₁)
    exact mem_lieParabolicFiber_iff.mpr ⟨⁅l₁, l₂⁆, h𝔩 l₁ hl₁ l₂ hl₂,
      ⁅l₁, u₂⁆ + ⁅u₁, l₂⁆ + ⁅u₁, u₂⁆,
      𝔲_pos.add_mem (𝔲_pos.add_mem (h𝔩_pos l₁ hl₁ u₂ hu₂) hul) (hpos u₁ hu₁ u₂ hu₂),
      ⁅l₁, v₂⁆ + ⁅v₁, l₂⁆ + ⁅v₁, v₂⁆,
      𝔲_neg.add_mem (𝔲_neg.add_mem (h𝔩_neg l₁ hl₁ v₂ hv₂) hvl) (hneg v₁ hv₁ v₂ hv₂),
      by change ⁅a.1, b.1⁆ = _; rw [ha₁, hb₁, add_lie, lie_add, lie_add]; abel,
      by change ⁅a.2, b.2⁆ = _; rw [ha₂, hb₂, add_lie, lie_add, lie_add]; abel⟩

theorem lieParabolicSubalgebra_def (𝔲_neg 𝔩 𝔲_pos : Submodule K 𝔤)
    (h𝔩 : ∀ x ∈ 𝔩, ∀ y ∈ 𝔩, ⁅x, y⁆ ∈ 𝔩) (hpos : ∀ x ∈ 𝔲_pos, ∀ y ∈ 𝔲_pos, ⁅x, y⁆ ∈ 𝔲_pos)
    (hneg : ∀ x ∈ 𝔲_neg, ∀ y ∈ 𝔲_neg, ⁅x, y⁆ ∈ 𝔲_neg)
    (h𝔩_pos : ∀ l ∈ 𝔩, ∀ u ∈ 𝔲_pos, ⁅l, u⁆ ∈ 𝔲_pos)
    (h𝔩_neg : ∀ l ∈ 𝔩, ∀ v ∈ 𝔲_neg, ⁅l, v⁆ ∈ 𝔲_neg) :
    (lieParabolicSubalgebra 𝔲_neg 𝔩 𝔲_pos h𝔩 hpos hneg h𝔩_pos h𝔩_neg).toSubmodule =
      lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos := (rfl)

@[simp, grind =] theorem mem_lieParabolicSubalgebra_iff {𝔲_neg 𝔩 𝔲_pos : Submodule K 𝔤}
    {h𝔩 : ∀ x ∈ 𝔩, ∀ y ∈ 𝔩, ⁅x, y⁆ ∈ 𝔩} {hpos : ∀ x ∈ 𝔲_pos, ∀ y ∈ 𝔲_pos, ⁅x, y⁆ ∈ 𝔲_pos}
    {hneg : ∀ x ∈ 𝔲_neg, ∀ y ∈ 𝔲_neg, ⁅x, y⁆ ∈ 𝔲_neg}
    {h𝔩_pos : ∀ l ∈ 𝔩, ∀ u ∈ 𝔲_pos, ⁅l, u⁆ ∈ 𝔲_pos}
    {h𝔩_neg : ∀ l ∈ 𝔩, ∀ v ∈ 𝔲_neg, ⁅l, v⁆ ∈ 𝔲_neg} {p : 𝔤 × 𝔤} :
    p ∈ lieParabolicSubalgebra 𝔲_neg 𝔩 𝔲_pos h𝔩 hpos hneg h𝔩_pos h𝔩_neg ↔
      p ∈ lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos := Iff.rfl

end LieParabolicSubalgebra

section SplitKillingAndDimension

variable {K 𝔤 : Type*} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤]

/-- Exact dimension theorem: for any triangular direct-sum decomposition
`𝔤 = 𝔲_neg ⊕ 𝔩 ⊕ 𝔲_pos` of a finite-dimensional Lie algebra `𝔤`, the parabolic fiber
`lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos` has `finrank` equal to `Module.finrank K 𝔤`. -/
theorem finrank_lieParabolicFiber [FiniteDimensional K 𝔤] {𝔲_neg 𝔩 𝔲_pos : Submodule K 𝔤}
    (htop : 𝔲_neg ⊔ 𝔩 ⊔ 𝔲_pos = ⊤) (hdisj₁ : Disjoint 𝔲_neg 𝔩)
    (hdisj₂ : Disjoint (𝔲_neg ⊔ 𝔩) 𝔲_pos) :
    Module.finrank K (lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos) = Module.finrank K 𝔤 := by
  have hfib := (lieParabolicFiberLinearEquiv hdisj₂).symm.finrank_eq
  rw [Module.finrank_prod, Module.finrank_prod] at hfib
  have hsup₂ := Submodule.finrank_sup_add_finrank_inf_eq (𝔲_neg ⊔ 𝔩) 𝔲_pos
  rw [hdisj₂.eq_bot, finrank_bot, add_zero, htop, finrank_top] at hsup₂
  have hsup₁ := Submodule.finrank_sup_add_finrank_inf_eq 𝔲_neg 𝔩
  rw [hdisj₁.eq_bot, finrank_bot, add_zero] at hsup₁
  lia

private lemma killingForm_eq_zero_of_lie_eq_smul {h v : 𝔤} {c : K} (hlie : ⁅h, v⁆ = c • v)
    (hc : c ≠ 0) : killingForm K 𝔤 h v = 0 := by
  have hinv := LieModule.traceForm_apply_lie_apply K 𝔤 𝔤 h h v
  rw [lie_self, map_zero, LinearMap.zero_apply, hlie, map_smul, smul_eq_mul] at hinv
  exact (mul_eq_zero.mp hinv.symm).resolve_left hc

private lemma killingForm_self_eq_zero_of_lie_eq_smul [NeZero (2 : K)] {h v : 𝔤} {c : K}
    (hlie : ⁅h, v⁆ = c • v) (hc : c ≠ 0) : killingForm K 𝔤 v v = 0 := by
  have hinv := LieModule.traceForm_apply_lie_apply' K 𝔤 𝔤 h v v
  rw [hlie, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul] at hinv
  have h2 : (2 : K) * (c * killingForm K 𝔤 v v) = 0 := by
    change (2 : K) * (c * LieModule.traceForm K 𝔤 𝔤 v v) = 0
    rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact hinv
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)).resolve_left hc

variable (K 𝔤) in
/-- Split Killing bilinear form `κ_split((x₁, y₁), (x₂, y₂)) = κ(x₁, x₂) - κ(y₁, y₂)` on `𝔤 × 𝔤`. -/
noncomputable def killingSplitForm : LinearMap.BilinForm K (𝔤 × 𝔤) :=
  (killingForm K 𝔤).prod (-killingForm K 𝔤)

theorem killingSplitForm_def :
    killingSplitForm K 𝔤 = (killingForm K 𝔤).prod (-killingForm K 𝔤) := (rfl)

@[simp, grind =] theorem killingSplitForm_apply (p q : 𝔤 × 𝔤) :
    killingSplitForm K 𝔤 p q = killingForm K 𝔤 p.1 q.1 - killingForm K 𝔤 p.2 q.2 := by
  simp [killingSplitForm_def, sub_eq_add_neg]

/-- `killingSplitForm` is symmetric. -/
theorem killingSplitForm_isSymm : (killingSplitForm K 𝔤).IsSymm :=
  ⟨fun p q ↦ by
    simp [LieModule.traceForm_comm K 𝔤 𝔤 p.1 q.1, LieModule.traceForm_comm K 𝔤 𝔤 p.2 q.2]⟩

/-- When `𝔤` is a Killing Lie algebra, `killingSplitForm K 𝔤` is nondegenerate. -/
theorem killingSplitForm_nondegenerate [IsKilling K 𝔤] :
    (killingSplitForm K 𝔤).Nondegenerate := by
  rw [killingSplitForm_def, LinearMap.BilinForm.nondegenerate_prod_iff]
  have hnd := IsKilling.killingForm_nondegenerate K 𝔤
  exact ⟨hnd, ⟨fun x hx ↦ hnd.1 x fun y ↦ neg_eq_zero.mp (hx y),
    fun x hx ↦ hnd.2 x fun y ↦ neg_eq_zero.mp (hx y)⟩⟩

/-- Expression of `killingSplitForm` via `TauCeti.killingDuality`. -/
theorem killingSplitForm_apply_eq_killingDuality [FiniteDimensional K 𝔤] [IsKilling K 𝔤]
    (p q : 𝔤 × 𝔤) : killingSplitForm K 𝔤 p q =
      TauCeti.killingDuality K 𝔤 p.1 q.1 - TauCeti.killingDuality K 𝔤 p.2 q.2 := by simp

variable (K 𝔤) in
/-- Split Killing linear equivalence `(𝔤 × 𝔤) ≃ₗ[K] Module.Dual K (𝔤 × 𝔤)` induced by
`TauCeti.killingDuality` on the first factor and `-TauCeti.killingDuality` on the second factor. -/
noncomputable def killingSplitDuality [FiniteDimensional K 𝔤] [IsKilling K 𝔤] :
    (𝔤 × 𝔤) ≃ₗ[K] Module.Dual K (𝔤 × 𝔤) :=
  (((TauCeti.killingDuality K 𝔤).toLinearEquiv).prodCongr
    ((LinearEquiv.neg K).trans (TauCeti.killingDuality K 𝔤).toLinearEquiv)).trans
    (Module.dualProdDualEquivDual K 𝔤 𝔤)

theorem killingSplitDuality_def [FiniteDimensional K 𝔤] [IsKilling K 𝔤] :
    killingSplitDuality K 𝔤 =
      (((TauCeti.killingDuality K 𝔤).toLinearEquiv).prodCongr
        ((LinearEquiv.neg K).trans (TauCeti.killingDuality K 𝔤).toLinearEquiv)).trans
        (Module.dualProdDualEquivDual K 𝔤 𝔤) := (rfl)

@[simp, grind =] theorem killingSplitDuality_apply [FiniteDimensional K 𝔤] [IsKilling K 𝔤]
    (p q : 𝔤 × 𝔤) : killingSplitDuality K 𝔤 p q = killingSplitForm K 𝔤 p q := by
  simp [killingSplitDuality_def, sub_eq_add_neg]

/-- Isotropy of `lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos` under `killingSplitForm` when `𝔲_pos` and `𝔲_neg`
are Killing-isotropic and `𝔩` is Killing-orthogonal to `𝔲_pos ⊔ 𝔲_neg`. -/
theorem le_killingSplitOrthogonal_lieParabolicFiber {𝔲_neg 𝔩 𝔲_pos : Submodule K 𝔤}
    (hpos : 𝔲_pos ≤ (killingForm K 𝔤).orthogonal 𝔲_pos)
    (hneg : 𝔲_neg ≤ (killingForm K 𝔤).orthogonal 𝔲_neg)
    (hortho : 𝔲_pos ⊔ 𝔲_neg ≤ (killingForm K 𝔤).orthogonal 𝔩) :
    lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos ≤
      (killingSplitForm K 𝔤).orthogonal (lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos) := by
  intro q hq p hp
  rcases mem_lieParabolicFiber_iff.mp hp with ⟨l₁, hl₁, u₁, hu₁, v₁, hv₁, hp₁, hp₂⟩
  rcases mem_lieParabolicFiber_iff.mp hq with ⟨l₂, hl₂, u₂, hu₂, v₂, hv₂, hq₁, hq₂⟩
  have hlu₂ : killingForm K 𝔤 l₁ u₂ = 0 := hortho (Submodule.mem_sup_left hu₂) l₁ hl₁
  have hul₁ : killingForm K 𝔤 u₁ l₂ = 0 :=
    LieModule.traceForm_comm K 𝔤 𝔤 u₁ l₂ ▸ hortho (Submodule.mem_sup_left hu₁) l₂ hl₂
  have hlv₂ : killingForm K 𝔤 l₁ v₂ = 0 := hortho (Submodule.mem_sup_right hv₂) l₁ hl₁
  have hvl₁ : killingForm K 𝔤 v₁ l₂ = 0 :=
    LieModule.traceForm_comm K 𝔤 𝔤 v₁ l₂ ▸ hortho (Submodule.mem_sup_right hv₁) l₂ hl₂
  rw [killingSplitForm_apply, hp₁, hp₂, hq₁, hq₂]
  simp [map_add, LinearMap.add_apply, hlu₂, hul₁, hlv₂, hvl₁, hpos hu₂ u₁ hu₁, hneg hv₂ v₁ hv₁]

/-- Lagrangian self-orthogonality of `lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos` with respect to
`killingSplitForm` on a finite-dimensional Killing Lie algebra `𝔤` with triangular decomposition
`𝔤 = 𝔲_neg ⊕ 𝔩 ⊕ 𝔲_pos`. -/
theorem killingSplitOrthogonal_lieParabolicFiber [FiniteDimensional K 𝔤] [IsKilling K 𝔤]
    {𝔲_neg 𝔩 𝔲_pos : Submodule K 𝔤}
    (htop : 𝔲_neg ⊔ 𝔩 ⊔ 𝔲_pos = ⊤) (hdisj₁ : Disjoint 𝔲_neg 𝔩)
    (hdisj₂ : Disjoint (𝔲_neg ⊔ 𝔩) 𝔲_pos)
    (hpos : 𝔲_pos ≤ (killingForm K 𝔤).orthogonal 𝔲_pos)
    (hneg : 𝔲_neg ≤ (killingForm K 𝔤).orthogonal 𝔲_neg)
    (hortho : 𝔲_pos ⊔ 𝔲_neg ≤ (killingForm K 𝔤).orthogonal 𝔩) :
    (killingSplitForm K 𝔤).orthogonal (lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos) =
      lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos := by
  symm
  refine Submodule.eq_of_le_of_finrank_eq
    (le_killingSplitOrthogonal_lieParabolicFiber hpos hneg hortho) ?_
  rw [LinearMap.BilinForm.finrank_orthogonal (killingSplitForm_nondegenerate (K := K) (𝔤 := 𝔤)),
    Module.finrank_prod, finrank_lieParabolicFiber htop hdisj₁ hdisj₂]
  lia

end SplitKillingAndDimension

/-! ### Vertical log-nondegeneracy surjectivity and vertical leaf tangent spaces -/

section VerticalLeafOperators

variable {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]

/-- Vertical infinitesimal conjugation operator `id - A` associated to an endomorphism
`A : M →ₗ[K] M` (modeling `(X, Y) ↦ (X - Ad_{x⁻¹} X, Y - Ad_{y⁻¹} Y)`). -/
def rhoVert (A : M →ₗ[K] M) : M →ₗ[K] M := LinearMap.id - A

theorem rhoVert_def (A : M →ₗ[K] M) : rhoVert A = LinearMap.id - A := (rfl)

@[simp, grind =] theorem rhoVert_apply (A : M →ₗ[K] M) (w : M) : rhoVert A w = w - A w := (rfl)

/-- Vertical bivector contraction operator `id + A` associated to an endomorphism
`A : M →ₗ[K] M` (modeling `(X, Y) ↦ (X + Ad_{x⁻¹} X, Y + Ad_{y⁻¹} Y)`). -/
def piVert (A : M →ₗ[K] M) : M →ₗ[K] M := LinearMap.id + A

theorem piVert_def (A : M →ₗ[K] M) : piVert A = LinearMap.id + A := (rfl)

@[simp, grind =] theorem piVert_apply (A : M →ₗ[K] M) (w : M) : piVert A w = w + A w := (rfl)

/-- Fundamental polarization identity `rhoVert A w + piVert A w = (2 : K) • w`. -/
theorem rhoVert_add_piVert_apply (A : M →ₗ[K] M) (w : M) :
    rhoVert A w + piVert A w = (2 : K) • w := by
  rw [rhoVert_apply, piVert_apply, two_smul]; abel

/-- Operator identity for vertical compensation: `(A - id) ∘ (A⁻¹ + id) = A - A⁻¹` for any
linear automorphism `A : M ≃ₗ[K] M`. -/
theorem vertical_compensation_identity (A : M ≃ₗ[K] M) :
    (A.toLinearMap - LinearMap.id).comp (A.symm.toLinearMap + LinearMap.id) =
      A.toLinearMap - A.symm.toLinearMap := by
  ext w; simp [sub_eq_add_neg]; abel

/-- Elementwise vertical compensation identity `(A - id)((A⁻¹ + id) w) = A w - A⁻¹ w`. -/
theorem vertical_compensation_apply (A : M ≃ₗ[K] M) (w : M) :
    (A.toLinearMap - LinearMap.id : M →ₗ[K] M)
        ((A.symm.toLinearMap + LinearMap.id : M →ₗ[K] M) w) =
      A w - A.symm w :=
  DFunLike.congr_fun (vertical_compensation_identity A) w

/-- Relation between `rhoVert`, `piVert`, and `vertical_compensation_identity`:
`rhoVert A ∘ piVert A⁻¹ = A⁻¹ - A`. -/
theorem rhoVert_comp_piVert_symm (A : M ≃ₗ[K] M) :
    (rhoVert A.toLinearMap).comp (piVert A.symm.toLinearMap) =
      A.symm.toLinearMap - A.toLinearMap := by
  ext w; simp [sub_eq_add_neg]; abel

end VerticalLeafOperators

section VerticalLeafField

/-- Unconditional vertical log-nondegeneracy surjectivity: over any field `K` with `2 ≠ 0`,
`LinearMap.range (rhoVert A) ⊔ LinearMap.range (piVert A) = ⊤` for every linear endomorphism `A`,
even when `A` has eigenvalue `-1`. -/
theorem range_rhoVert_sup_piVert_eq_top {K M : Type*} [Field K] [NeZero (2 : K)]
    [AddCommGroup M] [Module K M] (A : M →ₗ[K] M) :
    LinearMap.range (rhoVert A) ⊔ LinearMap.range (piVert A) = ⊤ := by
  rw [eq_top_iff]; intro w _
  have hw : w = (2 : K)⁻¹ • rhoVert A w + (2 : K)⁻¹ • piVert A w := by
    rw [← smul_add, rhoVert_add_piVert_apply, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [hw]
  exact Submodule.add_mem_sup
    (Submodule.smul_mem _ _ (LinearMap.mem_range_self (rhoVert A) w))
    (Submodule.smul_mem _ _ (LinearMap.mem_range_self (piVert A) w))

/-- Positive-factor vertical compensation identity:
`2⁻¹ • (A - id)((A⁻¹ + id) w) + 2⁻¹ • (A⁻¹ w - A w) = 0`. -/
theorem vertical_compensation_pos {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (A : M ≃ₗ[K] M) (w : M) :
    (2 : K)⁻¹ • (A.toLinearMap - LinearMap.id : M →ₗ[K] M)
        ((A.symm.toLinearMap + LinearMap.id : M →ₗ[K] M) w) +
      (2 : K)⁻¹ • (A.symm w - A w) = 0 := by
  rw [vertical_compensation_apply, ← smul_add, sub_add_sub_cancel, sub_self, smul_zero]

/-- Negative-factor vertical compensation identity:
`-2⁻¹ • (A - id)((A⁻¹ + id) w) + 2⁻¹ • (A w - A⁻¹ w) = 0`. -/
theorem vertical_compensation_neg {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (A : M ≃ₗ[K] M) (w : M) :
    -((2 : K)⁻¹ • (A.toLinearMap - LinearMap.id : M →ₗ[K] M)
        ((A.symm.toLinearMap + LinearMap.id : M →ₗ[K] M) w)) +
      (2 : K)⁻¹ • (A w - A.symm w) = 0 := by
  rw [vertical_compensation_apply, neg_add_cancel]

end VerticalLeafField

section DerivedLeafSubspace

variable {K 𝔤 : Type*} [CommRing K] [AddCommGroup 𝔤] [Module K 𝔤]

/-- Derived parabolic submodule inside `lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos` associated to a submodule
`𝔩_der` (representing `[𝔩, 𝔩]`), consisting of elements `(l + u, l + v)` with `l ∈ 𝔩_der`,
`u ∈ 𝔲_pos`, and `v ∈ 𝔲_neg`. -/
def lieParabolicDerived (𝔲_neg 𝔩 𝔲_pos 𝔩_der : Submodule K 𝔤) :
    Submodule K (lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos) :=
  (lieParabolicFiber 𝔲_neg 𝔩_der 𝔲_pos).comap (lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos).subtype

theorem lieParabolicDerived_def (𝔲_neg 𝔩 𝔲_pos 𝔩_der : Submodule K 𝔤) :
    lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der =
      (lieParabolicFiber 𝔲_neg 𝔩_der 𝔲_pos).comap (lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos).subtype :=
  (rfl)

@[simp, grind =] theorem mem_lieParabolicDerived_iff {𝔲_neg 𝔩 𝔲_pos 𝔩_der : Submodule K 𝔤}
    {w : lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos} :
    w ∈ lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der ↔
      ∃ l ∈ 𝔩_der, ∃ u ∈ 𝔲_pos, ∃ v ∈ 𝔲_neg, w.1.1 = l + u ∧ w.1.2 = l + v := Iff.rfl

/-- When `𝔩_der ≤ 𝔩`, mapping `lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der` into `𝔤 × 𝔤` recovers
`lieParabolicFiber 𝔲_neg 𝔩_der 𝔲_pos`. -/
theorem map_subtype_lieParabolicDerived {𝔲_neg 𝔩 𝔲_pos 𝔩_der : Submodule K 𝔤} (hder : 𝔩_der ≤ 𝔩) :
    (lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der).map (lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos).subtype =
      lieParabolicFiber 𝔲_neg 𝔩_der 𝔲_pos := by
  rw [lieParabolicDerived_def]; refine Submodule.map_comap_eq_self ?_
  rw [Submodule.range_subtype]; exact lieParabolicFiber_mono_mid hder

/-- If `A` induces the identity modulo `lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der`, then
`LinearMap.range (rhoVert A)` is contained in `lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der`. -/
theorem range_rhoVert_le_lieParabolicDerived {𝔲_neg 𝔩 𝔲_pos 𝔩_der : Submodule K 𝔤}
    {A : lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos →ₗ[K] lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos}
    (hA : ∀ w, w - A w ∈ lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der) :
    LinearMap.range (rhoVert A) ≤ lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der := by
  rintro _ ⟨w, rfl⟩; rw [rhoVert_apply]; exact hA w

/-- If `A` induces the identity modulo `lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der`, then `piVert A`
maps `lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der` into itself. -/
theorem map_piVert_lieParabolicDerived_le {𝔲_neg 𝔩 𝔲_pos 𝔩_der : Submodule K 𝔤}
    {A : lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos →ₗ[K] lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos}
    (hA : ∀ w, w - A w ∈ lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der) :
    (lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der).map (piVert A) ≤
      lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der := by
  rintro _ ⟨w, hw, rfl⟩
  rw [show piVert A w = (2 : K) • w - (w - A w) by rw [piVert_apply, two_smul]; abel]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ (2 : K) hw) (hA w)

/-- Set-image form of `piVert A`-invariance on `lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der`. -/
theorem image_piVert_lieParabolicDerived_subset {𝔲_neg 𝔩 𝔲_pos 𝔩_der : Submodule K 𝔤}
    {A : lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos →ₗ[K] lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos}
    (hA : ∀ w, w - A w ∈ lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der) :
    (piVert A) '' (lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der : Set _) ⊆
      (lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der : Set _) :=
  map_piVert_lieParabolicDerived_le hA

end DerivedLeafSubspace

section DerivedLeafField

/-- Vertical leaf tangent space theorem: over any field `K` with `2 ≠ 0`, whenever `A` induces the
identity modulo `lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der`, the vertical span
`LinearMap.range (rhoVert A) ⊔ (lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der).map (piVert A)` equals
`lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der` unconditionally, with no eigenvalue-`-1` singularities. -/
theorem verticalLeafSubspace_eq_derived {K 𝔤 : Type*} [Field K] [NeZero (2 : K)]
    [AddCommGroup 𝔤] [Module K 𝔤] {𝔲_neg 𝔩 𝔲_pos 𝔩_der : Submodule K 𝔤}
    {A : lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos →ₗ[K] lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos}
    (hA : ∀ w, w - A w ∈ lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der) :
    LinearMap.range (rhoVert A) ⊔ (lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der).map (piVert A) =
      lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der := by
  refine le_antisymm
    (sup_le (range_rhoVert_le_lieParabolicDerived hA) (map_piVert_lieParabolicDerived_le hA)) ?_
  intro w hw
  have hdecomp : w = (2 : K)⁻¹ • rhoVert A w + (2 : K)⁻¹ • piVert A w := by
    rw [← smul_add, rhoVert_add_piVert_apply, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [hdecomp]
  exact Submodule.add_mem_sup
    (Submodule.smul_mem _ _ (LinearMap.mem_range_self (rhoVert A) w))
    (Submodule.smul_mem _ _ (Submodule.mem_map_of_mem hw))

end DerivedLeafField

section BasepointStabilizerOrthogonal

variable {K 𝔤 : Type*} [Field K] [LieRing 𝔤] [LieAlgebra K 𝔤]

/-- Split-Killing orthogonal complement of `lieBasepointStabilizer 𝔲_neg 𝔩 𝔲_pos 𝔷_𝔩` equals
`lieParabolicFiber 𝔲_neg 𝔩_der 𝔲_pos` when `𝔤 = 𝔲_neg ⊕ 𝔩 ⊕ 𝔲_pos` is a Killing-isotropic
triangular decomposition and `𝔩 = 𝔩_der ⊔ 𝔷_𝔩` is Killing-orthogonal. -/
theorem killingSplitOrthogonal_lieBasepointStabilizer_eq_fiber [FiniteDimensional K 𝔤]
    [IsKilling K 𝔤] {𝔲_neg 𝔩 𝔲_pos 𝔩_der 𝔷_𝔩 : Submodule K 𝔤}
    (htop : 𝔲_neg ⊔ 𝔩 ⊔ 𝔲_pos = ⊤) (hdisj₁ : Disjoint 𝔲_neg 𝔩)
    (hdisj₂ : Disjoint (𝔲_neg ⊔ 𝔩) 𝔲_pos)
    (hpos : 𝔲_pos ≤ (killingForm K 𝔤).orthogonal 𝔲_pos)
    (hneg : 𝔲_neg ≤ (killingForm K 𝔤).orthogonal 𝔲_neg)
    (hortho : 𝔲_pos ⊔ 𝔲_neg ≤ (killingForm K 𝔤).orthogonal 𝔩)
    (hl_sum : 𝔩_der ⊔ 𝔷_𝔩 = 𝔩)
    (hl_orth : ∀ d ∈ 𝔩_der, ∀ z ∈ 𝔷_𝔩, killingForm K 𝔤 d z = 0) :
    (killingSplitForm K 𝔤).orthogonal (lieBasepointStabilizer 𝔲_neg 𝔩 𝔲_pos 𝔷_𝔩) =
      lieParabolicFiber 𝔲_neg 𝔩_der 𝔲_pos := by
  have hder_le : 𝔩_der ≤ 𝔩 := hl_sum ▸ le_sup_left
  have hz_le : 𝔷_𝔩 ≤ 𝔩 := hl_sum ▸ le_sup_right
  refine le_antisymm ?_ ?_
  · intro w hw
    have hw_fib : w ∈ (killingSplitForm K 𝔤).orthogonal (lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos) :=
      fun p hp ↦ hw p (lieParabolicFiber_le_lieBasepointStabilizer 𝔲_neg 𝔩 𝔲_pos 𝔷_𝔩 hp)
    rw [killingSplitOrthogonal_lieParabolicFiber htop hdisj₁ hdisj₂ hpos hneg hortho] at hw_fib
    rcases mem_lieParabolicFiber_iff.mp hw_fib with ⟨l, hl, u, hu, v, hv, hw₁, hw₂⟩
    have hzl : ∀ z ∈ 𝔷_𝔩, killingForm K 𝔤 z l = 0 := by
      intro z hz
      have hz_mem : (z, (0 : 𝔤)) ∈ lieBasepointStabilizer 𝔲_neg 𝔩 𝔲_pos 𝔷_𝔩 :=
        ⟨z, hz_le hz, 0, 𝔩.zero_mem, 0, 𝔲_pos.zero_mem, 0, 𝔲_neg.zero_mem,
          by rwa [sub_zero], by simp, by simp⟩
      have h0 := hw (z, 0) hz_mem
      have hzu : killingForm K 𝔤 z u = 0 := hortho (Submodule.mem_sup_left hu) z (hz_le hz)
      rw [killingSplitForm_apply, hw₁] at h0
      simpa [map_add, hzu] using h0
    obtain ⟨d, hd, z₀, hz₀, hdz⟩ := Submodule.mem_sup.mp (hl_sum ▸ hl)
    have hz₀_zero : z₀ = 0 := by
      refine (IsKilling.killingForm_nondegenerate K 𝔤).1 z₀ fun x ↦ ?_
      have hx : x ∈ 𝔲_neg ⊔ 𝔩 ⊔ 𝔲_pos := htop ▸ Submodule.mem_top
      obtain ⟨uv, huv, u', hu', rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨v', hv', l', hl', rfl⟩ := Submodule.mem_sup.mp huv
      obtain ⟨d', hd', z', hz', rfl⟩ := Submodule.mem_sup.mp (hl_sum ▸ hl')
      have hv'0 : killingForm K 𝔤 z₀ v' = 0 :=
        hortho (Submodule.mem_sup_right hv') z₀ (hz_le hz₀)
      have hu'0 : killingForm K 𝔤 z₀ u' = 0 :=
        hortho (Submodule.mem_sup_left hu') z₀ (hz_le hz₀)
      have hd'0 : killingForm K 𝔤 z₀ d' = 0 := by
        rw [LieModule.traceForm_comm]; exact hl_orth d' hd' z₀ hz₀
      have hz'0 : killingForm K 𝔤 z₀ z' = 0 := by
        rw [LieModule.traceForm_comm, show z₀ = l - d by rw [← hdz]; abel, map_sub,
          hzl z' hz', LieModule.traceForm_comm K 𝔤 𝔤 z' d, hl_orth d hd z' hz', sub_zero]
      simp only [map_add, hv'0, hd'0, hz'0, hu'0, add_zero]
    rw [hz₀_zero, add_zero] at hdz
    exact ⟨d, hd, u, hu, v, hv, hdz ▸ hw₁, hdz ▸ hw₂⟩
  · intro w hw s hs
    rcases mem_lieParabolicFiber_iff.mp hw with ⟨d, hd, u, hu, v, hv, hw₁, hw₂⟩
    rcases mem_lieBasepointStabilizer_iff.mp hs with
      ⟨l₁, hl₁, l₂, hl₂, u', hu', v', hv', hz, hs₁, hs₂⟩
    have hdl : killingForm K 𝔤 l₁ d - killingForm K 𝔤 l₂ d = 0 := by
      rw [← LinearMap.sub_apply, ← map_sub, LieModule.traceForm_comm, hl_orth d hd (l₁ - l₂) hz]
    have hlu : killingForm K 𝔤 l₁ u = 0 := hortho (Submodule.mem_sup_left hu) l₁ hl₁
    have hul : killingForm K 𝔤 u' d = 0 := by
      rw [LieModule.traceForm_comm]; exact hortho (Submodule.mem_sup_left hu') d (hder_le hd)
    have hlv : killingForm K 𝔤 l₂ v = 0 := hortho (Submodule.mem_sup_right hv) l₂ hl₂
    have hvl : killingForm K 𝔤 v' d = 0 := by
      rw [LieModule.traceForm_comm]; exact hortho (Submodule.mem_sup_right hv') d (hder_le hd)
    rw [killingSplitForm_apply, hs₁, hs₂, hw₁, hw₂]
    simp only [map_add, LinearMap.add_apply, hlu, hul, hlv, hvl, hpos hu u' hu', hneg hv v' hv',
      add_zero]
    exact hdl

/-- Split-Killing orthogonal complement of `lieBasepointStabilizer 𝔲_neg 𝔩 𝔲_pos 𝔷_𝔩` equals
the embedded derived parabolic fiber `lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der`. -/
theorem killingSplitOrthogonal_lieBasepointStabilizer [FiniteDimensional K 𝔤] [IsKilling K 𝔤]
    {𝔲_neg 𝔩 𝔲_pos 𝔩_der 𝔷_𝔩 : Submodule K 𝔤}
    (htop : 𝔲_neg ⊔ 𝔩 ⊔ 𝔲_pos = ⊤) (hdisj₁ : Disjoint 𝔲_neg 𝔩)
    (hdisj₂ : Disjoint (𝔲_neg ⊔ 𝔩) 𝔲_pos)
    (hpos : 𝔲_pos ≤ (killingForm K 𝔤).orthogonal 𝔲_pos)
    (hneg : 𝔲_neg ≤ (killingForm K 𝔤).orthogonal 𝔲_neg)
    (hortho : 𝔲_pos ⊔ 𝔲_neg ≤ (killingForm K 𝔤).orthogonal 𝔩)
    (hl_sum : 𝔩_der ⊔ 𝔷_𝔩 = 𝔩)
    (hl_orth : ∀ d ∈ 𝔩_der, ∀ z ∈ 𝔷_𝔩, killingForm K 𝔤 d z = 0) :
    (killingSplitForm K 𝔤).orthogonal (lieBasepointStabilizer 𝔲_neg 𝔩 𝔲_pos 𝔷_𝔩) =
      (lieParabolicDerived 𝔲_neg 𝔩 𝔲_pos 𝔩_der).map (lieParabolicFiber 𝔲_neg 𝔩 𝔲_pos).subtype := by
  rw [map_subtype_lieParabolicDerived (hl_sum ▸ le_sup_left)]
  exact killingSplitOrthogonal_lieBasepointStabilizer_eq_fiber
    htop hdisj₁ hdisj₂ hpos hneg hortho hl_sum hl_orth

end BasepointStabilizerOrthogonal

/-! ### `[Nontrivial]` witnesses on `GL₂(ℚ)` and `𝔰𝔩₂(ℚ)` -/

section GLTwoWitness

private lemma diag_ne_zero_of_mul_zero {g : Matrix.GeneralLinearGroup (Fin 2) ℚ}
    (h : g.1 0 1 * g.1 1 0 = 0) : g.1 0 0 ≠ 0 ∧ g.1 1 1 ≠ 0 := by
  have hd : g.1 0 0 * g.1 1 1 ≠ 0 := by
    have hdet := g.det_ne_zero; rwa [Matrix.det_fin_two, h, sub_zero] at hdet
  exact ⟨left_ne_zero_of_mul hd, right_ne_zero_of_mul hd⟩

private lemma inv_entry_one_zero_eq_zero (g : Matrix.GeneralLinearGroup (Fin 2) ℚ)
    (hg : g.1 1 0 = 0) : (g⁻¹).1 1 0 = 0 := by
  have hmul : (g⁻¹ * g).1 1 0 = 0 := by simp
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hg, mul_zero, add_zero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right
    (diag_ne_zero_of_mul_zero (mul_eq_zero_of_right _ hg)).1

private lemma inv_entry_zero_one_eq_zero (g : Matrix.GeneralLinearGroup (Fin 2) ℚ)
    (hg : g.1 0 1 = 0) : (g⁻¹).1 0 1 = 0 := by
  have hmul : (g * g⁻¹).1 0 1 = 0 := by simp
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, hg, zero_mul, add_zero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left
    (diag_ne_zero_of_mul_zero (mul_eq_zero_of_left hg _)).1

/-- Standard upper-triangular Borel subgroup of `Matrix.GeneralLinearGroup (Fin 2) ℚ`. -/
def glTwoPosBorel : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℚ) where
  carrier := {g : Matrix.GeneralLinearGroup (Fin 2) ℚ | g.1 1 0 = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change (a.1 * b.1) 1 0 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, zero_mul, mul_zero, add_zero]
  inv_mem' {a} := inv_entry_one_zero_eq_zero a

theorem glTwoPosBorel_def :
    (glTwoPosBorel : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)) =
      {g : Matrix.GeneralLinearGroup (Fin 2) ℚ | g.1 1 0 = 0} := (rfl)

@[simp, grind =] theorem mem_glTwoPosBorel_iff {g : Matrix.GeneralLinearGroup (Fin 2) ℚ} :
    g ∈ glTwoPosBorel ↔ g.1 1 0 = 0 := Iff.rfl

/-- Standard lower-triangular opposite Borel subgroup of `Matrix.GeneralLinearGroup (Fin 2) ℚ`. -/
def glTwoNegBorel : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℚ) where
  carrier := {g : Matrix.GeneralLinearGroup (Fin 2) ℚ | g.1 0 1 = 0}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change (a.1 * b.1) 0 1 = 0
    rw [Matrix.mul_apply, Fin.sum_univ_two, ha, hb, mul_zero, zero_mul, add_zero]
  inv_mem' {a} := inv_entry_zero_one_eq_zero a

theorem glTwoNegBorel_def :
    (glTwoNegBorel : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)) =
      {g : Matrix.GeneralLinearGroup (Fin 2) ℚ | g.1 0 1 = 0} := (rfl)

@[simp, grind =] theorem mem_glTwoNegBorel_iff {g : Matrix.GeneralLinearGroup (Fin 2) ℚ} :
    g ∈ glTwoNegBorel ↔ g.1 0 1 = 0 := Iff.rfl

/-- Diagonal Levi projection `glTwoPosBorel →* ℚˣ × ℚˣ` onto the diagonal torus. -/
noncomputable def glTwoPosLeviHom : glTwoPosBorel →* ℚˣ × ℚˣ where
  toFun g := (Units.mk0 (g.1.1 0 0) (diag_ne_zero_of_mul_zero (mul_eq_zero_of_right _ g.2)).1,
    Units.mk0 (g.1.1 1 1) (diag_ne_zero_of_mul_zero (mul_eq_zero_of_right _ g.2)).2)
  map_one' := Prod.ext (Units.ext rfl) (Units.ext rfl)
  map_mul' a b := Prod.ext
    (Units.ext <| by change (a.1.1 * b.1.1) 0 0 = a.1.1 0 0 * b.1.1 0 0
                     rw [Matrix.mul_apply, Fin.sum_univ_two, b.2, mul_zero, add_zero])
    (Units.ext <| by change (a.1.1 * b.1.1) 1 1 = a.1.1 1 1 * b.1.1 1 1
                     rw [Matrix.mul_apply, Fin.sum_univ_two, a.2, zero_mul, zero_add])

theorem glTwoPosLeviHom_def (g : glTwoPosBorel) :
    ((glTwoPosLeviHom g).1 : ℚ) = g.1.1 0 0 ∧ ((glTwoPosLeviHom g).2 : ℚ) = g.1.1 1 1 := ⟨rfl, rfl⟩

@[simp, grind =] theorem coe_fst_glTwoPosLeviHom (g : glTwoPosBorel) :
    ((glTwoPosLeviHom g).1 : ℚ) = g.1.1 0 0 := (rfl)

@[simp, grind =] theorem coe_snd_glTwoPosLeviHom (g : glTwoPosBorel) :
    ((glTwoPosLeviHom g).2 : ℚ) = g.1.1 1 1 := (rfl)

/-- Diagonal Levi projection `glTwoNegBorel →* ℚˣ × ℚˣ` onto the diagonal torus. -/
noncomputable def glTwoNegLeviHom : glTwoNegBorel →* ℚˣ × ℚˣ where
  toFun g := (Units.mk0 (g.1.1 0 0) (diag_ne_zero_of_mul_zero (mul_eq_zero_of_left g.2 _)).1,
    Units.mk0 (g.1.1 1 1) (diag_ne_zero_of_mul_zero (mul_eq_zero_of_left g.2 _)).2)
  map_one' := Prod.ext (Units.ext rfl) (Units.ext rfl)
  map_mul' a b := Prod.ext
    (Units.ext <| by change (a.1.1 * b.1.1) 0 0 = a.1.1 0 0 * b.1.1 0 0
                     rw [Matrix.mul_apply, Fin.sum_univ_two, a.2, zero_mul, add_zero])
    (Units.ext <| by change (a.1.1 * b.1.1) 1 1 = a.1.1 1 1 * b.1.1 1 1
                     rw [Matrix.mul_apply, Fin.sum_univ_two, b.2, mul_zero, zero_add])

theorem glTwoNegLeviHom_def (g : glTwoNegBorel) :
    ((glTwoNegLeviHom g).1 : ℚ) = g.1.1 0 0 ∧ ((glTwoNegLeviHom g).2 : ℚ) = g.1.1 1 1 := ⟨rfl, rfl⟩

@[simp, grind =] theorem coe_fst_glTwoNegLeviHom (g : glTwoNegBorel) :
    ((glTwoNegLeviHom g).1 : ℚ) = g.1.1 0 0 := (rfl)

@[simp, grind =] theorem coe_snd_glTwoNegLeviHom (g : glTwoNegBorel) :
    ((glTwoNegLeviHom g).2 : ℚ) = g.1.1 1 1 := (rfl)

private def upperUnipWitness : Matrix.GeneralLinearGroup (Fin 2) ℚ where
  val := Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then 1 else 0
  inv := Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else if i = 0 ∧ j = 1 then -1 else 0
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private def weylSwapWitness : Matrix.GeneralLinearGroup (Fin 2) ℚ where
  val := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
  inv := Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else 1
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private def diagTwoOneWitness : Matrix.GeneralLinearGroup (Fin 2) ℚ where
  val := Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 1 else 0
  inv := Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then 2⁻¹ else if i = 1 ∧ j = 1 then 1 else 0
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- The Borel parabolic fiber product `B ×_T B⁻` in `GL₂(ℚ) × GL₂(ℚ)` is nontrivial. -/
instance instNontrivialGLTwoParabolicFiberProduct :
    Nontrivial (parabolicFiberProduct glTwoPosLeviHom glTwoNegLeviHom) := by
  refine ⟨⟨(upperUnipWitness, 1), ⟨by simp [upperUnipWitness], glTwoNegBorel.one_mem, ?_⟩⟩,
    1, fun h ↦ ?_⟩
  · refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · rw [coe_fst_glTwoPosLeviHom, coe_fst_glTwoNegLeviHom]
      change upperUnipWitness.1 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0; simp [upperUnipWitness]
    · rw [coe_snd_glTwoPosLeviHom, coe_snd_glTwoNegLeviHom]
      change upperUnipWitness.1 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℚ) 1 1; simp [upperUnipWitness]
  · have hmat : upperUnipWitness.1 = (1 : Matrix (Fin 2) (Fin 2) ℚ) :=
      congrArg Units.val (congrArg Prod.fst (Subtype.mk.inj h))
    have h01 := congrFun (congrFun hmat 0) 1; simp [upperUnipWitness] at h01

/-- Non-vacuity and separation witness for `parabolicFiberProduct` and `conjAbelianize` on
`Matrix.GeneralLinearGroup (Fin 2) ℚ`: exhibits a pair outside `parabolicFiberProduct` and two
distinct Weyl-coset representatives `g₁ ≠ g₂` with `g₁⁻¹ * g₂ ∈ glTwoPosBorel` and a nontrivial
image under `conjAbelianize`. -/
theorem exists_glTwo_parabolicFiber_and_conjAbelianize_witness :
    (∃ p : Matrix.GeneralLinearGroup (Fin 2) ℚ × Matrix.GeneralLinearGroup (Fin 2) ℚ,
      p ∉ parabolicFiberProduct glTwoPosLeviHom glTwoNegLeviHom) ∧
    (∃ (g₁ g₂ x : Matrix.GeneralLinearGroup (Fin 2) ℚ)
      (hx₁ : x ∈ conjSubgroup g₁ glTwoPosBorel) (hx₂ : x ∈ conjSubgroup g₂ glTwoPosBorel),
      g₁ ≠ g₂ ∧ g₁⁻¹ * g₂ ∈ glTwoPosBorel ∧
      conjAbelianize glTwoPosBorel g₁ ⟨x, hx₁⟩ = conjAbelianize glTwoPosBorel g₂ ⟨x, hx₂⟩ ∧
      conjAbelianize glTwoPosBorel g₁ ⟨x, hx₁⟩ ≠ 1) := by
  refine ⟨⟨(diagTwoOneWitness, 1), fun ⟨hx, hy, hlevi⟩ ↦ ?_⟩, ?_⟩
  · have h00 := congrArg (fun u : ℚˣ × ℚˣ ↦ (u.1 : ℚ)) hlevi
    rw [coe_fst_glTwoPosLeviHom, coe_fst_glTwoNegLeviHom] at h00
    change diagTwoOneWitness.1 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℚ) 0 0 at h00
    simp [diagTwoOneWitness] at h00
  · let g₁ := weylSwapWitness; let g₂ := weylSwapWitness * upperUnipWitness
    let x := g₁ * diagTwoOneWitness * g₁⁻¹
    have heq_coset : g₁⁻¹ * g₂ = upperUnipWitness := by simp [g₁, g₂]
    have hcoset : g₁⁻¹ * g₂ ∈ glTwoPosBorel := by rw [heq_coset]; simp [upperUnipWitness]
    have hx₁ : x ∈ conjSubgroup g₁ glTwoPosBorel := by
      rw [mem_conjSubgroup_iff, show g₁⁻¹ * x * g₁ = diagTwoOneWitness by dsimp [x]; group]
      simp [diagTwoOneWitness]
    have hx₂ : x ∈ conjSubgroup g₂ glTwoPosBorel :=
      (conjSubgroup_eq_of_leftCoset_eq hcoset) ▸ hx₁
    refine ⟨g₁, g₂, x, hx₁, hx₂, fun h ↦ ?_, hcoset,
      conjAbelianize_eq_of_leftCoset_eq hcoset hx₁ hx₂, fun h1 ↦ ?_⟩
    · have hu : upperUnipWitness = 1 := heq_coset ▸ (by rw [← h, inv_mul_cancel])
      have h01 := congrFun (congrFun (congrArg Units.val hu :
        upperUnipWitness.1 = (1 : Matrix (Fin 2) (Fin 2) ℚ)) 0) 1
      simp [upperUnipWitness] at h01
    · have hmap := congrArg (Group.Abelianization.lift glTwoPosLeviHom) h1
      rw [map_one, conjAbelianize_apply, Group.Abelianization.lift_apply_of] at hmap
      have h00 := congrArg (fun u : ℚˣ × ℚˣ ↦ (u.1 : ℚ)) hmap
      rw [coe_fst_glTwoPosLeviHom] at h00; change (g₁⁻¹ * x * g₁).1 0 0 = 1 at h00
      have hval : (g₁⁻¹ * x * g₁).1 0 0 = 2 := by
        rw [show g₁⁻¹ * x * g₁ = diagTwoOneWitness by dsimp [x]; group]; simp [diagTwoOneWitness]
      exact (by norm_num : (2 : ℚ) ≠ 1) (hval ▸ h00)

end GLTwoWitness

section SlTwoWitness

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Negative nilpotent root line `ℚ ∙ f` in `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ`. -/
noncomputable def slTwoNegNil : Submodule ℚ (SpecialLinear.sl (Fin 2) ℚ) :=
  Submodule.span ℚ {TauCeti.slFinTwoBasis ℚ 1}

theorem slTwoNegNil_def : slTwoNegNil = Submodule.span ℚ {TauCeti.slFinTwoBasis ℚ 1} := (rfl)

@[simp, grind =] theorem mem_slTwoNegNil_iff {x : SpecialLinear.sl (Fin 2) ℚ} :
    x ∈ slTwoNegNil ↔ ∃ c : ℚ, c • TauCeti.slFinTwoBasis ℚ 1 = x := Submodule.mem_span_singleton

/-- Diagonal Cartan line `ℚ ∙ h` in `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ`. -/
noncomputable def slTwoCartanSubmodule : Submodule ℚ (SpecialLinear.sl (Fin 2) ℚ) :=
  Submodule.span ℚ {TauCeti.slFinTwoBasis ℚ 2}

theorem slTwoCartanSubmodule_def :
    slTwoCartanSubmodule = Submodule.span ℚ {TauCeti.slFinTwoBasis ℚ 2} := (rfl)

@[simp, grind =] theorem mem_slTwoCartanSubmodule_iff {x : SpecialLinear.sl (Fin 2) ℚ} :
    x ∈ slTwoCartanSubmodule ↔ ∃ c : ℚ, c • TauCeti.slFinTwoBasis ℚ 2 = x :=
  Submodule.mem_span_singleton

/-- Positive nilpotent root line `ℚ ∙ e` in `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ`. -/
noncomputable def slTwoPosNil : Submodule ℚ (SpecialLinear.sl (Fin 2) ℚ) :=
  Submodule.span ℚ {TauCeti.slFinTwoBasis ℚ 0}

theorem slTwoPosNil_def : slTwoPosNil = Submodule.span ℚ {TauCeti.slFinTwoBasis ℚ 0} := (rfl)

@[simp, grind =] theorem mem_slTwoPosNil_iff {x : SpecialLinear.sl (Fin 2) ℚ} :
    x ∈ slTwoPosNil ↔ ∃ c : ℚ, c • TauCeti.slFinTwoBasis ℚ 0 = x := Submodule.mem_span_singleton

/-- Complete triangular decomposition, rank `3`, and split-Killing Lagrangian self-orthogonality
verified on `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ` with `𝔲_neg = ℚ ∙ f`, `𝔩 = ℚ ∙ h`, and
`𝔲_pos = ℚ ∙ e`. -/
theorem slTwo_parabolicFiber_witness :
    slTwoNegNil ⊔ slTwoCartanSubmodule ⊔ slTwoPosNil = ⊤ ∧
    Disjoint slTwoNegNil slTwoCartanSubmodule ∧
    Disjoint (slTwoNegNil ⊔ slTwoCartanSubmodule) slTwoPosNil ∧
    slTwoPosNil ≤ (killingForm ℚ (SpecialLinear.sl (Fin 2) ℚ)).orthogonal slTwoPosNil ∧
    slTwoNegNil ≤ (killingForm ℚ (SpecialLinear.sl (Fin 2) ℚ)).orthogonal slTwoNegNil ∧
    slTwoPosNil ⊔ slTwoNegNil ≤
      (killingForm ℚ (SpecialLinear.sl (Fin 2) ℚ)).orthogonal slTwoCartanSubmodule ∧
    Module.finrank ℚ (lieParabolicFiber slTwoNegNil slTwoCartanSubmodule slTwoPosNil) = 3 ∧
    (killingSplitForm ℚ (SpecialLinear.sl (Fin 2) ℚ)).orthogonal
      (lieParabolicFiber slTwoNegNil slTwoCartanSubmodule slTwoPosNil) =
      lieParabolicFiber slTwoNegNil slTwoCartanSubmodule slTwoPosNil := by
  have hlie_e : ⁅TauCeti.slFinTwoBasis ℚ 2, TauCeti.slFinTwoBasis ℚ 0⁆ =
      (2 : ℚ) • TauCeti.slFinTwoBasis ℚ 0 := TauCeti.lie_slFinTwoBasis_two_zero ℚ
  have hlie_f : ⁅TauCeti.slFinTwoBasis ℚ 2, TauCeti.slFinTwoBasis ℚ 1⁆ =
      (-2 : ℚ) • TauCeti.slFinTwoBasis ℚ 1 := by rw [TauCeti.lie_slFinTwoBasis_two_one, neg_smul]
  have hee := killingForm_self_eq_zero_of_lie_eq_smul hlie_e (by norm_num)
  have hff := killingForm_self_eq_zero_of_lie_eq_smul hlie_f (by norm_num)
  have hhe := killingForm_eq_zero_of_lie_eq_smul hlie_e (by norm_num)
  have hhf := killingForm_eq_zero_of_lie_eq_smul hlie_f (by norm_num)
  have htop : slTwoNegNil ⊔ slTwoCartanSubmodule ⊔ slTwoPosNil = ⊤ := by
    rw [eq_top_iff]; intro x _
    rw [TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle x (zero_ne_one' (Fin 2)),
      ← TauCeti.slFinTwoBasis_zero, ← TauCeti.slFinTwoBasis_one, ← TauCeti.slFinTwoBasis_two,
      show x.val 0 1 • TauCeti.slFinTwoBasis ℚ 0 + x.val 1 0 • TauCeti.slFinTwoBasis ℚ 1 +
        x.val 0 0 • TauCeti.slFinTwoBasis ℚ 2 =
        (x.val 1 0 • TauCeti.slFinTwoBasis ℚ 1 + x.val 0 0 • TauCeti.slFinTwoBasis ℚ 2) +
          x.val 0 1 • TauCeti.slFinTwoBasis ℚ 0 by abel]
    exact Submodule.add_mem_sup
      (Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
        (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  have hdisj₁ : Disjoint slTwoNegNil slTwoCartanSubmodule := by
    rw [disjoint_iff_inf_le]; rintro x ⟨hx₁, hx₂⟩
    obtain ⟨a, rfl⟩ := mem_slTwoNegNil_iff.mp hx₁
    obtain ⟨b, hb⟩ := mem_slTwoCartanSubmodule_iff.mp hx₂
    have hb0 : b = 0 := by
      simpa [SpecialLinear.val_single, SpecialLinear.val_singleSubSingle] using
        congrArg (fun v : SpecialLinear.sl (Fin 2) ℚ ↦ v.val 0 0) hb
    rw [hb0, zero_smul] at hb; exact hb.symm ▸ Submodule.zero_mem _
  have hdisj₂ : Disjoint (slTwoNegNil ⊔ slTwoCartanSubmodule) slTwoPosNil := by
    rw [disjoint_iff_inf_le]; rintro x ⟨hleft, hx₃⟩
    obtain ⟨c, rfl⟩ := mem_slTwoPosNil_iff.mp hx₃
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hleft
    obtain ⟨a, rfl⟩ := mem_slTwoNegNil_iff.mp hu
    obtain ⟨b, rfl⟩ := mem_slTwoCartanSubmodule_iff.mp hv
    have hc0 : c = 0 := by
      simpa [SpecialLinear.val_single, SpecialLinear.val_singleSubSingle] using
        (congrArg (fun w : SpecialLinear.sl (Fin 2) ℚ ↦ w.val 0 1) huv).symm
    rw [hc0, zero_smul]; exact Submodule.zero_mem _
  have hpos : slTwoPosNil ≤
      (killingForm ℚ (SpecialLinear.sl (Fin 2) ℚ)).orthogonal slTwoPosNil := by
    intro y hy x hx; obtain ⟨a, rfl⟩ := mem_slTwoPosNil_iff.mp hy
    obtain ⟨b, rfl⟩ := mem_slTwoPosNil_iff.mp hx
    rw [map_smul, map_smul, LinearMap.smul_apply, hee, smul_zero, smul_zero]
  have hneg : slTwoNegNil ≤
      (killingForm ℚ (SpecialLinear.sl (Fin 2) ℚ)).orthogonal slTwoNegNil := by
    intro y hy x hx; obtain ⟨a, rfl⟩ := mem_slTwoNegNil_iff.mp hy
    obtain ⟨b, rfl⟩ := mem_slTwoNegNil_iff.mp hx
    rw [map_smul, map_smul, LinearMap.smul_apply, hff, smul_zero, smul_zero]
  have hortho : slTwoPosNil ⊔ slTwoNegNil ≤
      (killingForm ℚ (SpecialLinear.sl (Fin 2) ℚ)).orthogonal slTwoCartanSubmodule := by
    intro w hw z hz; obtain ⟨c, rfl⟩ := mem_slTwoCartanSubmodule_iff.mp hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a, rfl⟩ := mem_slTwoPosNil_iff.mp hu; obtain ⟨b, rfl⟩ := mem_slTwoNegNil_iff.mp hv
    rw [map_smul, LinearMap.smul_apply, map_add, map_smul, map_smul, hhe, hhf,
      smul_zero, smul_zero, add_zero, smul_zero]
  have hrank : Module.finrank ℚ
      (lieParabolicFiber slTwoNegNil slTwoCartanSubmodule slTwoPosNil) = 3 := by
    rw [finrank_lieParabolicFiber htop hdisj₁ hdisj₂, TauCeti.finrank_sl]; norm_num
  exact ⟨htop, hdisj₁, hdisj₂, hpos, hneg, hortho, hrank,
    killingSplitOrthogonal_lieParabolicFiber htop hdisj₁ hdisj₂ hpos hneg hortho⟩

/-- The parabolic fiber `𝔭 ×_𝔩 𝔭⁻` of `sl (Fin 2) ℚ` is nontrivial. -/
instance instNontrivialSlTwoLieParabolicFiber :
    Nontrivial (lieParabolicFiber slTwoNegNil slTwoCartanSubmodule slTwoPosNil) := by
  refine ⟨⟨(TauCeti.slFinTwoBasis ℚ 2, TauCeti.slFinTwoBasis ℚ 2),
    ⟨TauCeti.slFinTwoBasis ℚ 2, Submodule.subset_span rfl, 0, slTwoPosNil.zero_mem,
      0, slTwoNegNil.zero_mem, by simp, by simp⟩⟩, 0, fun h ↦ ?_⟩
  have h00 := congrArg (fun z : lieParabolicFiber slTwoNegNil slTwoCartanSubmodule slTwoPosNil ↦
    z.1.1.val 0 0) h
  norm_num [SpecialLinear.val_singleSubSingle] at h00

/-- Non-tautology separation witness: `(h, 0)` does not belong to
`lieParabolicFiber slTwoNegNil slTwoCartanSubmodule slTwoPosNil`. -/
theorem exists_not_mem_slTwo_lieParabolicFiber :
    ∃ p : SpecialLinear.sl (Fin 2) ℚ × SpecialLinear.sl (Fin 2) ℚ,
      p ∉ lieParabolicFiber slTwoNegNil slTwoCartanSubmodule slTwoPosNil := by
  refine ⟨(TauCeti.slFinTwoBasis ℚ 2, 0), fun ⟨l, hl, u, hu, v, hv, hp₁, hp₂⟩ ↦ ?_⟩
  obtain ⟨c, rfl⟩ := mem_slTwoCartanSubmodule_iff.mp hl
  obtain ⟨a, rfl⟩ := mem_slTwoPosNil_iff.mp hu; obtain ⟨b, rfl⟩ := mem_slTwoNegNil_iff.mp hv
  have hc1 : c = 1 := by
    simpa [SpecialLinear.val_single, SpecialLinear.val_singleSubSingle] using
      (congrArg (fun x : SpecialLinear.sl (Fin 2) ℚ ↦ x.val 0 0) hp₁).symm
  have hc0 : c = 0 := by
    simpa [SpecialLinear.val_single, SpecialLinear.val_singleSubSingle] using
      (congrArg (fun x : SpecialLinear.sl (Fin 2) ℚ ↦ x.val 0 0) hp₂).symm
  exact one_ne_zero (hc1.symm.trans hc0)

/-- Basepoint stabilizer orthogonal witness on `LieAlgebra.SpecialLinear.sl (Fin 2) ℚ` with
`𝔩_der = ⊥` and `𝔷_𝔩 = slTwoCartanSubmodule`. -/
theorem slTwo_basepointStabilizer_witness :
    (killingSplitForm ℚ (SpecialLinear.sl (Fin 2) ℚ)).orthogonal
      (lieBasepointStabilizer slTwoNegNil slTwoCartanSubmodule slTwoPosNil
        slTwoCartanSubmodule) =
      (lieParabolicDerived slTwoNegNil slTwoCartanSubmodule slTwoPosNil ⊥).map
        (lieParabolicFiber slTwoNegNil slTwoCartanSubmodule slTwoPosNil).subtype := by
  obtain ⟨htop, hdisj₁, hdisj₂, hpos, hneg, hortho, _, _⟩ := slTwo_parabolicFiber_witness
  exact killingSplitOrthogonal_lieBasepointStabilizer htop hdisj₁ hdisj₂ hpos hneg hortho
    (bot_sup_eq slTwoCartanSubmodule)
    (fun _ hd _ _ ↦ by rw [(Submodule.mem_bot ℚ).mp hd, map_zero, LinearMap.zero_apply])

end SlTwoWitness

end QuasiPoisson.ParabolicFiber
