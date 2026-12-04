module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import TauCeti.RepresentationTheory.Pseudoreflection
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Basic

import PaperLib.AlgebraicGeometry.AbelianModuliSingularLocus.SymmetricSquare.Basic
import PaperLib.AlgebraicGeometry.AbelianModuliSingularLocus.SymmetricSquare.RauchPopp
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Rational Linear and Group Witnesses for Symmetric-Square Pseudoreflections

Explicit low-genus and genus-three rational linear automorphisms and finite group representations
witnessing the sharpness of the genus-two Igusa–Gottschling criterion and the genus-three
Rauch–Popp vanishing theorem:

* **Genus-two planar reflections and quarter-turn**: on `ℚ × ℚ`, the reflections
  `(-x, y)` (`ratPlaneFirstNegEquiv`) and `(y, x)` (`ratPlaneSwapEquiv`) induce pseudoreflections on
  `Sym²_ℚ (ℚ × ℚ)`, whereas the quarter-turn `(-y, x)` (`ratPlaneQuarterTurnEquiv`) acts
  nontrivially without inducing a pseudoreflection.
* **Genus-two group representations**: the Klein four-group (`ratPlaneKleinRepresentation`) and
  dihedral group `D₄` (`ratPlaneDihedralRepresentation`) satisfy `R(Sym² ρ) ⊔ ker(Sym² ρ) = ⊤`,
  whereas the cyclic subgroup `C₄` (`ratPlaneCyclicFourRepresentation`) has trivial `Sym²`
  pseudoreflection subgroup and `R(Sym² ρ) ⊔ ker(Sym² ρ) ≠ ⊤`.
* **Genus-three hyperplane reflection obstruction**: on `Fin 3 → ℚ`, the reflection
  `(-x, y, z)` (`ratSpaceFirstNegEquiv`, `ratSpaceReflRepresentation`) has codimension-`1` fixed
  plane yet induces a codimension-`2` fixed subspace in `Sym²_ℚ (Fin 3 → ℚ)`, so
  `R(Sym² ρ) = ⊥` and `R(Sym² ρ) ⊔ ker(Sym² ρ) ≠ ⊤`.

## Main declarations

In `TauCeti.SymmetricAlgebra`:
* `ratPlaneFirstNegEquiv`, `ratPlaneSwapEquiv`, `ratPlaneQuarterTurnEquiv`,
  `ratSpaceFirstNegEquiv`: explicit rational reflections and quarter-turn linear equivalences.
* `finrank_quotient_fixedSubmodule_ratPlaneReflections_eq_one`,
  `ratPlaneQuarterTurnEquiv_sym2_nontrivial_and_not_pseudoreflection`,
  `ratSpaceFirstNegEquiv_reflection_and_sym2_codim_two`: linear-level `Sym²` witnesses.

In `Representation`:
* `ratPlaneKleinRepresentation`, `ratPlaneDihedralRepresentation`,
  `ratPlaneCyclicFourRepresentation`, `ratSpaceReflRepresentation`: rational finite group
  representations.
* `ratPlane_sym2_klein_dihedral_top_and_cyclicFour_ne_top`,
  `ratSpaceReflRepresentation_sym2_pseudoreflectionSubgroup_eq_bot_and_ne_top`:
  group-level pseudoreflection generation and obstruction witnesses.
-/

public section

namespace TauCeti.SymmetricAlgebra

section RationalWitnesses

/-- The coordinate reflection `(x, y) ↦ (-x, y)` on `ℚ × ℚ`. -/
def ratPlaneFirstNegEquiv : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) :=
  (LinearEquiv.neg ℚ).prodCongr (LinearEquiv.refl ℚ ℚ)

/-- Definitional unfolding of `ratPlaneFirstNegEquiv`. -/
theorem ratPlaneFirstNegEquiv_def :
    ratPlaneFirstNegEquiv = (LinearEquiv.neg ℚ).prodCongr (LinearEquiv.refl ℚ ℚ) := (rfl)

@[simp, grind =]
theorem ratPlaneFirstNegEquiv_apply (p : ℚ × ℚ) : ratPlaneFirstNegEquiv p = (-p.1, p.2) := (rfl)

@[simp, grind =]
theorem ratPlaneFirstNegEquiv_symm : ratPlaneFirstNegEquiv.symm = ratPlaneFirstNegEquiv := by
  ext p <;> simp [ratPlaneFirstNegEquiv]

/-- The diagonal swap reflection `(x, y) ↦ (y, x)` on `ℚ × ℚ`. -/
def ratPlaneSwapEquiv : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) := LinearEquiv.prodComm ℚ ℚ ℚ

/-- Definitional unfolding of `ratPlaneSwapEquiv`. -/
theorem ratPlaneSwapEquiv_def : ratPlaneSwapEquiv = LinearEquiv.prodComm ℚ ℚ ℚ := (rfl)

@[simp, grind =]
theorem ratPlaneSwapEquiv_apply (p : ℚ × ℚ) : ratPlaneSwapEquiv p = (p.2, p.1) := (rfl)

@[simp, grind =]
theorem ratPlaneSwapEquiv_symm : ratPlaneSwapEquiv.symm = ratPlaneSwapEquiv := by
  ext p <;> simp [ratPlaneSwapEquiv]

/-- The quarter-turn rotation `(x, y) ↦ (-y, x)` on `ℚ × ℚ`, equal to the composite of
`ratPlaneSwapEquiv` followed by `ratPlaneFirstNegEquiv`. -/
def ratPlaneQuarterTurnEquiv : (ℚ × ℚ) ≃ₗ[ℚ] (ℚ × ℚ) :=
  ratPlaneSwapEquiv.trans ratPlaneFirstNegEquiv

/-- Definitional unfolding of `ratPlaneQuarterTurnEquiv`. -/
theorem ratPlaneQuarterTurnEquiv_def :
    ratPlaneQuarterTurnEquiv = ratPlaneSwapEquiv.trans ratPlaneFirstNegEquiv := (rfl)

@[simp, grind =]
theorem ratPlaneQuarterTurnEquiv_apply (p : ℚ × ℚ) :
    ratPlaneQuarterTurnEquiv p = (-p.2, p.1) := (rfl)

@[simp, grind =]
theorem ratPlaneQuarterTurnEquiv_symm_apply (p : ℚ × ℚ) :
    ratPlaneQuarterTurnEquiv.symm p = (p.2, -p.1) := by
  apply ratPlaneQuarterTurnEquiv.injective; ext <;> simp

/-- The hyperplane reflection `(x, y, z) ↦ (-x, y, z)` on `Fin 3 → ℚ`. -/
def ratSpaceFirstNegEquiv : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ) where
  toFun v i := if i = 0 then -v 0 else v i
  map_add' u v := by ext i; fin_cases i <;> simp [neg_add_rev, add_comm]
  map_smul' r v := by ext i; fin_cases i <;> simp
  invFun v i := if i = 0 then -v 0 else v i
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

/-- Coordinate formula for `ratSpaceFirstNegEquiv`. -/
theorem ratSpaceFirstNegEquiv_def (v : Fin 3 → ℚ) (i : Fin 3) :
    ratSpaceFirstNegEquiv v i = if i = 0 then -v 0 else v i := (rfl)

@[simp, grind =]
theorem ratSpaceFirstNegEquiv_apply_zero (v : Fin 3 → ℚ) :
    ratSpaceFirstNegEquiv v 0 = -v 0 := (rfl)

@[simp, grind =]
theorem ratSpaceFirstNegEquiv_apply_one (v : Fin 3 → ℚ) :
    ratSpaceFirstNegEquiv v 1 = v 1 := (rfl)

@[simp, grind =]
theorem ratSpaceFirstNegEquiv_apply_two (v : Fin 3 → ℚ) :
    ratSpaceFirstNegEquiv v 2 = v 2 := (rfl)

@[simp, grind =]
theorem ratSpaceFirstNegEquiv_symm : ratSpaceFirstNegEquiv.symm = ratSpaceFirstNegEquiv := by
  ext v i; fin_cases i <;> rfl

/-- On `ℚ × ℚ`, both reflections `ratPlaneFirstNegEquiv` (`(-x, y)`) and `ratPlaneSwapEquiv`
(`(y, x)`) induce pseudoreflections on `Sym²_ℚ (ℚ × ℚ)`. -/
theorem finrank_quotient_fixedSubmodule_ratPlaneReflections_eq_one :
    Module.finrank ℚ
        (homogeneousSubmodule ℚ (ℚ × ℚ) 2 ⧸
          (homogeneousSubmoduleMapₛₗ ratPlaneFirstNegEquiv.toLinearMap 2).fixedSubmodule) = 1 ∧
      Module.finrank ℚ
        (homogeneousSubmodule ℚ (ℚ × ℚ) 2 ⧸
          (homogeneousSubmoduleMapₛₗ ratPlaneSwapEquiv.toLinearMap 2).fixedSubmodule) = 1 := by
  have hdim : Module.finrank ℚ (ℚ × ℚ) = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  rw [finrank_quotient_fixedSubmodule_sym2_eq_one_iff_of_finrank_eq_two
      h2 hdim ratPlaneFirstNegEquiv,
    finrank_quotient_fixedSubmodule_sym2_eq_one_iff_of_finrank_eq_two
      h2 hdim ratPlaneSwapEquiv]
  refine ⟨⟨by ext <;> simp, fun h ↦ ?_, fun h ↦ ?_⟩, ⟨by ext <;> simp, fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have := congrArg Prod.fst (LinearMap.congr_fun h (1, 0)); norm_num at this
  · have := congrArg Prod.snd (LinearMap.congr_fun h (0, 1)); norm_num at this
  · have := congrArg Prod.fst (LinearMap.congr_fun h (1, 0)); norm_num at this
  · have := congrArg Prod.fst (LinearMap.congr_fun h (1, 0)); norm_num at this

/-- On `ℚ × ℚ`, the quarter-turn rotation `ratPlaneQuarterTurnEquiv` (`(-y, x)`) acts
nontrivially on `Sym²_ℚ (ℚ × ℚ)` yet does not induce a pseudoreflection. -/
theorem ratPlaneQuarterTurnEquiv_sym2_nontrivial_and_not_pseudoreflection :
    homogeneousSubmoduleMapₛₗ ratPlaneQuarterTurnEquiv.toLinearMap 2 ≠ LinearMap.id ∧
      Module.finrank ℚ
        (homogeneousSubmodule ℚ (ℚ × ℚ) 2 ⧸
          (homogeneousSubmoduleMapₛₗ ratPlaneQuarterTurnEquiv.toLinearMap 2).fixedSubmodule) ≠
        1 := by
  have hdim : Module.finrank ℚ (ℚ × ℚ) = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [ne_eq, homogeneousSubmoduleMapₛₗ_two_eq_id_iff, not_or]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have := congrArg Prod.fst (LinearMap.congr_fun h (1, 0)); norm_num at this
    · have := congrArg Prod.fst (LinearMap.congr_fun h (1, 0)); norm_num at this
  · rw [ne_eq, finrank_quotient_fixedSubmodule_sym2_eq_one_iff_of_finrank_eq_two
        h2 hdim ratPlaneQuarterTurnEquiv]
    rintro ⟨hinv, -, -⟩
    have := congrArg Prod.fst (LinearMap.congr_fun hinv (1, 0)); norm_num at this

/-- On `Fin 3 → ℚ`, the hyperplane reflection `ratSpaceFirstNegEquiv` (`(-x, y, z)`) fixes a
plane of codimension `1` in `Fin 3 → ℚ`, acts nontrivially on `Sym²_ℚ (Fin 3 → ℚ)`, and fails
to induce a pseudoreflection on `Sym²_ℚ (Fin 3 → ℚ)` (fixing a `4`-dimensional subspace of the
`6`-dimensional space `Sym²_ℚ (Fin 3 → ℚ)`, codimension `2 ≠ 1`). -/
theorem ratSpaceFirstNegEquiv_reflection_and_sym2_codim_two :
    Module.finrank ℚ ((Fin 3 → ℚ) ⧸ ratSpaceFirstNegEquiv.toLinearMap.fixedSubmodule) = 1 ∧
      homogeneousSubmoduleMapₛₗ ratSpaceFirstNegEquiv.toLinearMap 2 ≠ LinearMap.id ∧
      Module.finrank ℚ (homogeneousSubmodule ℚ (Fin 3 → ℚ) 2) = 6 ∧
      Module.finrank ℚ
        (homogeneousSubmoduleMapₛₗ ratSpaceFirstNegEquiv.toLinearMap 2).fixedSubmodule = 4 ∧
      Module.finrank ℚ
        (homogeneousSubmodule ℚ (Fin 3 → ℚ) 2 ⧸
          (homogeneousSubmoduleMapₛₗ ratSpaceFirstNegEquiv.toLinearMap 2).fixedSubmodule) = 2 := by
  have hdim6 : Module.finrank ℚ (homogeneousSubmodule ℚ (Fin 3 → ℚ) 2) = 6 := by
    rw [finrank_homogeneousSubmodule, Module.finrank_fin_fun, Nat.multichoose_eq]; rfl
  have hcodim2 : Module.finrank ℚ (homogeneousSubmodule ℚ (Fin 3 → ℚ) 2 ⧸
      (homogeneousSubmoduleMapₛₗ ratSpaceFirstNegEquiv.toLinearMap 2).fixedSubmodule) = 2 := by
    let T₂ := homogeneousSubmoduleMapₛₗ ratSpaceFirstNegEquiv.toLinearMap 2 - LinearMap.id
    let B := (Pi.basisFun ℚ (Fin 3)).symmetricAlgebraHomogeneous 2
    let idx : Fin 2 → Sym (Fin 3) 2 := ![0 ::ₛ 1 ::ₛ ∅, 0 ::ₛ 2 ::ₛ ∅]
    let sgn (k : Fin 3) : ℚ := if k = 0 then -1 else 1
    have hact (k : Fin 3) : ratSpaceFirstNegEquiv.toLinearMap (Pi.single k 1) =
        sgn k • Pi.single k 1 := by ext l; fin_cases k <;> fin_cases l <;> simp [sgn]
    have hT₂_pair (i j : Fin 3) :
        T₂ (B (i ::ₛ j ::ₛ ∅)) = (sgn i * sgn j - 1) • B (i ::ₛ j ::ₛ ∅) := by
      apply Subtype.ext
      have hB : (B (i ::ₛ j ::ₛ ∅) : _root_.SymmetricAlgebra ℚ (Fin 3 → ℚ)) =
          _root_.SymmetricAlgebra.ι ℚ _ (Pi.single i 1) *
            _root_.SymmetricAlgebra.ι ℚ _ (Pi.single j 1) := by
        rw [Module.Basis.coe_symmetricAlgebraHomogeneous_apply]
        change (Multiset.map _ (i ::ₘ j ::ₘ 0)).prod = _; simp [Pi.basisFun_apply]
      simp [T₂, _root_.SymmetricAlgebra.mapₛₗ_eq_map, hB, hact, smul_smul, mul_comm, sub_smul]
    have hidx : Function.Injective idx := by
      intro a b hab; fin_cases a <;> fin_cases b <;>
        (first | rfl | exact absurd (congrArg ((1 : Fin 3) ∈ ·) hab) (by decide))
    have hrange2 : LinearMap.range T₂ = Submodule.span ℚ (Set.range (B ∘ idx)) := by
      refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
      · rw [LinearMap.range_eq_map, ← B.span_eq, Submodule.map_span, Submodule.span_le]
        rintro _ ⟨_, ⟨⟨m, hm⟩, rfl⟩, rfl⟩
        obtain ⟨i, j, rfl⟩ := Multiset.card_eq_two.mp hm
        rw [show (⟨{i, j}, hm⟩ : Sym (Fin 3) 2) = i ::ₛ j ::ₛ ∅ from Subtype.ext rfl, hT₂_pair]
        fin_cases i <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, SetLike.mem_coe, sgn, ↓reduceIte,
            Fin.reduceEq, mul_neg, mul_one, neg_neg, sub_self, zero_smul, Submodule.zero_mem]
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
        · rw [Sym.cons_swap]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
        · rw [Sym.cons_swap]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
      · rintro _ ⟨k, rfl⟩; refine ⟨(-1 / 2 : ℚ) • B (idx k), ?_⟩
        fin_cases k <;> simp [idx, hT₂_pair, sgn, smul_smul] <;> norm_num
    rw [LinearMap.fixedSubmodule_eq_ker, T₂.quotKerEquivRange.finrank_eq, hrange2,
      finrank_span_eq_card (B.linearIndependent.comp idx hidx), Fintype.card_fin]
  refine ⟨?_, fun h ↦ ?_, hdim6, ?_, hcodim2⟩
  · let p : (Fin 3 → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj 0
    have hker : ratSpaceFirstNegEquiv.toLinearMap.fixedSubmodule = LinearMap.ker p := by
      ext v; refine ⟨fun h ↦ neg_eq_self.mp (by simpa [p] using congrFun h 0), fun hv ↦ ?_⟩
      ext i; fin_cases i <;> simp_all [p]
    rw [((Submodule.quotEquivOfEq _ _ hker).trans (p.quotKerEquivOfSurjective
      fun x ↦ ⟨Pi.single 0 x, by simp [p]⟩)).finrank_eq, Module.finrank_self]
  · rw [LinearMap.fixedSubmodule_eq_top_iff.mpr h, Module.finrank_zero_of_subsingleton] at hcodim2
    omega
  · have := Submodule.finrank_quotient_add_finrank
      (homogeneousSubmoduleMapₛₗ ratSpaceFirstNegEquiv.toLinearMap 2).fixedSubmodule; omega

end RationalWitnesses

end TauCeti.SymmetricAlgebra

namespace Representation

open TauCeti.SymmetricAlgebra

section GroupWitnesses

/-- The Klein four-group `ℤˣ × ℤˣ` acting on `ℚ × ℚ` by independent sign reflections
`(u₁, u₂) • (x, y) = (u₁ • x, u₂ • y)` (generated by `r₁ = (-x, y)` and `-id`). -/
def ratPlaneKleinRepresentation : Representation ℚ (ℤˣ × ℤˣ) (ℚ × ℚ) where
  toFun g :=
    { toFun p := ((g.1 : ℤ) • p.1, (g.2 : ℤ) • p.2)
      map_add' p q := by ext <;> simp [smul_add]
      map_smul' r p := by ext <;> simp <;> ring }
  map_one' := by ext <;> simp
  map_mul' g h := by ext <;> simp [mul_smul]

/-- Coordinate formula for `ratPlaneKleinRepresentation`. -/
@[simp, grind =]
theorem ratPlaneKleinRepresentation_apply (g : ℤˣ × ℤˣ) (p : ℚ × ℚ) :
    ratPlaneKleinRepresentation g p = ((g.1 : ℤ) • p.1, (g.2 : ℤ) • p.2) := (rfl)

/-- The dihedral group `DihedralGroup 4` of order `8` acting on `ℚ × ℚ`, generated by the two
reflections `r₁(x, y) = (-x, y)` (`sr 0`) and `r₂(x, y) = (y, x)` (`sr 1`). -/
def ratPlaneDihedralRepresentation : Representation ℚ (DihedralGroup 4) (ℚ × ℚ) :=
  TauCeti.dihedralHom (M := (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ))
    (s := ratPlaneFirstNegEquiv.toLinearMap)
    (t := ratPlaneSwapEquiv.toLinearMap)
    (by ext <;> simp)
    (by ext <;> simp)
    (by
      have hsq : (ratPlaneFirstNegEquiv.toLinearMap * ratPlaneSwapEquiv.toLinearMap) ^ 2 =
          -LinearMap.id := by rw [sq]; ext <;> simp [Module.End.mul_eq_comp]
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq, sq]
      ext <;> simp [Module.End.mul_eq_comp])

/-- The reflection generator `sr 0` of `DihedralGroup 4` acts via `ratPlaneFirstNegEquiv`. -/
@[simp]
theorem ratPlaneDihedralRepresentation_sr_zero :
    ratPlaneDihedralRepresentation (.sr 0) = ratPlaneFirstNegEquiv.toLinearMap := by
  ext <;> simp [ratPlaneDihedralRepresentation]

/-- The reflection generator `sr 1` of `DihedralGroup 4` acts via `ratPlaneSwapEquiv`. -/
@[simp]
theorem ratPlaneDihedralRepresentation_sr_one :
    ratPlaneDihedralRepresentation (.sr 1) = ratPlaneSwapEquiv.toLinearMap := by
  have hc : (ZMod.cast (1 : ZMod 4) : ℤ) = 1 := by decide
  simp only [ratPlaneDihedralRepresentation, TauCeti.dihedralHom_sr_units, hc, zpow_one,
    Units.val_mul, ← mul_assoc]
  ext <;> simp [Module.End.mul_eq_comp]

/-- The rotation generator `r 1` of `DihedralGroup 4` acts via `ratPlaneQuarterTurnEquiv`. -/
@[simp]
theorem ratPlaneDihedralRepresentation_r_one :
    ratPlaneDihedralRepresentation (.r 1) = ratPlaneQuarterTurnEquiv.toLinearMap := by
  have hc : (ZMod.cast (1 : ZMod 4) : ℤ) = 1 := by decide
  simp only [ratPlaneDihedralRepresentation, TauCeti.dihedralHom_r_units, hc, zpow_one,
    Units.val_mul]
  ext <;> simp [Module.End.mul_eq_comp]

/-- The cyclic subgroup `C₄` of order `4` acting on `ℚ × ℚ` via the quarter-turn rotation
`J(x, y) = (-y, x)` (`Multiplicative (ZMod 4)`). -/
def ratPlaneCyclicFourRepresentation : Representation ℚ (Multiplicative (ZMod 4)) (ℚ × ℚ) :=
  ratPlaneDihedralRepresentation.comp
    { toFun c := DihedralGroup.r (Multiplicative.toAdd c)
      map_one' := by simp [DihedralGroup.r_zero]
      map_mul' a b := by simp [DihedralGroup.r_mul_r] }

/-- Definitional unfolding of `ratPlaneCyclicFourRepresentation` via `DihedralGroup 4`. -/
theorem ratPlaneCyclicFourRepresentation_def (c : Multiplicative (ZMod 4)) :
    ratPlaneCyclicFourRepresentation c =
      ratPlaneDihedralRepresentation (DihedralGroup.r (Multiplicative.toAdd c)) := (rfl)

@[simp]
theorem ratPlaneCyclicFourRepresentation_ofAdd_one :
    ratPlaneCyclicFourRepresentation (Multiplicative.ofAdd 1) =
      ratPlaneQuarterTurnEquiv.toLinearMap := by
  rw [ratPlaneCyclicFourRepresentation_def, toAdd_ofAdd, ratPlaneDihedralRepresentation_r_one]

/-- The order-`2` group `ℤˣ` acting on `Fin 3 → ℚ` via the hyperplane reflection
`σ(x, y, z) = (-x, y, z)`. -/
def ratSpaceReflRepresentation : Representation ℚ ℤˣ (Fin 3 → ℚ) where
  toFun u :=
    { toFun v i := if i = 0 then (u : ℤ) • v 0 else v i
      map_add' v w := by ext i; fin_cases i <;> simp [smul_add]
      map_smul' r v := by ext i; fin_cases i <;> simp; ring }
  map_one' := by ext v i; fin_cases i <;> simp
  map_mul' u₁ u₂ := by ext v i; fin_cases i <;> simp [mul_smul]

/-- Coordinate formula for `ratSpaceReflRepresentation`. -/
theorem ratSpaceReflRepresentation_def (u : ℤˣ) (v : Fin 3 → ℚ) (i : Fin 3) :
    ratSpaceReflRepresentation u v i = if i = 0 then (u : ℤ) • v 0 else v i := (rfl)

@[simp]
theorem ratSpaceReflRepresentation_neg_one :
    ratSpaceReflRepresentation (-1) = ratSpaceFirstNegEquiv.toLinearMap := by
  ext v i; fin_cases i <;> simp [ratSpaceReflRepresentation_def]

/-- **Genus-two Klein four and dihedral `D₄` smoothness vs. cyclic `C₄` rotation obstruction.**
On `ℚ × ℚ`, both `ratPlaneKleinRepresentation` (`⟨r₁, -id⟩`) and `ratPlaneDihedralRepresentation`
(`D₄ = ⟨r₁, r₂⟩`) satisfy `R(Sym² ρ) ⊔ ker(Sym² ρ) = ⊤`, whereas `ratPlaneCyclicFourRepresentation`
(`C₄ = ⟨r₁ r₂⟩`) has trivial `Sym²` pseudoreflection subgroup and `R(Sym² ρ) ⊔ ker(Sym² ρ) ≠ ⊤`. -/
theorem ratPlane_sym2_klein_dihedral_top_and_cyclicFour_ne_top :
    (symmetricAlgebraHomogeneous ratPlaneKleinRepresentation 2).pseudoreflectionSubgroup ⊔
        (symmetricAlgebraHomogeneous ratPlaneKleinRepresentation 2).ker = ⊤ ∧
      (symmetricAlgebraHomogeneous ratPlaneDihedralRepresentation 2).pseudoreflectionSubgroup ⊔
        (symmetricAlgebraHomogeneous ratPlaneDihedralRepresentation 2).ker = ⊤ ∧
      (symmetricAlgebraHomogeneous ratPlaneCyclicFourRepresentation 2).pseudoreflectionSubgroup =
        ⊥ ∧
      (symmetricAlgebraHomogeneous ratPlaneCyclicFourRepresentation 2).pseudoreflectionSubgroup ⊔
        (symmetricAlgebraHomogeneous ratPlaneCyclicFourRepresentation 2).ker ≠ ⊤ := by
  have hdim : Module.finrank ℚ (ℚ × ℚ) = 2 := by rw [Module.finrank_prod, Module.finrank_self]
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have h_r1_r2 := finrank_quotient_fixedSubmodule_ratPlaneReflections_eq_one
  have hbot :
      (symmetricAlgebraHomogeneous ratPlaneCyclicFourRepresentation 2).pseudoreflectionSubgroup =
        ⊥ := by
    rw [pseudoreflectionSubgroup_symmetricAlgebraHomogeneous_two_eq_of_finrank_eq_two _ h2 hdim,
      eq_bot_iff, Subgroup.closure_le]
    have hc_all : ∀ x : Multiplicative (ZMod 4),
        x = 1 ∨ x = Multiplicative.ofAdd 1 ∨ x = Multiplicative.ofAdd 2 ∨
          x = Multiplicative.ofAdd 3 := by decide
    intro c ⟨hinv, hne1, hnen1⟩
    have h2_val : ratPlaneCyclicFourRepresentation (Multiplicative.ofAdd 2) = -LinearMap.id := by
      have h2_eq : Multiplicative.ofAdd (2 : ZMod 4) =
          Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 := by decide
      rw [h2_eq, map_mul, ratPlaneCyclicFourRepresentation_ofAdd_one]
      ext <;> simp [Module.End.mul_eq_comp]
    rcases hc_all c with rfl | rfl | rfl | rfl
    · exact (hne1 ratPlaneCyclicFourRepresentation.map_one).elim
    · rw [ratPlaneCyclicFourRepresentation_ofAdd_one] at hinv
      have := congrArg Prod.fst (LinearMap.congr_fun hinv (1, 0))
      norm_num at this
    · exact (hnen1 h2_val).elim
    · rw [← Module.End.mul_eq_comp, ← map_mul] at hinv
      have h33 : Multiplicative.ofAdd (3 : ZMod 4) * Multiplicative.ofAdd 3 =
          Multiplicative.ofAdd 2 := by decide
      rw [h33, h2_val] at hinv
      have := congrArg Prod.fst (LinearMap.congr_fun hinv (1, 0))
      norm_num at this
  refine ⟨?_, ?_, hbot, ?_⟩
  · rw [eq_top_iff]
    have hr1_mem : ((-1, 1) : ℤˣ × ℤˣ) ∈
        (symmetricAlgebraHomogeneous ratPlaneKleinRepresentation 2).pseudoreflectionSubgroup := by
      apply mem_pseudoreflectionSubgroup_of_finrank_quotient_eq_one
      have h_r1 : ratPlaneKleinRepresentation (-1, 1) = ratPlaneFirstNegEquiv.toLinearMap := by
        ext <;> simp
      rw [symmetricAlgebraHomogeneous_apply, h_r1]; exact h_r1_r2.1
    have hn1_mem : ((-1, -1) : ℤˣ × ℤˣ) ∈
        (symmetricAlgebraHomogeneous ratPlaneKleinRepresentation 2).ker :=
      (mem_ker_symmetricAlgebraHomogeneous_two_iff _).mpr (Or.inr (by ext <;> simp))
    rintro ⟨u₁, u₂⟩ _
    rcases Int.units_eq_one_or u₁ with rfl | rfl <;>
      rcases Int.units_eq_one_or u₂ with rfl | rfl
    · exact one_mem _
    · exact (show (1, -1) = ((-1, -1) : ℤˣ × ℤˣ) * (-1, 1) by decide) ▸
        mul_mem (Subgroup.mem_sup_right hn1_mem) (Subgroup.mem_sup_left hr1_mem)
    · exact Subgroup.mem_sup_left hr1_mem
    · exact Subgroup.mem_sup_right hn1_mem
  · rw [eq_top_iff]
    intro g _
    let P :=
      (symmetricAlgebraHomogeneous ratPlaneDihedralRepresentation 2).pseudoreflectionSubgroup
    refine Subgroup.mem_sup_left (S := P) ?_
    have hsr0 : DihedralGroup.sr (0 : ZMod 4) ∈ P :=
      mem_pseudoreflectionSubgroup_of_finrank_quotient_eq_one _
        (by rw [symmetricAlgebraHomogeneous_apply, ratPlaneDihedralRepresentation_sr_zero]
            exact h_r1_r2.1)
    have hsr1 : DihedralGroup.sr (1 : ZMod 4) ∈ P :=
      mem_pseudoreflectionSubgroup_of_finrank_quotient_eq_one _
        (by rw [symmetricAlgebraHomogeneous_apply, ratPlaneDihedralRepresentation_sr_one]
            exact h_r1_r2.2)
    have hr1 : DihedralGroup.r (1 : ZMod 4) ∈ P :=
      (show DihedralGroup.r (1 : ZMod 4) = .sr 0 * .sr 1 by decide) ▸ mul_mem hsr0 hsr1
    rcases g with i | i <;> fin_cases i
    · exact one_mem P
    · exact hr1
    · exact (show DihedralGroup.r (2 : ZMod 4) = .r 1 * .r 1 by decide) ▸ mul_mem hr1 hr1
    · exact (show DihedralGroup.r (3 : ZMod 4) = (.r 1)⁻¹ by decide) ▸ inv_mem hr1
    · exact hsr0
    · exact hsr1
    · exact (show DihedralGroup.sr (2 : ZMod 4) = .sr 1 * .r 1 by decide) ▸ mul_mem hsr1 hr1
    · exact (show DihedralGroup.sr (3 : ZMod 4) = .sr 0 * (.r 1)⁻¹ by decide) ▸
        mul_mem hsr0 (inv_mem hr1)
  · intro htop
    rw [hbot, bot_sup_eq] at htop
    have hmem : Multiplicative.ofAdd (1 : ZMod 4) ∈
        (symmetricAlgebraHomogeneous ratPlaneCyclicFourRepresentation 2).ker :=
      htop.symm ▸ Subgroup.mem_top _
    rw [MonoidHom.mem_ker, Module.End.one_eq_id, symmetricAlgebraHomogeneous_apply,
      ratPlaneCyclicFourRepresentation_ofAdd_one] at hmem
    exact ratPlaneQuarterTurnEquiv_sym2_nontrivial_and_not_pseudoreflection.1 hmem

/-- **Genus-three hyperplane reflection obstruction.** For `ratSpaceReflRepresentation` (`ℤˣ`
acting on `Fin 3 → ℚ` by `(-x, y, z)`), `-1` acts as a reflection on `Fin 3 → ℚ`, yet
`R(Sym² ρ) = ⊥` and `R(Sym² ρ) ⊔ ker(Sym² ρ) ≠ ⊤`. -/
theorem ratSpaceReflRepresentation_sym2_pseudoreflectionSubgroup_eq_bot_and_ne_top :
    (symmetricAlgebraHomogeneous ratSpaceReflRepresentation 2).pseudoreflectionSubgroup = ⊥ ∧
      (symmetricAlgebraHomogeneous ratSpaceReflRepresentation 2).pseudoreflectionSubgroup ⊔
        (symmetricAlgebraHomogeneous ratSpaceReflRepresentation 2).ker ≠ ⊤ := by
  have hdim3 : 3 ≤ Module.finrank ℚ (Fin 3 → ℚ) := by rw [Module.finrank_fin_fun]
  refine ⟨pseudoreflectionSubgroup_sym2_eq_bot_of_three_le_finrank _ hdim3, ?_⟩
  rw [ne_eq, pseudoreflectionSubgroup_sup_ker_sym2_eq_top_iff_of_three_le_finrank _ hdim3]
  intro hall
  have h := hall (-1)
  rw [ratSpaceReflRepresentation_neg_one, ← homogeneousSubmoduleMapₛₗ_two_eq_id_iff] at h
  exact ratSpaceFirstNegEquiv_reflection_and_sym2_codim_two.2.1 h

end GroupWitnesses

end Representation
