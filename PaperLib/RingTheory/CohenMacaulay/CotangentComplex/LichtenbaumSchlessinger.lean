module

public import TauCeti.Algebra.Homology.ModuleCat.LengthTwo
public import TauCeti.RingTheory.KoszulComplex.Basic

import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Lichtenbaum–Schlessinger Truncated Cotangent Complexes

For a surjective `R`-algebra presentation `0 → I → P → B → 0` (`P : Algebra.Extension R B`) and
`j : F →ₗ[P.Ring] P.ker`, this module constructs the Lichtenbaum–Schlessinger complex `T_•(P, F, j)`
and proves its `H₀, H₁, H₂` identifications, lift homotopies, and projective `H₂` invariance.

## Main declarations

- `PaperLib.Algebra.Extension.syzygySubmodule`, `PaperLib.Algebra.Extension.koszulSyzygyMap`,
  `PaperLib.Algebra.Extension.koszulSyzygySubmodule`: first syzygies `U(j) = ker j`, degree-two
  Koszul differential `κ_j : ⋀[P.Ring]^2 F →ₗ[P.Ring] F`, and Koszul syzygy submodule
  `U₀(j) = im(κ_j)`.
- `PaperLib.Algebra.Extension.ReducedSyzygy`,
  `PaperLib.Algebra.Extension.reducedSyzygyEquivQuotient`,
  `PaperLib.Algebra.Extension.syzygyQuotKoszulEquivKoszulHomologyOne`,
  `PaperLib.Algebra.Extension.reducedSyzygyEquivKoszulHomologyOne`: reduced syzygy quotient `Ū(j)`
  with its `B`-module structure and `P.Ring`-linear identification `Ū(j) ≃ₗ[P.Ring] H₁(K_•(j°))`.
- `PaperLib.Algebra.Extension.lsDiffTwo`, `PaperLib.Algebra.Extension.lsToCotangent`,
  `PaperLib.Algebra.Extension.lsDiffOne`,
  `PaperLib.Algebra.Extension.lichtenbaumSchlessingerComplex`: differentials `∂₂`, `∂₁`, conormal
  map `j̄`, and three-term chain complex `T_•(P, F, j)` in `ChainComplex (ModuleCat B) ℕ`.
- `PaperLib.Algebra.Extension.lsToCotangent_surjective`,
  `PaperLib.Algebra.Extension.exact_lsDiffTwo_lsToCotangent`,
  `PaperLib.Algebra.Extension.lichtenbaumSchlessingerHomologyZeroEquiv`,
  `PaperLib.Algebra.Extension.lichtenbaumSchlessingerHomologyOneEquiv`,
  `PaperLib.Algebra.Extension.lichtenbaumSchlessingerHomologyOneEquivOfFormallySmooth`,
  `PaperLib.Algebra.Extension.lichtenbaumSchlessingerHomologyTwoEquiv`: conormal exactness and
  `H₀, H₁, H₂`.
- `PaperLib.Algebra.Extension.reducedSyzygyMap`, `PaperLib.Algebra.Extension.lsHomotopyComponent`,
  `PaperLib.Algebra.Extension.kerLsDiffTwoMap`, `PaperLib.Algebra.Extension.kerLsDiffTwoEquiv`,
  `PaperLib.Algebra.Extension.lichtenbaumSchlessingerMap`,
  `PaperLib.Algebra.Extension.lichtenbaumSchlessingerHomotopy`,
  `PaperLib.Algebra.Extension.lichtenbaumSchlessingerHomotopyEquiv`,
  `PaperLib.Algebra.Extension.lichtenbaumSchlessingerHomologyTwoCongr`: lift homotopy and `H₂`
  invariance.

## References

- S. Lichtenbaum, M. Schlessinger, *The Cotangent Complex of a Morphism*, Trans. Amer. Math. Soc.
  128 (1967), 41–70, DOI: `10.1090/s0002-9947-1967-0209339-1`.
- L. Illusie, *Complexe Cotangent et Déformations I*, Lecture Notes in Mathematics 239, Springer,
  1971, DOI: `10.1007/bfb0059052`.
- M. André, *Homologie des algèbres commutatives*, Grundlehren der mathematischen Wissenschaften
  206, Springer, 1974, DOI: `10.1007/978-3-642-51449-4`.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  DOI: `10.1017/cbo9781139644136`.
-/

public noncomputable section

open CategoryTheory KaehlerDifferential Limits MonoidalCategory TensorProduct
open scoped Pointwise

namespace PaperLib.Algebra.Extension

open _root_.Algebra.Extension

/-! ### 1. Relation presentations, Koszul syzygies, and the Lichtenbaum–Schlessinger complex -/

section Definitions

universe w u v w'
variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
variable (P : _root_.Algebra.Extension.{w} R B)
variable {F : Type w'} [AddCommGroup F] [Module P.Ring F] (j : F →ₗ[P.Ring] P.ker)

/-- The submodule `U(j) = ker(j : F → I)` of first syzygies of `j : F →ₗ[P.Ring] P.ker`. -/
def syzygySubmodule : Submodule P.Ring F := LinearMap.ker j

/-- Definitional equation for `syzygySubmodule P j` as `LinearMap.ker j`. -/
theorem syzygySubmodule_def : syzygySubmodule P j = LinearMap.ker j := by rfl

/-- Membership characterization for `syzygySubmodule P j`: `x ∈ U(j)` iff `j x = 0`. -/
@[simp, grind =]
theorem mem_syzygySubmodule_iff (x : F) : x ∈ syzygySubmodule P j ↔ j x = 0 := Iff.rfl

/-- Every first syzygy `x ∈ syzygySubmodule P j` satisfies `(j x : P.Ring) = 0`. -/
@[simp]
theorem j_coe_eq_zero_of_mem_syzygySubmodule {x : F} (hx : x ∈ syzygySubmodule P j) :
    (j x : P.Ring) = 0 := by
  rw [(mem_syzygySubmodule_iff P j x).mp hx, ZeroMemClass.coe_zero]

/-- The degree-two Koszul differential `κ_j : ⋀[P.Ring]^2 F →ₗ[P.Ring] F` associated to
`j° = ι_I ∘ j : F →ₗ[P.Ring] P.Ring`, sending `x ∧ y ↦ (j x : P.Ring) • y - (j y : P.Ring) • x`. -/
def koszulSyzygyMap : ⋀[P.Ring]^2 F →ₗ[P.Ring] F :=
  (exteriorPower.oneEquiv P.Ring F).toLinearMap ∘ₗ
    TauCeti.koszulDifferential (P.ker.subtype ∘ₗ j) 1

/-- Definitional equation for `koszulSyzygyMap P j` via the degree-one Koszul differential. -/
theorem koszulSyzygyMap_def :
    koszulSyzygyMap P j = (exteriorPower.oneEquiv P.Ring F).toLinearMap ∘ₗ
      TauCeti.koszulDifferential (P.ker.subtype ∘ₗ j) 1 := by rfl

/-- Evaluation of `koszulSyzygyMap P j` on a decomposable wedge `v 0 ∧ v 1`. -/
@[simp, grind =]
theorem koszulSyzygyMap_ιMulti (v : Fin 2 → F) :
    koszulSyzygyMap P j (exteriorPower.ιMulti P.Ring 2 v) =
      (j (v 0) : P.Ring) • v 1 - (j (v 1) : P.Ring) • v 0 := by simp [koszulSyzygyMap]

/-- The Koszul syzygy submodule `U₀(j) = im(κ_j) ⊆ F` generated by `(j x) • y - (j y) • x`. -/
def koszulSyzygySubmodule : Submodule P.Ring F := LinearMap.range (koszulSyzygyMap P j)

/-- Definitional equation for `koszulSyzygySubmodule P j` as the range of `koszulSyzygyMap P j`. -/
theorem koszulSyzygySubmodule_def :
    koszulSyzygySubmodule P j = LinearMap.range (koszulSyzygyMap P j) := by rfl

/-- Membership in `koszulSyzygySubmodule P j` as the image of `koszulSyzygyMap P j`. -/
@[grind =]
theorem mem_koszulSyzygySubmodule_iff (u : F) :
    u ∈ koszulSyzygySubmodule P j ↔ ∃ z : ⋀[P.Ring]^2 F, koszulSyzygyMap P j z = u := Iff.rfl

/-- Every pairwise Koszul relation `(j x) • y - (j y) • x` lies in `koszulSyzygySubmodule P j`. -/
theorem koszulSyzygyMap_ιMulti_mem (x y : F) :
    (j x : P.Ring) • y - (j y : P.Ring) • x ∈ koszulSyzygySubmodule P j :=
  ⟨exteriorPower.ιMulti P.Ring 2 ![x, y], by simp⟩

/-- Every Koszul relation `(j x) • y - (j y) • x` lies in `U(j) = ker j`. -/
theorem koszulSyzygySubmodule_le_syzygySubmodule :
    koszulSyzygySubmodule P j ≤ syzygySubmodule P j := by
  rintro _ ⟨z, rfl⟩
  rw [mem_syzygySubmodule_iff]; apply Subtype.ext
  change (P.ker.subtype ∘ₗ j) (exteriorPower.oneEquiv P.Ring F
    (TauCeti.koszulDifferential (P.ker.subtype ∘ₗ j) 1 z)) = 0
  rw [← TauCeti.zeroEquiv_koszulDifferential_zero,
    TauCeti.koszulDifferential_koszulDifferential, map_zero]

/-- Every Koszul syzygy has coefficients in `P.ker`, hence lies in `P.ker • ⊤`. -/
theorem koszulSyzygySubmodule_le_ker_smul_top :
    koszulSyzygySubmodule P j ≤ (P.ker • ⊤ : Submodule P.Ring F) := by
  rw [koszulSyzygySubmodule_def, LinearMap.range_le_iff_comap, ← top_le_iff,
    ← exteriorPower.ιMulti_span P.Ring 2 F, Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, koszulSyzygyMap_ιMulti]
  exact sub_mem (Submodule.smul_mem_smul (j (v 0)).2 Submodule.mem_top)
    (Submodule.smul_mem_smul (j (v 1)).2 Submodule.mem_top)

/-- When `j` is surjective, `I • U(j) ⊆ U₀(j)`: for `a = j x ∈ P.ker` and `u ∈ ker j`,
`a • u = (j x) • u - (j u) • x = κ_j(x ∧ u)`. -/
theorem smul_mem_koszulSyzygySubmodule_of_mem_ker (hj : Function.Surjective j)
    {a : P.Ring} (ha : a ∈ P.ker) {u : F} (hu : u ∈ syzygySubmodule P j) :
    a • u ∈ koszulSyzygySubmodule P j := by
  obtain ⟨x, hx⟩ := hj ⟨a, ha⟩
  have hxu := koszulSyzygyMap_ιMulti_mem P j x u
  rwa [show (j x : P.Ring) = a from congrArg Subtype.val hx,
    j_coe_eq_zero_of_mem_syzygySubmodule P j hu, zero_smul, sub_zero] at hxu

/-- For a surjective relation presentation `j`, `P.ker • U(j) ≤ U₀(j)`. -/
theorem ker_smul_syzygySubmodule_le_koszulSyzygySubmodule (hj : Function.Surjective j) :
    P.ker • syzygySubmodule P j ≤ koszulSyzygySubmodule P j :=
  Submodule.smul_le.mpr fun _ ha _ hu ↦ smul_mem_koszulSyzygySubmodule_of_mem_ker P j hj ha hu

/-- Denominator submodule of `U(j)` killed by `P.ker`, equal to `U₀(j)` when `j` is surjective. -/
def reducedSyzygyRel : Submodule P.Ring (syzygySubmodule P j) :=
  (koszulSyzygySubmodule P j ⊔ P.ker • syzygySubmodule P j).comap (syzygySubmodule P j).subtype

/-- When `j` is surjective, `reducedSyzygyRel P j` is the preimage of `U₀(j)` in `U(j)`. -/
theorem reducedSyzygyRel_eq_comap_of_surjective (hj : Function.Surjective j) :
    reducedSyzygyRel P j =
      Submodule.comap (syzygySubmodule P j).subtype (koszulSyzygySubmodule P j) := by
  rw [reducedSyzygyRel, sup_eq_left.mpr (ker_smul_syzygySubmodule_le_koszulSyzygySubmodule P j hj)]

/-- The reduced syzygy quotient `Ū(j)`, carrying an unconditional `B`-module structure compatible
with `P.Ring` and canonically equal to `U(j) / U₀(j)` whenever `Function.Surjective j`. -/
def ReducedSyzygy : Type w' := syzygySubmodule P j ⧸ reducedSyzygyRel P j

/-- Additive group structure on `ReducedSyzygy P j`. -/
instance : AddCommGroup (ReducedSyzygy P j) :=
  inferInstanceAs (AddCommGroup (syzygySubmodule P j ⧸ reducedSyzygyRel P j))

/-- Canonical `P.Ring`-module structure on `ReducedSyzygy P j`. -/
instance : Module P.Ring (ReducedSyzygy P j) :=
  inferInstanceAs (Module P.Ring (syzygySubmodule P j ⧸ reducedSyzygyRel P j))

/-- The quotient projection `U(j) →ₗ[P.Ring] ReducedSyzygy P j`. -/
def ReducedSyzygy.mk : syzygySubmodule P j →ₗ[P.Ring] ReducedSyzygy P j :=
  (reducedSyzygyRel P j).mkQ

/-- Surjectivity of `ReducedSyzygy.mk P j`. -/
theorem ReducedSyzygy.mk_surjective : Function.Surjective (ReducedSyzygy.mk P j) := by
  exact Submodule.mkQ_surjective (reducedSyzygyRel P j)

/-- Unconditional kernel criterion for `ReducedSyzygy.mk P j`. -/
theorem ReducedSyzygy.mk_eq_zero_iff_unconditional (u : syzygySubmodule P j) :
    ReducedSyzygy.mk P j u = 0 ↔ u.1 ∈ koszulSyzygySubmodule P j ⊔ P.ker • syzygySubmodule P j := by
  exact Submodule.Quotient.mk_eq_zero (reducedSyzygyRel P j)

/-- When `j` is surjective, `ReducedSyzygy.mk P j u = 0` iff `u.1 ∈ koszulSyzygySubmodule P j`. -/
@[simp, grind =]
theorem ReducedSyzygy.mk_eq_zero_iff (hj : Function.Surjective j) (u : syzygySubmodule P j) :
    ReducedSyzygy.mk P j u = 0 ↔ u.1 ∈ koszulSyzygySubmodule P j := by
  rw [mk_eq_zero_iff_unconditional,
    sup_eq_left.mpr (ker_smul_syzygySubmodule_le_koszulSyzygySubmodule P j hj)]

/-- Every element of `P.ker` annihilates `ReducedSyzygy P j`. -/
theorem ReducedSyzygy.smul_eq_zero_of_mem_ker {a : P.Ring} (ha : a ∈ P.ker)
    (z : ReducedSyzygy P j) : a • z = 0 := by
  obtain ⟨u, rfl⟩ := ReducedSyzygy.mk_surjective P j z
  rw [← map_smul, mk_eq_zero_iff_unconditional]
  exact Submodule.mem_sup_right (Submodule.smul_mem_smul ha u.2)

private theorem reducedSyzygy_smul_eq_of_algebraMap_eq {r₁ r₂ : P.Ring}
    (h : algebraMap P.Ring B r₁ = algebraMap P.Ring B r₂) (z : ReducedSyzygy P j) :
    r₁ • z = r₂ • z := by
  rw [← sub_eq_zero, ← sub_smul]
  exact ReducedSyzygy.smul_eq_zero_of_mem_ker P j (by simp [RingHom.mem_ker, h]) z

/-- Canonical `B`-module structure on `ReducedSyzygy P j` via `P.σ : B → P.Ring`. -/
instance : Module B (ReducedSyzygy P j) where
  smul b z := (P.σ b : P.Ring) • z
  one_smul z := by
    exact (reducedSyzygy_smul_eq_of_algebraMap_eq P j (by simp) z).trans (one_smul _ z)
  mul_smul b₁ b₂ z := by
    exact (reducedSyzygy_smul_eq_of_algebraMap_eq P j (by simp) z).trans (mul_smul _ _ z)
  smul_zero b := by exact smul_zero (P.σ b : P.Ring)
  smul_add b x y := by exact smul_add (P.σ b : P.Ring) x y
  add_smul b₁ b₂ z := by
    exact (reducedSyzygy_smul_eq_of_algebraMap_eq P j (by simp) z).trans (add_smul _ _ z)
  zero_smul z := by exact ReducedSyzygy.smul_eq_zero_of_mem_ker P j (by simp [RingHom.mem_ker]) z

/-- Definitional formula for the `B`-scalar action on `ReducedSyzygy P j` via `P.σ`. -/
@[grind =]
theorem ReducedSyzygy.b_smul_def (b : B) (z : ReducedSyzygy P j) :
    b • z = (P.σ b : P.Ring) • z := by rfl

/-- Scalar tower compatibility between `P.Ring` and `B` on `ReducedSyzygy P j`. -/
instance : IsScalarTower P.Ring B (ReducedSyzygy P j) where
  smul_assoc r b z := by
    exact (reducedSyzygy_smul_eq_of_algebraMap_eq P j (by simp [Algebra.smul_def]) z).trans
      (mul_smul r (P.σ b) z)

/-- When `j` is surjective, `ReducedSyzygy P j` is canonically `P.Ring`-linearly isomorphic to
`U(j) ⧸ U₀(j)`. -/
def reducedSyzygyEquivQuotient (hj : Function.Surjective j) :
    ReducedSyzygy P j ≃ₗ[P.Ring]
      syzygySubmodule P j ⧸
        Submodule.comap (syzygySubmodule P j).subtype (koszulSyzygySubmodule P j) :=
  Submodule.quotEquivOfEq _ _ (reducedSyzygyRel_eq_comap_of_surjective P j hj)

/-- Action of `reducedSyzygyEquivQuotient P j hj` on `ReducedSyzygy.mk P j u`. -/
@[simp, grind =]
theorem reducedSyzygyEquivQuotient_mk (hj : Function.Surjective j) (u : syzygySubmodule P j) :
    reducedSyzygyEquivQuotient P j hj (ReducedSyzygy.mk P j u) = Submodule.Quotient.mk u := by rfl

/-- Action of `(reducedSyzygyEquivQuotient P j hj).symm` on `Submodule.Quotient.mk u`. -/
@[simp, grind =]
theorem reducedSyzygyEquivQuotient_symm_mk (hj : Function.Surjective j)
    (u : syzygySubmodule P j) :
    (reducedSyzygyEquivQuotient P j hj).symm (Submodule.Quotient.mk u) =
      ReducedSyzygy.mk P j u := by rfl

private def syzygyToKoszulHomologyOne :
    syzygySubmodule P j →ₗ[P.Ring] (TauCeti.koszulComplex (P.ker.subtype ∘ₗ j)).homology 1 :=
  (TauCeti.koszulComplex (P.ker.subtype ∘ₗ j)).moduleCatHomologyClass (m := 0) (by simp)
    ((exteriorPower.oneEquiv P.Ring F).symm.toLinearMap ∘ₗ (syzygySubmodule P j).subtype) fun u ↦ by
      change ((TauCeti.koszulComplex (P.ker.subtype ∘ₗ j)).d (0 + 1) 0).hom
        ((exteriorPower.oneEquiv P.Ring F).symm u.1) = (0 : ⋀[P.Ring]^0 F)
      rw [TauCeti.koszulComplex_d_apply, TauCeti.koszulDifferential_zero_oneEquiv_symm,
        LinearMap.comp_apply, u.2, map_zero, zero_smul]

private theorem syzygyToKoszulHomologyOne_surjective :
    Function.Surjective (syzygyToKoszulHomologyOne P j) :=
  (TauCeti.koszulComplex (P.ker.subtype ∘ₗ j)).moduleCatHomologyClass_surjective
    (by simp) _ _ fun x hx ↦ by
      let x' : ⋀[P.Ring]^1 F := x
      have hx' : TauCeti.koszulDifferential (P.ker.subtype ∘ₗ j) 0 x' = 0 :=
        (TauCeti.koszulComplex_d_apply (P.ker.subtype ∘ₗ j) 0 x').symm.trans hx
      have hx0 := congrArg (exteriorPower.zeroEquiv P.Ring F) hx'
      rw [TauCeti.zeroEquiv_koszulDifferential_zero, map_zero, LinearMap.comp_apply,
        Submodule.coe_subtype, Submodule.coe_eq_zero] at hx0
      exact ⟨⟨exteriorPower.oneEquiv P.Ring F x', hx0⟩,
        (exteriorPower.oneEquiv P.Ring F).symm_apply_apply x'⟩

private theorem ker_syzygyToKoszulHomologyOne :
    LinearMap.ker (syzygyToKoszulHomologyOne P j) =
      Submodule.comap (syzygySubmodule P j).subtype (koszulSyzygySubmodule P j) := by
  ext u
  rw [LinearMap.mem_ker, syzygyToKoszulHomologyOne,
    (TauCeti.koszulComplex (P.ker.subtype ∘ₗ j)).moduleCatHomologyClass_eq_zero_iff
      _ _ _ (p := 2) (by simp), Submodule.mem_comap, mem_koszulSyzygySubmodule_iff]
  exact exists_congr fun y ↦ by
    rw [TauCeti.koszulComplex_d_apply (P.ker.subtype ∘ₗ j) 1 y, koszulSyzygyMap_def]
    exact LinearEquiv.eq_symm_apply (exteriorPower.oneEquiv P.Ring F)

/-- For any `P.Ring`-linear map `j : F →ₗ[P.Ring] P.ker`, the quotient `U(j) ⧸ U₀(j)` of first
syzygies modulo Koszul syzygies is canonically `P.Ring`-linearly isomorphic to the first Koszul
homology `H₁(K_•(j°))` of `j° = ι_I ∘ j : F →ₗ[P.Ring] P.Ring`. -/
def syzygyQuotKoszulEquivKoszulHomologyOne :
    (syzygySubmodule P j ⧸
        Submodule.comap (syzygySubmodule P j).subtype (koszulSyzygySubmodule P j)) ≃ₗ[P.Ring]
      (TauCeti.koszulComplex (P.ker.subtype ∘ₗ j)).homology 1 :=
  (Submodule.quotEquivOfEq _ _ (ker_syzygyToKoszulHomologyOne P j).symm).trans
    ((syzygyToKoszulHomologyOne P j).quotKerEquivOfSurjective
      (syzygyToKoszulHomologyOne_surjective P j))

/-- When `j : F →ₗ[P.Ring] P.ker` is surjective, `ReducedSyzygy P j` is canonically
`P.Ring`-linearly isomorphic to the degree-one Koszul homology `H₁(K_•(j°))`. -/
def reducedSyzygyEquivKoszulHomologyOne (hj : Function.Surjective j) :
    ReducedSyzygy P j ≃ₗ[P.Ring]
      (TauCeti.koszulComplex (P.ker.subtype ∘ₗ j)).homology 1 :=
  (reducedSyzygyEquivQuotient P j hj).trans (syzygyQuotKoszulEquivKoszulHomologyOne P j)

/-- Compatibility of `reducedSyzygyEquivKoszulHomologyOne` with
`syzygyQuotKoszulEquivKoszulHomologyOne`. -/
@[simp]
theorem reducedSyzygyEquivKoszulHomologyOne_mk (hj : Function.Surjective j)
    (u : syzygySubmodule P j) :
    reducedSyzygyEquivKoszulHomologyOne P j hj (ReducedSyzygy.mk P j u) =
      syzygyQuotKoszulEquivKoszulHomologyOne P j (Submodule.Quotient.mk u) := by rfl

/-- Underlying `P.Ring`-linear map of `lsDiffTwo P j`. -/
def lsDiffTwoLinear : ReducedSyzygy P j →ₗ[P.Ring] B ⊗[P.Ring] F :=
  Submodule.liftQ (reducedSyzygyRel P j)
    (TensorProduct.mk P.Ring B F 1 ∘ₗ (syzygySubmodule P j).subtype) fun u hu ↦ by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, TensorProduct.mk_apply]
    have hkill : ∀ w ∈ (P.ker • ⊤ : Submodule P.Ring F), (1 : B) ⊗ₜ[P.Ring] w = 0 := fun _ hw ↦
      Submodule.smul_induction_on (p := fun y ↦ (1 : B) ⊗ₜ[P.Ring] y = 0) hw
        (fun a ha y _ ↦ by
          rw [← smul_tmul, Algebra.smul_def, RingHom.mem_ker.mp ha, zero_mul, zero_tmul])
        (fun _ _ h₁ h₂ ↦ by rw [tmul_add, h₁, h₂, add_zero])
    exact hkill u.1 ((sup_le (koszulSyzygySubmodule_le_ker_smul_top P j)
      (Submodule.smul_mono le_rfl le_top)) hu)

/-- The degree-two Lichtenbaum–Schlessinger differential
`∂₂ : ReducedSyzygy P j →ₗ[B] B ⊗[P.Ring] F`, sending the class of `u ∈ U(j)` to `1 ⊗ₜ u`. -/
def lsDiffTwo : ReducedSyzygy P j →ₗ[B] B ⊗[P.Ring] F where
  __ := lsDiffTwoLinear P j
  map_smul' b z := by
    obtain ⟨u, rfl⟩ := ReducedSyzygy.mk_surjective P j z
    change lsDiffTwoLinear P j ((P.σ b : P.Ring) • ReducedSyzygy.mk P j u) =
      b • lsDiffTwoLinear P j (ReducedSyzygy.mk P j u)
    rw [map_smul]
    change (P.σ b : P.Ring) • ((1 : B) ⊗ₜ[P.Ring] u.1) = b • ((1 : B) ⊗ₜ[P.Ring] u.1)
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', P.σ_smul, mul_one, smul_eq_mul, mul_one]

/-- Evaluation of `lsDiffTwo P j` on a quotient generator `ReducedSyzygy.mk P j u`. -/
@[simp, grind =]
theorem lsDiffTwo_mk (u : syzygySubmodule P j) :
    lsDiffTwo P j (ReducedSyzygy.mk P j u) = 1 ⊗ₜ u.1 := by rfl

/-- The underlying `P.Ring`-linear map `lsDiffTwoLinear P j` agrees pointwise with `lsDiffTwo P j`.
-/
theorem lsDiffTwoLinear_apply (z : ReducedSyzygy P j) :
    lsDiffTwoLinear P j z = lsDiffTwo P j z := by rfl

/-- The canonical `B`-linear conormal map `j̄ : B ⊗[P.Ring] F →ₗ[B] P.Cotangent` sending
`b ⊗ₜ x` to `b • Cotangent.mk (j x)`. -/
def lsToCotangent : B ⊗[P.Ring] F →ₗ[B] P.Cotangent :=
  LinearMap.liftBaseChange B (Cotangent.mk ∘ₗ j)

/-- Definitional equation for `lsToCotangent P j` via `LinearMap.liftBaseChange`. -/
theorem lsToCotangent_def : lsToCotangent P j = LinearMap.liftBaseChange B (Cotangent.mk ∘ₗ j) :=
  by rfl

/-- Evaluation of `lsToCotangent P j` on a pure tensor `b ⊗ₜ x`. -/
@[simp, grind =]
theorem lsToCotangent_tmul (b : B) (x : F) :
    lsToCotangent P j (b ⊗ₜ x) = b • Cotangent.mk (j x) := by rfl

/-- The degree-one Lichtenbaum–Schlessinger differential
`∂₁ : B ⊗[P.Ring] F →ₗ[B] P.CotangentSpace`, sending `b ⊗ₜ x` to `b ⊗ₜ D R P.Ring (j x)`. -/
def lsDiffOne : B ⊗[P.Ring] F →ₗ[B] P.CotangentSpace := P.cotangentComplex ∘ₗ lsToCotangent P j

/-- Definitional equation for `lsDiffOne P j` as `P.cotangentComplex ∘ₗ lsToCotangent P j`. -/
theorem lsDiffOne_def : lsDiffOne P j = P.cotangentComplex ∘ₗ lsToCotangent P j := by rfl

/-- The differential `∂₁` factors as `d_{P/R} ∘ j̄`. -/
theorem cotangentComplex_comp_lsToCotangent :
    P.cotangentComplex ∘ₗ lsToCotangent P j = lsDiffOne P j := by rfl

/-- Evaluation of `lsDiffOne P j` on a pure tensor `b ⊗ₜ x`. -/
@[simp, grind =]
theorem lsDiffOne_tmul (b : B) (x : F) :
    lsDiffOne P j (b ⊗ₜ x) = b ⊗ₜ D R P.Ring (j x : P.Ring) := by
  simp only [lsDiffOne, LinearMap.comp_apply, lsToCotangent_tmul, map_smul, cotangentComplex_mk,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The Lichtenbaum–Schlessinger differentials satisfy `∂₁ ∘ ∂₂ = 0`. -/
@[simp]
theorem lsDiffOne_comp_lsDiffTwo : lsDiffOne P j ∘ₗ lsDiffTwo P j = 0 := by
  ext z; obtain ⟨u, rfl⟩ := ReducedSyzygy.mk_surjective P j z
  simp [j_coe_eq_zero_of_mem_syzygySubmodule P j u.2]

/-- Pointwise form of `∂₁ ∘ ∂₂ = 0` on `ReducedSyzygy P j`. -/
@[simp]
theorem lsDiffOne_lsDiffTwo_apply (z : ReducedSyzygy P j) :
    lsDiffOne P j (lsDiffTwo P j z) = 0 := LinearMap.congr_fun (lsDiffOne_comp_lsDiffTwo P j) z

end Definitions

section Complex

universe u v
variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
variable (P : _root_.Algebra.Extension.{v} R B)
variable {F : Type v} [AddCommGroup F] [Module P.Ring F] (j : F →ₗ[P.Ring] P.ker)

/-- The Lichtenbaum–Schlessinger three-term truncated cotangent complex `T_•(P, F, j)` in
`ChainComplex (ModuleCat.{v} B) ℕ`, with `B ⊗[P.Ring] Ω[P.Ring⁄R]` in degree `0`, `B ⊗[P.Ring] F`
in degree `1`, `ReducedSyzygy P j` in degree `2`, and `0` in degrees `≥ 3`. -/
def lichtenbaumSchlessingerComplex : ChainComplex (ModuleCat.{v} B) ℕ :=
  TauCeti.ModuleCatLengthTwo.complex (lsDiffTwo P j) (lsDiffOne P j) (lsDiffOne_comp_lsDiffTwo P j)

/-- Definitional equation for `lichtenbaumSchlessingerComplex P j` as a length-two complex. -/
theorem lichtenbaumSchlessingerComplex_def :
    lichtenbaumSchlessingerComplex P j = TauCeti.ModuleCatLengthTwo.complex
      (lsDiffTwo P j) (lsDiffOne P j) (lsDiffOne_comp_lsDiffTwo P j) := by rfl

/-- Degree-`n` object of `lichtenbaumSchlessingerComplex P j`. -/
@[simp, grind =]
theorem lichtenbaumSchlessingerComplex_X (n : ℕ) :
    (lichtenbaumSchlessingerComplex P j).X n =
      TauCeti.ModuleCatLengthTwo.term (A := B) P.CotangentSpace (B ⊗[P.Ring] F)
        (ReducedSyzygy P j) n :=
  TauCeti.ModuleCatLengthTwo.complex_X (lsDiffTwo P j) (lsDiffOne P j)
    (lsDiffOne_comp_lsDiffTwo P j) n

/-- Canonical term identification `(lichtenbaumSchlessingerComplex P j).X n ≅ ...`. -/
def lichtenbaumSchlessingerComplexXIso (n : ℕ) :
    (lichtenbaumSchlessingerComplex P j).X n ≅
      TauCeti.ModuleCatLengthTwo.term (A := B) P.CotangentSpace (B ⊗[P.Ring] F)
        (ReducedSyzygy P j) n :=
  TauCeti.ModuleCatLengthTwo.complexXIso (lsDiffTwo P j) (lsDiffOne P j)
    (lsDiffOne_comp_lsDiffTwo P j) n

/-- Differential `d 1 0` of `lichtenbaumSchlessingerComplex P j` is `lsDiffOne P j`. -/
theorem lichtenbaumSchlessingerComplex_d_one_zero :
    (lichtenbaumSchlessingerComplex P j).d 1 0 =
      (lichtenbaumSchlessingerComplexXIso P j 1).hom ≫ ModuleCat.ofHom (lsDiffOne P j) ≫
        (lichtenbaumSchlessingerComplexXIso P j 0).inv := by
  change (TauCeti.ModuleCatLengthTwo.complex (lsDiffTwo P j) (lsDiffOne P j) _).d (0 + 1) 0 = _
  rw [TauCeti.ModuleCatLengthTwo.complex_d, TauCeti.ModuleCatLengthTwo.differential_zero]; rfl

/-- Differential `d 2 1` of `lichtenbaumSchlessingerComplex P j` is `lsDiffTwo P j`. -/
theorem lichtenbaumSchlessingerComplex_d_two_one :
    (lichtenbaumSchlessingerComplex P j).d 2 1 =
      (lichtenbaumSchlessingerComplexXIso P j 2).hom ≫ ModuleCat.ofHom (lsDiffTwo P j) ≫
        (lichtenbaumSchlessingerComplexXIso P j 1).inv := by
  change (TauCeti.ModuleCatLengthTwo.complex (lsDiffTwo P j) (lsDiffOne P j) _).d (1 + 1) 1 = _
  rw [TauCeti.ModuleCatLengthTwo.complex_d, TauCeti.ModuleCatLengthTwo.differential_one]; rfl

/-- All differentials above degree two of `lichtenbaumSchlessingerComplex P j` vanish. -/
@[simp]
theorem lichtenbaumSchlessingerComplex_d_add_three_add_two (n : ℕ) :
    (lichtenbaumSchlessingerComplex P j).d (n + 3) (n + 2) = 0 := by
  rw [lichtenbaumSchlessingerComplex, TauCeti.ModuleCatLengthTwo.complex_d]; simp

end Complex

/-! ### 2. Conormal exact sequence, homology identifications, and homotopy invariance -/

section LengthTwoHelpers

open TauCeti.ModuleCatLengthTwo
universe v
variable {B : Type v} [CommRing B]
variable {P₀ P₁ P₂ Q₀ Q₁ Q₂ : Type v}
  [AddCommGroup P₀] [Module B P₀] [AddCommGroup P₁] [Module B P₁] [AddCommGroup P₂] [Module B P₂]
  [AddCommGroup Q₀] [Module B Q₀] [AddCommGroup Q₁] [Module B Q₁] [AddCommGroup Q₂] [Module B Q₂]
variable (f : P₂ →ₗ[B] P₁) (g : P₁ →ₗ[B] P₀) (hcomp : g.comp f = 0)
variable (f' : Q₂ →ₗ[B] Q₁) (g' : Q₁ →ₗ[B] Q₀) (hcomp' : g'.comp f' = 0)

private def lengthTwoHomologyZeroEquiv :
    (complex f g hcomp).homology 0 ≃ₗ[B] P₀ ⧸ LinearMap.range g := by
  let K := complex f g hcomp
  let scIso : K.sc' 1 0 0 ≅
      ShortComplex.mk (ModuleCat.ofHom g) (0 : ModuleCat.of B P₀ ⟶ K.X 0) (by simp) :=
    ShortComplex.isoMk (complexXIso f g hcomp 1) (complexXIso f g hcomp 0) (Iso.refl _)
      (by simp [K, complex_d]) (by simp [K])
  exact (K.isoHomologyι₀ ≪≫ K.opcyclesIsoSc' 1 0 0 (by simp) (by simp) ≪≫
    ShortComplex.opcyclesMapIso scIso ≪≫
    (ShortComplex.mk (ModuleCat.ofHom g) (0 : ModuleCat.of B P₀ ⟶ K.X 0)
      (by simp)).moduleCatOpcyclesIso).toLinearEquiv

private def lengthTwoToHomologyOne : LinearMap.ker g →ₗ[B] (complex f g hcomp).homology 1 :=
  (complex f g hcomp).moduleCatHomologyClass (m := 0) (by simp)
    ((complexXIso f g hcomp 1).inv.hom ∘ₗ (LinearMap.ker g).subtype) fun z ↦ by
      have hd := complex_d f g hcomp 0; rw [differential_zero] at hd; rw [hd]
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, ModuleCat.comp_apply,
        Iso.inv_hom_id_apply]
      change (complexXIso f g hcomp 0).inv (g z.1) = 0; rw [z.2, map_zero]

private theorem lengthTwoToHomologyOne_surjective :
    Function.Surjective (lengthTwoToHomologyOne f g hcomp) :=
  (complex f g hcomp).moduleCatHomologyClass_surjective (by simp) _ _ fun x hx ↦ by
    have hd := complex_d f g hcomp 0; rw [differential_zero] at hd
    exact ⟨⟨(complexXIso f g hcomp 1).hom x,
      by rw [hd] at hx; simpa using congrArg (complexXIso f g hcomp 0).hom hx⟩, by simp⟩

private theorem lengthTwoToHomologyOne_eq_zero_iff (z : LinearMap.ker g) :
    lengthTwoToHomologyOne f g hcomp z = 0 ↔ z.1 ∈ LinearMap.range f := by
  rw [lengthTwoToHomologyOne,
    (complex f g hcomp).moduleCatHomologyClass_eq_zero_iff _ _ _ (p := 2) (by simp)]
  have hd := complex_d f g hcomp 1; rw [differential_one] at hd
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨(complexXIso f g hcomp 2).hom y, ?_⟩,
    fun ⟨w, hw⟩ ↦ ⟨(complexXIso f g hcomp 2).inv w, ?_⟩⟩
  · have hy' := congrArg (complexXIso f g hcomp 1).hom hy; rw [hd] at hy'; simpa using hy'
  · rw [hd]; simpa using congrArg (complexXIso f g hcomp 1).inv hw

private theorem lengthTwo_d_two_one_inv_ker_eq_zero (z : LinearMap.ker f) :
    (complex f g hcomp).d 2 1 (((complexXIso f g hcomp 2).inv.hom ∘ₗ (LinearMap.ker f).subtype) z) =
      0 := by
  have hd := complex_d f g hcomp 1; rw [differential_one] at hd; rw [hd]
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, ModuleCat.comp_apply,
    Iso.inv_hom_id_apply]
  change (complexXIso f g hcomp 1).inv (f z.1) = 0; rw [z.2, map_zero]

private def lengthTwoToHomologyTwo : LinearMap.ker f →ₗ[B] (complex f g hcomp).homology 2 :=
  (complex f g hcomp).moduleCatHomologyClass (m := 1) (by simp)
    ((complexXIso f g hcomp 2).inv.hom ∘ₗ (LinearMap.ker f).subtype)
    (lengthTwo_d_two_one_inv_ker_eq_zero f g hcomp)

private theorem lengthTwoToHomologyTwo_bijective :
    Function.Bijective (lengthTwoToHomologyTwo f g hcomp) := by
  let K := complex f g hcomp
  refine ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_,
    K.moduleCatHomologyClass_surjective (by simp) _ _ fun x hx ↦ ?_⟩
  · rw [lengthTwoToHomologyTwo,
      K.moduleCatHomologyClass_eq_zero_iff _ _ _ (p := 3) (by simp)] at hz
    obtain ⟨y, hy⟩ := hz
    have hd2 := complex_d f g hcomp 2; rw [differential_add_two] at hd2
    simp only [zero_comp, comp_zero] at hd2; rw [hd2] at hy
    exact Subtype.ext (by simpa using congrArg (complexXIso f g hcomp 2).hom hy.symm)
  · have hd := complex_d f g hcomp 1; rw [differential_one] at hd
    exact ⟨⟨(complexXIso f g hcomp 2).hom x,
      by rw [hd] at hx; simpa using congrArg (complexXIso f g hcomp 1).hom hx⟩, by simp⟩

private def lengthTwoHomologyTwoEquiv : (complex f g hcomp).homology 2 ≃ₗ[B] LinearMap.ker f :=
  (LinearEquiv.ofBijective (lengthTwoToHomologyTwo f g hcomp)
    (lengthTwoToHomologyTwo_bijective f g hcomp)).symm

private def lengthTwoTermHom (φ₀ : P₀ →ₗ[B] Q₀) (φ₁ : P₁ →ₗ[B] Q₁) (φ₂ : P₂ →ₗ[B] Q₂) :
    ∀ n : ℕ, term (A := B) P₀ P₁ P₂ n ⟶ term (A := B) Q₀ Q₁ Q₂ n
  | 0 => ModuleCat.ofHom φ₀
  | 1 => ModuleCat.ofHom φ₁
  | 2 => ModuleCat.ofHom φ₂
  | _ + 3 => 0

private def lengthTwoMap (φ₀ : P₀ →ₗ[B] Q₀) (φ₁ : P₁ →ₗ[B] Q₁) (φ₂ : P₂ →ₗ[B] Q₂)
    (h₁₀ : g' ∘ₗ φ₁ = φ₀ ∘ₗ g) (h₂₁ : f' ∘ₗ φ₂ = φ₁ ∘ₗ f) :
    complex f g hcomp ⟶ complex f' g' hcomp' where
  f n := (complexXIso f g hcomp n).hom ≫ lengthTwoTermHom φ₀ φ₁ φ₂ n ≫
    (complexXIso f' g' hcomp' n).inv
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    rcases j with _ | _ | _ | j
    · rw [complex_d f g hcomp 0, complex_d f' g' hcomp' 0]
      simp only [differential_zero, lengthTwoTermHom, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (ModuleCat.ofHom φ₁), ← ModuleCat.ofHom_comp, h₁₀, ModuleCat.ofHom_comp,
        Category.assoc]
    · rw [complex_d f g hcomp 1, complex_d f' g' hcomp' 1]
      simp only [differential_one, lengthTwoTermHom, Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc (ModuleCat.ofHom φ₂), ← ModuleCat.ofHom_comp, h₂₁, ModuleCat.ofHom_comp,
        Category.assoc]
    · simp [complex_d, lengthTwoTermHom]
    · simp [complex_d, lengthTwoTermHom]

private theorem lengthTwoHomologyTwoEquiv_naturality
    (φ₀ : P₀ →ₗ[B] Q₀) (φ₁ : P₁ →ₗ[B] Q₁) (φ₂ : P₂ →ₗ[B] Q₂)
    (h₁₀ : g' ∘ₗ φ₁ = φ₀ ∘ₗ g) (h₂₁ : f' ∘ₗ φ₂ = φ₁ ∘ₗ f) (x : LinearMap.ker f) :
    lengthTwoHomologyTwoEquiv f' g' hcomp'
        ((HomologicalComplex.homologyMap (lengthTwoMap f g hcomp f' g' hcomp' φ₀ φ₁ φ₂ h₁₀ h₂₁)
          2).hom ((lengthTwoHomologyTwoEquiv f g hcomp).symm x)) =
      ⟨φ₂ x.1, by
        rw [LinearMap.mem_ker, ← LinearMap.comp_apply, h₂₁, LinearMap.comp_apply,
          x.2, map_zero]⟩ := by
  let ψ : LinearMap.ker f →ₗ[B] LinearMap.ker f' := φ₂.restrict fun y hy ↦ by
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, h₂₁, LinearMap.comp_apply, hy, map_zero]
  change lengthTwoHomologyTwoEquiv f' g' hcomp'
    ((HomologicalComplex.homologyMap (lengthTwoMap f g hcomp f' g' hcomp' φ₀ φ₁ φ₂ h₁₀ h₂₁)
      2).hom (lengthTwoToHomologyTwo f g hcomp x)) = ψ x
  have hnat : (HomologicalComplex.homologyMap
      (lengthTwoMap f g hcomp f' g' hcomp' φ₀ φ₁ φ₂ h₁₀ h₂₁) 2).hom
      (lengthTwoToHomologyTwo f g hcomp x) = lengthTwoToHomologyTwo f' g' hcomp' (ψ x) :=
    HomologicalComplex.homologyMap_moduleCatHomologyClass (m := 1) (by simp)
      ((complexXIso f g hcomp 2).inv.hom ∘ₗ (LinearMap.ker f).subtype)
      (lengthTwo_d_two_one_inv_ker_eq_zero f g hcomp)
      (lengthTwoMap f g hcomp f' g' hcomp' φ₀ φ₁ φ₂ h₁₀ h₂₁)
      ((complexXIso f' g' hcomp' 2).inv.hom ∘ₗ (LinearMap.ker f').subtype)
      (lengthTwo_d_two_one_inv_ker_eq_zero f' g' hcomp') ψ
      (fun _ ↦ by
        simp only [lengthTwoMap, lengthTwoTermHom, LinearMap.comp_apply, Submodule.coe_subtype,
          ModuleCat.comp_apply, Iso.inv_hom_id_apply]; rfl) x
  rw [hnat]; exact (lengthTwoHomologyTwoEquiv f' g' hcomp').apply_symm_apply (ψ x)

private def lengthTwoHomotopy (Φ Ψ : complex f g hcomp ⟶ complex f' g' hcomp')
    (h₀ : P₀ →ₗ[B] Q₁) (h₁ : P₁ →ₗ[B] Q₂)
    (comm₀ : (complexXIso f g hcomp 0).inv ≫ (Φ.f 0 - Ψ.f 0) ≫ (complexXIso f' g' hcomp' 0).hom =
      ModuleCat.ofHom (g' ∘ₗ h₀))
    (comm₁ : (complexXIso f g hcomp 1).inv ≫ (Φ.f 1 - Ψ.f 1) ≫ (complexXIso f' g' hcomp' 1).hom =
      ModuleCat.ofHom (h₀ ∘ₗ g + f' ∘ₗ h₁))
    (comm₂ : (complexXIso f g hcomp 2).inv ≫ (Φ.f 2 - Ψ.f 2) ≫ (complexXIso f' g' hcomp' 2).hom =
      ModuleCat.ofHom (h₁ ∘ₗ f)) : Homotopy Φ Ψ := by
  refine Homotopy.equivSubZero.invFun <| Homotopy.mkChainComplex (Φ - Ψ)
    (fun n ↦ match n with
      | 0 => (complexXIso f g hcomp 0).hom ≫ ModuleCat.ofHom h₀ ≫ (complexXIso f' g' hcomp' 1).inv
      | 1 => (complexXIso f g hcomp 1).hom ≫ ModuleCat.ofHom h₁ ≫ (complexXIso f' g' hcomp' 2).inv
      | _ + 2 => 0) ?_ ?_
  · rw [← cancel_epi (complexXIso f g hcomp 0).inv, ← cancel_mono (complexXIso f' g' hcomp' 0).hom,
      complex_d f' g' hcomp' 0]
    simp only [HomologicalComplex.sub_f_apply, differential_zero, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    exact comm₀.trans (ModuleCat.ofHom_comp h₀ g')
  · rintro (_ | _ | n)
    · rw [← cancel_epi (complexXIso f g hcomp 1).inv,
        ← cancel_mono (complexXIso f' g' hcomp' 1).hom,
        complex_d f g hcomp 0, complex_d f' g' hcomp' 1]
      simp only [HomologicalComplex.sub_f_apply, differential_zero, differential_one,
        Preadditive.comp_add, Preadditive.add_comp, Category.assoc, Iso.inv_hom_id_assoc,
        Iso.inv_hom_id, Category.comp_id]
      rw [comm₁, ModuleCat.ofHom_add, ModuleCat.ofHom_comp, ModuleCat.ofHom_comp]
    · rw [← cancel_epi (complexXIso f g hcomp 2).inv,
        ← cancel_mono (complexXIso f' g' hcomp' 2).hom,
        complex_d f g hcomp 1, complex_d f' g' hcomp' 2]
      simp only [HomologicalComplex.sub_f_apply, differential_one, differential_add_two,
        Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, zero_comp,
        comp_zero, add_zero]
      exact comm₂.trans (ModuleCat.ofHom_comp f h₁)
    · exact ((ModuleCat.isZero_of_subsingleton (ModuleCat.of B PUnit)).of_iso
        (complexXIso f g hcomp (n + 3))).eq_of_src _ _

end LengthTwoHelpers

section ConormalAndHomology

universe w u v w'
variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
variable (P : _root_.Algebra.Extension.{w} R B)
variable {F : Type w'} [AddCommGroup F] [Module P.Ring F] (j : F →ₗ[P.Ring] P.ker)

/-- Factorization of `lsToCotangent P j` through `B ⊗[P.Ring] P.ker ≃ₗ[B] P.Cotangent`. -/
theorem lsToCotangent_eq_cotangentEquiv_comp_baseChange :
    lsToCotangent P j = P.cotangentEquiv.toLinearMap ∘ₗ j.baseChange B := by ext x; simp

/-- For any surjective `P.Ring`-linear presentation `j : F →ₗ[P.Ring] P.ker`, the induced `B`-linear
map `lsToCotangent P j : B ⊗[P.Ring] F →ₗ[B] P.Cotangent` onto `I / I²` is surjective. -/
theorem lsToCotangent_surjective (hj : Function.Surjective j) :
    Function.Surjective (lsToCotangent P j) := by
  rw [lsToCotangent_eq_cotangentEquiv_comp_baseChange]
  exact P.cotangentEquiv.surjective.comp (LinearMap.lTensor_surjective B hj)

/-- For any surjective `P.Ring`-linear presentation `j : F →ₗ[P.Ring] P.ker`, the sequence
`ReducedSyzygy P j →[lsDiffTwo P j] B ⊗[P.Ring] F →[lsToCotangent P j] P.Cotangent` is exact. -/
theorem exact_lsDiffTwo_lsToCotangent (hj : Function.Surjective j) :
    Function.Exact (lsDiffTwo P j) (lsToCotangent P j) := by
  intro z
  change lsToCotangent P j z = 0 ↔ z ∈ LinearMap.range (lsDiffTwo P j)
  rw [lsToCotangent_eq_cotangentEquiv_comp_baseChange, LinearMap.comp_apply,
    LinearEquiv.coe_coe, P.cotangentEquiv.map_eq_zero_iff]
  change (LinearMap.baseChange B j) z = 0 ↔ z ∈ LinearMap.range (lsDiffTwo P j)
  rw [LinearMap.baseChange_eq_lTensor]
  refine (lTensor_exact B (LinearMap.exact_subtype_ker_map j) hj z).trans ⟨?_, ?_⟩
  · rintro ⟨w, rfl⟩
    induction w using TensorProduct.inductionOn with
    | tmul b u =>
      exact ⟨b • ReducedSyzygy.mk P j ⟨u.1, u.2⟩, by
        rw [map_smul, lsDiffTwo_mk, TensorProduct.smul_tmul', smul_eq_mul, mul_one]; rfl⟩
    | add _ _ h₁ h₂ =>
      obtain ⟨z₁, hz₁⟩ := h₁; obtain ⟨z₂, hz₂⟩ := h₂
      exact ⟨z₁ + z₂, by rw [map_add, map_add, hz₁, hz₂]⟩
  · rintro ⟨w, rfl⟩
    obtain ⟨u, rfl⟩ := ReducedSyzygy.mk_surjective P j w; exact ⟨1 ⊗ₜ ⟨u.1, u.2⟩, rfl⟩

/-- When `j` is surjective, the image of `lsDiffOne P j` equals that of `P.cotangentComplex`. -/
theorem range_lsDiffOne_eq_range_cotangentComplex (hj : Function.Surjective j) :
    LinearMap.range (lsDiffOne P j) = LinearMap.range P.cotangentComplex := by
  rw [← cotangentComplex_comp_lsToCotangent, LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.mpr (lsToCotangent_surjective P j hj))]

end ConormalAndHomology

section HomologyEquivs

universe u v
variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
variable (P : _root_.Algebra.Extension.{v} R B)
variable {F : Type v} [AddCommGroup F] [Module P.Ring F] (j : F →ₗ[P.Ring] P.ker)

/-- For any relation presentation `j : F →ₗ[P.Ring] P.ker`, the zeroth homology of
`lichtenbaumSchlessingerComplex P j` is canonically `B`-linearly isomorphic to `Ω[B⁄R]`. -/
def lichtenbaumSchlessingerHomologyZeroEquiv (hj : Function.Surjective j) :
    (lichtenbaumSchlessingerComplex P j).homology 0 ≃ₗ[B] Ω[B⁄R] :=
  (lengthTwoHomologyZeroEquiv (lsDiffTwo P j) (lsDiffOne P j) (lsDiffOne_comp_lsDiffTwo P j)).trans
    ((Submodule.quotEquivOfEq _ _
        ((range_lsDiffOne_eq_range_cotangentComplex P j hj).trans
          P.exact_cotangentComplex_toKaehler.linearMap_ker_eq.symm)).trans
      (P.toKaehler.quotKerEquivOfSurjective P.toKaehler_surjective))

private def kerLsDiffOneToKerCotangent :
    LinearMap.ker (lsDiffOne P j) →ₗ[B] LinearMap.ker P.cotangentComplex :=
  (lsToCotangent P j ∘ₗ (LinearMap.ker (lsDiffOne P j)).subtype).codRestrict
    (LinearMap.ker P.cotangentComplex) fun x ↦ x.2

/-- For any relation presentation `j : F →ₗ[P.Ring] P.ker`, the first homology of
`lichtenbaumSchlessingerComplex P j` is canonically `B`-linearly isomorphic to
`P.H1Cotangent = ker(I / I² → B ⊗_P Ω[P⁄R])`. -/
def lichtenbaumSchlessingerHomologyOneEquiv (hj : Function.Surjective j) :
    (lichtenbaumSchlessingerComplex P j).homology 1 ≃ₗ[B] P.H1Cotangent :=
  have hsurj : Function.Surjective (kerLsDiffOneToKerCotangent P j) := fun ⟨y, hy⟩ ↦
    let ⟨z, hz⟩ := lsToCotangent_surjective P j hj y
    ⟨⟨z, by change P.cotangentComplex (lsToCotangent P j z) = 0; rw [hz]; exact hy⟩, Subtype.ext hz⟩
  have hker : LinearMap.ker (lengthTwoToHomologyOne (lsDiffTwo P j) (lsDiffOne P j)
      (lsDiffOne_comp_lsDiffTwo P j)) = LinearMap.ker (kerLsDiffOneToKerCotangent P j) := by
    ext z; rw [LinearMap.mem_ker, LinearMap.mem_ker, lengthTwoToHomologyOne_eq_zero_iff,
      Subtype.ext_iff]; exact (exact_lsDiffTwo_lsToCotangent P j hj z.1).symm
  (((lengthTwoToHomologyOne (lsDiffTwo P j) (lsDiffOne P j)
        (lsDiffOne_comp_lsDiffTwo P j)).quotKerEquivOfSurjective
      (lengthTwoToHomologyOne_surjective (lsDiffTwo P j) (lsDiffOne P j)
        (lsDiffOne_comp_lsDiffTwo P j))).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans
      ((kerLsDiffOneToKerCotangent P j).quotKerEquivOfSurjective hsurj))).trans
    ((LinearEquiv.ofInjective P.h1Cotangentι P.h1Cotangentι_injective).trans
      (LinearEquiv.ofEq _ _ P.exact_hCotangentι_cotangentComplex.linearMap_ker_eq.symm)).symm

/-- When `P.Ring` is formally smooth over `R`, the first homology of
`lichtenbaumSchlessingerComplex P j` is canonically `B`-linearly isomorphic to
`Algebra.H1Cotangent R B`. -/
def lichtenbaumSchlessingerHomologyOneEquivOfFormallySmooth
    [Algebra.FormallySmooth R P.Ring] (hj : Function.Surjective j) :
    (lichtenbaumSchlessingerComplex P j).homology 1 ≃ₗ[B] Algebra.H1Cotangent R B :=
  (lichtenbaumSchlessingerHomologyOneEquiv P j hj).trans P.equivH1CotangentOfFormallySmooth

/-- Evaluation of `lichtenbaumSchlessingerHomologyOneEquivOfFormallySmooth` via
`lichtenbaumSchlessingerHomologyOneEquiv`. -/
theorem lichtenbaumSchlessingerHomologyOneEquivOfFormallySmooth_apply
    [Algebra.FormallySmooth R P.Ring] (hj : Function.Surjective j)
    (x : (lichtenbaumSchlessingerComplex P j).homology 1) :
    lichtenbaumSchlessingerHomologyOneEquivOfFormallySmooth P j hj x =
      P.equivH1CotangentOfFormallySmooth
        (lichtenbaumSchlessingerHomologyOneEquiv P j hj x) := by rfl

/-- The second homology of `lichtenbaumSchlessingerComplex P j` is canonically `B`-linearly
isomorphic to `ker(lsDiffTwo P j)`. -/
def lichtenbaumSchlessingerHomologyTwoEquiv :
    (lichtenbaumSchlessingerComplex P j).homology 2 ≃ₗ[B] LinearMap.ker (lsDiffTwo P j) :=
  lengthTwoHomologyTwoEquiv (lsDiffTwo P j) (lsDiffOne P j) (lsDiffOne_comp_lsDiffTwo P j)

end HomologyEquivs

section FunctorialityAndHomotopy

universe w u v w₁ w₂
variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
variable (P : _root_.Algebra.Extension.{w} R B)
variable {F : Type w₁} {F' : Type w₂} [AddCommGroup F] [Module P.Ring F]
  [AddCommGroup F'] [Module P.Ring F']
variable {j : F →ₗ[P.Ring] P.ker} {j' : F' →ₗ[P.Ring] P.ker}

/-- A `P.Ring`-linear lift `φ : F →ₗ[P.Ring] F'` satisfying `j' ∘ₗ φ = j` maps `U(j)` into `U(j')`
and `U₀(j)` into `U₀(j')`, descending to `ReducedSyzygy P j →ₗ[B] ReducedSyzygy P j'`. -/
def reducedSyzygyMap (φ : F →ₗ[P.Ring] F') (hφ : j' ∘ₗ φ = j) :
    ReducedSyzygy P j →ₗ[B] ReducedSyzygy P j' :=
  let φU : syzygySubmodule P j →ₗ[P.Ring] syzygySubmodule P j' :=
    (φ ∘ₗ (syzygySubmodule P j).subtype).codRestrict (syzygySubmodule P j') fun u ↦ by
      rw [mem_syzygySubmodule_iff, LinearMap.comp_apply, Submodule.coe_subtype,
        ← LinearMap.comp_apply, hφ]; exact u.2
  have hkosz : koszulSyzygySubmodule P j ≤ Submodule.comap φ (koszulSyzygySubmodule P j') := by
    rintro _ ⟨z, rfl⟩
    refine ⟨exteriorPower.map 2 φ z, ?_⟩
    have hsub : (P.ker.subtype ∘ₗ j') ∘ₗ φ = P.ker.subtype ∘ₗ j := by rw [LinearMap.comp_assoc, hφ]
    change exteriorPower.oneEquiv P.Ring F'
        (TauCeti.koszulDifferential (P.ker.subtype ∘ₗ j') 1 (exteriorPower.map 2 φ z)) =
      φ (exteriorPower.oneEquiv P.Ring F (TauCeti.koszulDifferential (P.ker.subtype ∘ₗ j) 1 z))
    rw [TauCeti.koszulDifferential_map, hsub]
    exact LinearMap.congr_fun
      (exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ by simp) :
        (exteriorPower.oneEquiv P.Ring F').toLinearMap ∘ₗ exteriorPower.map 1 φ =
          φ ∘ₗ (exteriorPower.oneEquiv P.Ring F).toLinearMap) _
  have hsmul : P.ker • syzygySubmodule P j ≤ Submodule.comap φ (P.ker • syzygySubmodule P j') :=
    Submodule.smul_le.mpr fun _ ha _ hw ↦ by
      rw [Submodule.mem_comap, map_smul]
      exact Submodule.smul_mem_smul ha
        (by rw [mem_syzygySubmodule_iff, ← LinearMap.comp_apply, hφ]; exact hw)
  have hrel : reducedSyzygyRel P j ≤ Submodule.comap φU (reducedSyzygyRel P j') := fun _ hu ↦
    (sup_le (hkosz.trans (Submodule.comap_mono le_sup_left))
      (hsmul.trans (Submodule.comap_mono le_sup_right))) hu
  let linP := Submodule.mapQ (reducedSyzygyRel P j) (reducedSyzygyRel P j') φU hrel
  { toFun := linP, map_add' := linP.map_add, map_smul' := fun b z ↦ linP.map_smul (P.σ b) z }

/-- Evaluation of `reducedSyzygyMap P φ hφ` on a quotient generator `ReducedSyzygy.mk P j u`. -/
@[simp, grind =]
theorem reducedSyzygyMap_mk (φ : F →ₗ[P.Ring] F') (hφ : j' ∘ₗ φ = j) (u : syzygySubmodule P j) :
    reducedSyzygyMap P φ hφ (ReducedSyzygy.mk P j u) =
      ReducedSyzygy.mk P j' ⟨φ u.1, by
        rw [mem_syzygySubmodule_iff, ← LinearMap.comp_apply, hφ]; exact u.2⟩ := by rfl

/-- The identity lift induces the identity map on `ReducedSyzygy P j`. -/
@[simp]
theorem reducedSyzygyMap_id :
    reducedSyzygyMap P (LinearMap.id : F →ₗ[P.Ring] F) (LinearMap.comp_id j) = LinearMap.id := by
  ext z; obtain ⟨u, rfl⟩ := ReducedSyzygy.mk_surjective P j z; simp

/-- Functoriality of `reducedSyzygyMap` under composition of lifts. -/
theorem reducedSyzygyMap_comp {F'' : Type*} [AddCommGroup F''] [Module P.Ring F'']
    {j'' : F'' →ₗ[P.Ring] P.ker} (φ : F →ₗ[P.Ring] F') (hφ : j' ∘ₗ φ = j)
    (ψ : F' →ₗ[P.Ring] F'') (hψ : j'' ∘ₗ ψ = j') :
    reducedSyzygyMap P (ψ ∘ₗ φ) (by rw [← LinearMap.comp_assoc, hψ, hφ]) =
      reducedSyzygyMap P ψ hψ ∘ₗ reducedSyzygyMap P φ hφ := by
  ext z; obtain ⟨u, rfl⟩ := ReducedSyzygy.mk_surjective P j z; simp

/-- Compatibility of `reducedSyzygyMap` with `lsDiffTwo`. -/
theorem lsDiffTwo_comp_reducedSyzygyMap (φ : F →ₗ[P.Ring] F') (hφ : j' ∘ₗ φ = j) :
    lsDiffTwo P j' ∘ₗ reducedSyzygyMap P φ hφ = φ.baseChange B ∘ₗ lsDiffTwo P j := by
  ext z; obtain ⟨u, rfl⟩ := ReducedSyzygy.mk_surjective P j z; simp

/-- Compatibility of `φ.baseChange B` with `lsDiffOne`. -/
theorem lsDiffOne_comp_baseChange (φ : F →ₗ[P.Ring] F') (hφ : j' ∘ₗ φ = j) :
    lsDiffOne P j' ∘ₗ φ.baseChange B = lsDiffOne P j := by
  ext x
  simp only [LinearMap.comp_apply, AlgebraTensorModule.curry_apply, curry_apply,
    LinearMap.coe_restrictScalars, LinearMap.baseChange_tmul, lsDiffOne_tmul]
  rw [show j' (φ x) = j x from congr($hφ x)]

/-- Given two lifts `φ₁, φ₂ : F →ₗ[P.Ring] F'` of `j` along `j'`, their difference `φ₁ - φ₂`
lands in `U(j')` and descends to a `B`-linear homotopy component
`B ⊗[P.Ring] F →ₗ[B] ReducedSyzygy P j'`. -/
def lsHomotopyComponent (φ₁ φ₂ : F →ₗ[P.Ring] F') (hφ₁ : j' ∘ₗ φ₁ = j) (hφ₂ : j' ∘ₗ φ₂ = j) :
    B ⊗[P.Ring] F →ₗ[B] ReducedSyzygy P j' :=
  LinearMap.liftBaseChange B <| ReducedSyzygy.mk P j' ∘ₗ
    (φ₁ - φ₂).codRestrict (syzygySubmodule P j') fun x ↦ by
      rw [mem_syzygySubmodule_iff, LinearMap.sub_apply, map_sub,
        ← LinearMap.comp_apply, ← LinearMap.comp_apply, hφ₁, hφ₂, sub_self]

/-- Evaluation of `lsHomotopyComponent P φ₁ φ₂ hφ₁ hφ₂` on a pure tensor `b ⊗ₜ x`. -/
@[simp, grind =]
theorem lsHomotopyComponent_tmul (φ₁ φ₂ : F →ₗ[P.Ring] F')
    (hφ₁ : j' ∘ₗ φ₁ = j) (hφ₂ : j' ∘ₗ φ₂ = j) (b : B) (x : F) :
    lsHomotopyComponent P φ₁ φ₂ hφ₁ hφ₂ (b ⊗ₜ x) =
      b • ReducedSyzygy.mk P j' ⟨φ₁ x - φ₂ x, by
        rw [mem_syzygySubmodule_iff, map_sub, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
          hφ₁, hφ₂, sub_self]⟩ := by rfl

/-- Degree-one chain homotopy equation `∂₂' ∘ h₁ = (1 ⊗ φ₁) - (1 ⊗ φ₂)`. -/
theorem lsDiffTwo_comp_lsHomotopyComponent (φ₁ φ₂ : F →ₗ[P.Ring] F')
    (hφ₁ : j' ∘ₗ φ₁ = j) (hφ₂ : j' ∘ₗ φ₂ = j) :
    lsDiffTwo P j' ∘ₗ lsHomotopyComponent P φ₁ φ₂ hφ₁ hφ₂ =
      φ₁.baseChange B - φ₂.baseChange B := by ext x; simp [tmul_sub]

/-- Degree-two chain homotopy equation `h₁ ∘ ∂₂ = φ̄₁ - φ̄₂`. -/
theorem lsHomotopyComponent_comp_lsDiffTwo (φ₁ φ₂ : F →ₗ[P.Ring] F')
    (hφ₁ : j' ∘ₗ φ₁ = j) (hφ₂ : j' ∘ₗ φ₂ = j) :
    lsHomotopyComponent P φ₁ φ₂ hφ₁ hφ₂ ∘ₗ lsDiffTwo P j =
      reducedSyzygyMap P φ₁ hφ₁ - reducedSyzygyMap P φ₂ hφ₂ := by
  ext z; obtain ⟨u, rfl⟩ := ReducedSyzygy.mk_surjective P j z
  simp only [LinearMap.comp_apply, lsDiffTwo_mk, lsHomotopyComponent_tmul, one_smul,
    LinearMap.sub_apply, reducedSyzygyMap_mk, ← map_sub]; rfl

/-- Restricted `B`-linear map `ker(lsDiffTwo P j) →ₗ[B] ker(lsDiffTwo P j')` from a lift `φ`. -/
def kerLsDiffTwoMap (φ : F →ₗ[P.Ring] F') (hφ : j' ∘ₗ φ = j) :
    LinearMap.ker (lsDiffTwo P j) →ₗ[B] LinearMap.ker (lsDiffTwo P j') :=
  ((reducedSyzygyMap P φ hφ).comp (LinearMap.ker (lsDiffTwo P j)).subtype).codRestrict
    (LinearMap.ker (lsDiffTwo P j')) fun z ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
        ← LinearMap.comp_apply, lsDiffTwo_comp_reducedSyzygyMap P φ hφ,
        LinearMap.comp_apply, z.2, map_zero]

/-- Underlying `ReducedSyzygy P j'` value of `kerLsDiffTwoMap P φ hφ z`. -/
@[simp, grind =]
theorem coe_kerLsDiffTwoMap (φ : F →ₗ[P.Ring] F') (hφ : j' ∘ₗ φ = j)
    (z : LinearMap.ker (lsDiffTwo P j)) :
    (kerLsDiffTwoMap P φ hφ z : ReducedSyzygy P j') = reducedSyzygyMap P φ hφ z.1 := by rfl

/-- Any two lifts `φ₁, φ₂ : F →ₗ[P.Ring] F'` satisfying `j' ∘ₗ φ₁ = j = j' ∘ₗ φ₂` induce the
exact same `B`-linear map on `ker(lsDiffTwo P j)` (and hence on `H₂(T_•)`). -/
theorem kerLsDiffTwoMap_eq (φ₁ φ₂ : F →ₗ[P.Ring] F')
    (hφ₁ : j' ∘ₗ φ₁ = j) (hφ₂ : j' ∘ₗ φ₂ = j) :
    kerLsDiffTwoMap P φ₁ hφ₁ = kerLsDiffTwoMap P φ₂ hφ₂ := by
  ext z
  rw [coe_kerLsDiffTwoMap, coe_kerLsDiffTwoMap, ← sub_eq_zero, ← LinearMap.sub_apply,
    ← lsHomotopyComponent_comp_lsDiffTwo P φ₁ φ₂ hφ₁ hφ₂, LinearMap.comp_apply, z.2, map_zero]

/-- The identity lift induces the identity map on `LinearMap.ker (lsDiffTwo P j)`. -/
@[simp]
theorem kerLsDiffTwoMap_id :
    kerLsDiffTwoMap P (LinearMap.id : F →ₗ[P.Ring] F) (LinearMap.comp_id j) = LinearMap.id := by
  ext z; simp

/-- Functoriality of `kerLsDiffTwoMap` under composition of lifts. -/
theorem kerLsDiffTwoMap_comp {F'' : Type*} [AddCommGroup F''] [Module P.Ring F'']
    {j'' : F'' →ₗ[P.Ring] P.ker} (φ : F →ₗ[P.Ring] F') (hφ : j' ∘ₗ φ = j)
    (ψ : F' →ₗ[P.Ring] F'') (hψ : j'' ∘ₗ ψ = j') :
    kerLsDiffTwoMap P (ψ ∘ₗ φ) (by rw [← LinearMap.comp_assoc, hψ, hφ]) =
      kerLsDiffTwoMap P ψ hψ ∘ₗ kerLsDiffTwoMap P φ hφ := by
  ext z; simp only [LinearMap.comp_apply, coe_kerLsDiffTwoMap]
  exact congr($(reducedSyzygyMap_comp P φ hφ ψ hψ) z.1)

/-- Canonical lift-independent `B`-linear isomorphism `ker(lsDiffTwo P j) ≃ₗ[B] ker(lsDiffTwo P j')`
between any two projective relation presentations `(F, j)` and `(F', j')` of `P.ker`, valid across
arbitrary module universes `w₁, w₂`. -/
def kerLsDiffTwoEquiv [Module.Projective P.Ring F] [Module.Projective P.Ring F']
    (hj : Function.Surjective j) (hj' : Function.Surjective j') :
    LinearMap.ker (lsDiffTwo P j) ≃ₗ[B] LinearMap.ker (lsDiffTwo P j') := by
  have hex₁ := Module.projective_lifting_property j' j hj'
  have hex₂ := Module.projective_lifting_property j j' hj
  refine LinearEquiv.ofLinearMap (kerLsDiffTwoMap P hex₁.choose hex₁.choose_spec)
    (kerLsDiffTwoMap P hex₂.choose hex₂.choose_spec) ?_ ?_
  · rw [← kerLsDiffTwoMap_comp, kerLsDiffTwoMap_eq P _ LinearMap.id _ (LinearMap.comp_id j'),
      kerLsDiffTwoMap_id]
  · rw [← kerLsDiffTwoMap_comp, kerLsDiffTwoMap_eq P _ LinearMap.id _ (LinearMap.comp_id j),
      kerLsDiffTwoMap_id]

/-- Independence of the projective lift: for any lift `φ` of `j` along `j'`, `kerLsDiffTwoEquiv`
agrees with `kerLsDiffTwoMap P φ hφ`. -/
theorem kerLsDiffTwoEquiv_toLinearMap [Module.Projective P.Ring F] [Module.Projective P.Ring F']
    (hj : Function.Surjective j) (hj' : Function.Surjective j')
    (φ : F →ₗ[P.Ring] F') (hφ : j' ∘ₗ φ = j) :
    (kerLsDiffTwoEquiv P hj hj').toLinearMap = kerLsDiffTwoMap P φ hφ :=
  kerLsDiffTwoMap_eq P _ φ _ hφ

/-- Pointwise evaluation of `kerLsDiffTwoEquiv` via any projective lift `φ`. -/
theorem kerLsDiffTwoEquiv_apply [Module.Projective P.Ring F] [Module.Projective P.Ring F']
    (hj : Function.Surjective j) (hj' : Function.Surjective j')
    (φ : F →ₗ[P.Ring] F') (hφ : j' ∘ₗ φ = j) (z : LinearMap.ker (lsDiffTwo P j)) :
    kerLsDiffTwoEquiv P hj hj' z = kerLsDiffTwoMap P φ hφ z :=
  LinearMap.congr_fun (kerLsDiffTwoEquiv_toLinearMap P hj hj' φ hφ) z

end FunctorialityAndHomotopy

section ChainHomotopyEquiv

universe u v
variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
variable (P : _root_.Algebra.Extension.{v} R B)
variable {F F' : Type v} [AddCommGroup F] [Module P.Ring F] [AddCommGroup F'] [Module P.Ring F']
variable {j : F →ₗ[P.Ring] P.ker} {j' : F' →ₗ[P.Ring] P.ker}

/-- A `P.Ring`-linear lift `φ : F →ₗ[P.Ring] F'` satisfying `j' ∘ₗ φ = j` induces a chain map
`lichtenbaumSchlessingerComplex P j ⟶ lichtenbaumSchlessingerComplex P j'`. -/
def lichtenbaumSchlessingerMap (φ : F →ₗ[P.Ring] F') (hφ : j' ∘ₗ φ = j) :
    lichtenbaumSchlessingerComplex P j ⟶ lichtenbaumSchlessingerComplex P j' :=
  lengthTwoMap (lsDiffTwo P j) (lsDiffOne P j) (lsDiffOne_comp_lsDiffTwo P j)
    (lsDiffTwo P j') (lsDiffOne P j') (lsDiffOne_comp_lsDiffTwo P j')
    LinearMap.id (φ.baseChange B) (reducedSyzygyMap P φ hφ)
    (by rw [LinearMap.id_comp]; exact lsDiffOne_comp_baseChange P φ hφ)
    (lsDiffTwo_comp_reducedSyzygyMap P φ hφ)

/-- Degree-zero component of `lichtenbaumSchlessingerMap P φ hφ`. -/
theorem lichtenbaumSchlessingerMap_f_zero (φ : F →ₗ[P.Ring] F') (hφ : j' ∘ₗ φ = j) :
    (lichtenbaumSchlessingerMap P φ hφ).f 0 =
      (lichtenbaumSchlessingerComplexXIso P j 0).hom ≫
        (lichtenbaumSchlessingerComplexXIso P j' 0).inv := by
  simp [lichtenbaumSchlessingerMap, lengthTwoMap, lengthTwoTermHom,
    lichtenbaumSchlessingerComplexXIso]
  rfl

/-- Degree-one component of `lichtenbaumSchlessingerMap P φ hφ`. -/
theorem lichtenbaumSchlessingerMap_f_one (φ : F →ₗ[P.Ring] F') (hφ : j' ∘ₗ φ = j) :
    (lichtenbaumSchlessingerMap P φ hφ).f 1 =
      (lichtenbaumSchlessingerComplexXIso P j 1).hom ≫ ModuleCat.ofHom (φ.baseChange B) ≫
        (lichtenbaumSchlessingerComplexXIso P j' 1).inv := by rfl

/-- Degree-two component of `lichtenbaumSchlessingerMap P φ hφ`. -/
theorem lichtenbaumSchlessingerMap_f_two (φ : F →ₗ[P.Ring] F') (hφ : j' ∘ₗ φ = j) :
    (lichtenbaumSchlessingerMap P φ hφ).f 2 =
      (lichtenbaumSchlessingerComplexXIso P j 2).hom ≫ ModuleCat.ofHom (reducedSyzygyMap P φ hφ) ≫
        (lichtenbaumSchlessingerComplexXIso P j' 2).inv := by rfl

/-- Any two `P.Ring`-linear lifts `φ₁, φ₂ : F →ₗ[P.Ring] F'` satisfying `j' ∘ₗ φ₁ = j = j' ∘ₗ φ₂`
induce chain-homotopic morphisms of Lichtenbaum–Schlessinger complexes. -/
def lichtenbaumSchlessingerHomotopy (φ₁ φ₂ : F →ₗ[P.Ring] F')
    (hφ₁ : j' ∘ₗ φ₁ = j) (hφ₂ : j' ∘ₗ φ₂ = j) :
    Homotopy (lichtenbaumSchlessingerMap P φ₁ hφ₁) (lichtenbaumSchlessingerMap P φ₂ hφ₂) :=
  lengthTwoHomotopy (lsDiffTwo P j) (lsDiffOne P j) (lsDiffOne_comp_lsDiffTwo P j)
    (lsDiffTwo P j') (lsDiffOne P j') (lsDiffOne_comp_lsDiffTwo P j')
    (lichtenbaumSchlessingerMap P φ₁ hφ₁) (lichtenbaumSchlessingerMap P φ₂ hφ₂)
    0 (lsHomotopyComponent P φ₁ φ₂ hφ₁ hφ₂)
    (by simp [lichtenbaumSchlessingerMap, lengthTwoMap, lengthTwoTermHom])
    (by simp only [lichtenbaumSchlessingerMap, lengthTwoMap, lengthTwoTermHom, Preadditive.comp_sub,
          Preadditive.sub_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
          Category.comp_id, LinearMap.zero_comp, zero_add,
          lsDiffTwo_comp_lsHomotopyComponent P φ₁ φ₂ hφ₁ hφ₂]; exact ModuleCat.hom_ext rfl)
    (by simp only [lichtenbaumSchlessingerMap, lengthTwoMap, lengthTwoTermHom, Preadditive.comp_sub,
          Preadditive.sub_comp, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
          Category.comp_id, lsHomotopyComponent_comp_lsDiffTwo P φ₁ φ₂ hφ₁ hφ₂]
        exact ModuleCat.hom_ext rfl)

/-- The identity lift induces the identity chain map on `lichtenbaumSchlessingerComplex P j`. -/
@[simp]
theorem lichtenbaumSchlessingerMap_id :
    lichtenbaumSchlessingerMap P (LinearMap.id : F →ₗ[P.Ring] F) (LinearMap.comp_id j) =
      𝟙 (lichtenbaumSchlessingerComplex P j) := by
  ext (_ | _ | _ | n) : 1
  iterate 3
    simp [lichtenbaumSchlessingerMap, lengthTwoMap, lengthTwoTermHom,
      lichtenbaumSchlessingerComplex]
  exact ((ModuleCat.isZero_of_subsingleton (ModuleCat.of B PUnit)).of_iso
      (lichtenbaumSchlessingerComplexXIso P j (n + 3))).eq_of_src _ _

/-- Functoriality of `lichtenbaumSchlessingerMap` under composition of lifts. -/
theorem lichtenbaumSchlessingerMap_comp {F'' : Type v} [AddCommGroup F''] [Module P.Ring F'']
    {j'' : F'' →ₗ[P.Ring] P.ker} (φ : F →ₗ[P.Ring] F') (hφ : j' ∘ₗ φ = j)
    (ψ : F' →ₗ[P.Ring] F'') (hψ : j'' ∘ₗ ψ = j') :
    lichtenbaumSchlessingerMap P (ψ ∘ₗ φ) (by rw [← LinearMap.comp_assoc, hψ, hφ]) =
      lichtenbaumSchlessingerMap P φ hφ ≫ lichtenbaumSchlessingerMap P ψ hψ := by
  ext n : 1
  rw [HomologicalComplex.comp_f]
  rcases n with _ | _ | _ | n
  · dsimp only [lichtenbaumSchlessingerComplex, lichtenbaumSchlessingerMap, lengthTwoMap,
      lengthTwoTermHom]; simp
  · dsimp only [lichtenbaumSchlessingerComplex, lichtenbaumSchlessingerMap, lengthTwoMap,
      lengthTwoTermHom]; rw [LinearMap.baseChange_comp, ModuleCat.ofHom_comp]; simp
  · dsimp only [lichtenbaumSchlessingerComplex, lichtenbaumSchlessingerMap, lengthTwoMap,
      lengthTwoTermHom]; rw [reducedSyzygyMap_comp P φ hφ ψ hψ, ModuleCat.ofHom_comp]; simp
  · exact ((ModuleCat.isZero_of_subsingleton (ModuleCat.of B PUnit)).of_iso
      (lichtenbaumSchlessingerComplexXIso P j (n + 3))).eq_of_src _ _

/-- For any two projective relation presentations `(F, j)` and `(F', j')` of `P.ker`, the
Lichtenbaum–Schlessinger complexes `T_•(P, F, j)` and `T_•(P, F', j')` are chain homotopy
equivalent. -/
def lichtenbaumSchlessingerHomotopyEquiv [Module.Projective P.Ring F] [Module.Projective P.Ring F']
    (hj : Function.Surjective j) (hj' : Function.Surjective j') :
    HomotopyEquiv (lichtenbaumSchlessingerComplex P j) (lichtenbaumSchlessingerComplex P j') :=
  let hex₁ := Module.projective_lifting_property j' j hj'
  let hex₂ := Module.projective_lifting_property j j' hj
  { hom := lichtenbaumSchlessingerMap P hex₁.choose hex₁.choose_spec
    inv := lichtenbaumSchlessingerMap P hex₂.choose hex₂.choose_spec
    homotopyHomInvId := (Homotopy.ofEq (lichtenbaumSchlessingerMap_comp P _ _ _ _).symm).trans
      ((lichtenbaumSchlessingerHomotopy P _ LinearMap.id _ (LinearMap.comp_id j)).trans
        (Homotopy.ofEq (lichtenbaumSchlessingerMap_id P)))
    homotopyInvHomId := (Homotopy.ofEq (lichtenbaumSchlessingerMap_comp P _ _ _ _).symm).trans
      ((lichtenbaumSchlessingerHomotopy P _ LinearMap.id _ (LinearMap.comp_id j')).trans
        (Homotopy.ofEq (lichtenbaumSchlessingerMap_id P))) }

/-- Canonical lift-independent `B`-linear isomorphism between the second homology modules of any
two projective relation presentations `(F, j)` and `(F', j')` of `P.ker`. -/
def lichtenbaumSchlessingerHomologyTwoCongr
    [Module.Projective P.Ring F] [Module.Projective P.Ring F']
    (hj : Function.Surjective j) (hj' : Function.Surjective j') :
    (lichtenbaumSchlessingerComplex P j).homology 2 ≃ₗ[B]
      (lichtenbaumSchlessingerComplex P j').homology 2 :=
  (lichtenbaumSchlessingerHomologyTwoEquiv P j).trans
    ((kerLsDiffTwoEquiv P hj hj').trans (lichtenbaumSchlessingerHomologyTwoEquiv P j').symm)

/-- The canonical isomorphism `lichtenbaumSchlessingerHomologyTwoCongr` agrees with the map induced
on `H₂` by `lichtenbaumSchlessingerMap P φ hφ` for *every* projective lift `φ`. -/
theorem lichtenbaumSchlessingerHomologyTwoCongr_eq_homologyMap
    [Module.Projective P.Ring F] [Module.Projective P.Ring F']
    (hj : Function.Surjective j) (hj' : Function.Surjective j')
    (φ : F →ₗ[P.Ring] F') (hφ : j' ∘ₗ φ = j)
    (z : (lichtenbaumSchlessingerComplex P j).homology 2) :
    lichtenbaumSchlessingerHomologyTwoCongr P hj hj' z =
      (HomologicalComplex.homologyMap (lichtenbaumSchlessingerMap P φ hφ) 2).hom z := by
  apply (lichtenbaumSchlessingerHomologyTwoEquiv P j').injective
  obtain ⟨x, rfl⟩ := (lichtenbaumSchlessingerHomologyTwoEquiv P j).symm.surjective z
  have hnat := lengthTwoHomologyTwoEquiv_naturality
    (lsDiffTwo P j) (lsDiffOne P j) (lsDiffOne_comp_lsDiffTwo P j)
    (lsDiffTwo P j') (lsDiffOne P j') (lsDiffOne_comp_lsDiffTwo P j')
    LinearMap.id (φ.baseChange B) (reducedSyzygyMap P φ hφ)
    (by rw [LinearMap.id_comp]; exact lsDiffOne_comp_baseChange P φ hφ)
    (lsDiffTwo_comp_reducedSyzygyMap P φ hφ) x
  change lichtenbaumSchlessingerHomologyTwoEquiv P j'
      ((lichtenbaumSchlessingerHomologyTwoEquiv P j').symm
        (kerLsDiffTwoEquiv P hj hj'
          (lichtenbaumSchlessingerHomologyTwoEquiv P j
            ((lichtenbaumSchlessingerHomologyTwoEquiv P j).symm x)))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    show kerLsDiffTwoEquiv P hj hj' x = kerLsDiffTwoMap P φ hφ x from
      congr($(kerLsDiffTwoEquiv_toLinearMap P hj hj' φ hφ) x)]
  exact hnat.symm

end ChainHomotopyEquiv

end PaperLib.Algebra.Extension
