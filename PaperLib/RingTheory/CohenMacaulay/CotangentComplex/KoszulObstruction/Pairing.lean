module

public import PaperLib.RingTheory.CohenMacaulay.CotangentComplex.LichtenbaumSchlessinger

/-!
# Kernel Characterization and Antisymmetric Koszul Pairing

For `P : Algebra.Extension R B` (`0 → I → P → B → 0`, `I = P.ker`) and `j : F →ₗ[P.Ring] P.ker`,
this module characterizes `ker(∂₂)` and `H₂(T_•(P, F, j))` as `(U(j) ⊓ I F) / U₀(j)` and constructs
the exact Koszul obstruction sequence
`⋀[B]^2 (I / I²) → (U(j) ⊓ I F) / (I • U(j)) → ker(∂₂) → 0` (and onto `H₂(T_•)`).

## Main declarations

- `PaperLib.Algebra.Extension.kerSmulSyzygySubmodule`,
  `PaperLib.Algebra.Extension.torSyzygyRel`,
  `PaperLib.Algebra.Extension.TorSyzygy`,
  `PaperLib.Algebra.Extension.kerSyzygyRel`,
  `PaperLib.Algebra.Extension.KerSyzygyQuot`,
  `PaperLib.Algebra.Extension.kerSyzygyQuotEquivQuotient`:
  `U(j) ⊓ I F` and its `B`-module quotients `(U(j) ⊓ I F) / (I • U(j))` and
  `(U(j) ⊓ I F) / U₀(j)`.
- `PaperLib.Algebra.Extension.one_tmul_eq_zero_iff_mem_ker_smul_top`,
  `PaperLib.Algebra.Extension.mk_mem_ker_lsDiffTwo_iff`,
  `PaperLib.Algebra.Extension.kerLsDiffTwoEquivKerSyzygyQuot`,
  `PaperLib.Algebra.Extension.lichtenbaumSchlessingerHomologyTwoEquivKerSyzygyQuot`: kernel and `H₂`
  identifications with `(U(j) ⊓ I F) / U₀(j)`.
- `PaperLib.Algebra.Extension.koszulCotangentPairing`,
  `PaperLib.Algebra.Extension.torSyzygyToKerLsDiffTwo`,
  `PaperLib.Algebra.Extension.torSyzygyToHomologyTwo`,
  `PaperLib.Algebra.Extension.exact_koszulCotangentPairing_torSyzygyToKerLsDiffTwo`,
  `PaperLib.Algebra.Extension.exact_koszulCotangentPairing_torSyzygyToHomologyTwo`: antisymmetric
  Koszul pairing and right-exact Koszul obstruction sequences.

## References

- S. Lichtenbaum, M. Schlessinger, *The Cotangent Complex of a Morphism*, Trans. Amer. Math. Soc.
  128 (1967), 41–70, DOI: `10.1090/s0002-9947-1967-0209339-1`.
- L. Illusie, *Complexe Cotangent et Déformations I*, Lecture Notes in Mathematics 239, Springer,
  1971, DOI: `10.1007/bfb0059052`.
- M. André, *Homologie des algèbres commutatives*, Grundlehren der mathematischen Wissenschaften
  206, Springer, 1974, DOI: `10.1007/978-3-642-51449-4`.
- D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer, 1995, DOI: `10.1007/978-1-4612-5350-1`.
-/

public noncomputable section

open _root_.TensorProduct
open scoped Pointwise

namespace PaperLib.Algebra.Extension

open _root_.Algebra.Extension

/-! ### 1. Kernel characterization and the antisymmetric Koszul pairing -/

section KoszulPairing

universe w u v w'
variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
variable (P : _root_.Algebra.Extension.{w} R B)
variable {F : Type w'} [AddCommGroup F] [Module P.Ring F] (j : F →ₗ[P.Ring] P.ker)

/-- The submodule `U(j) ⊓ (P.ker • ⊤) ⊆ F` of first syzygies with coefficients in `I = P.ker`. -/
def kerSmulSyzygySubmodule : Submodule P.Ring F :=
  syzygySubmodule P j ⊓ (P.ker • ⊤ : Submodule P.Ring F)

/-- Definitional equation for `kerSmulSyzygySubmodule P j` as `U(j) ⊓ (P.ker • ⊤)`. -/
theorem kerSmulSyzygySubmodule_def :
    kerSmulSyzygySubmodule P j = syzygySubmodule P j ⊓ (P.ker • ⊤ : Submodule P.Ring F) := by rfl

/-- Membership characterization for `kerSmulSyzygySubmodule P j`. -/
@[grind =]
theorem mem_kerSmulSyzygySubmodule_iff (u : F) :
    u ∈ kerSmulSyzygySubmodule P j ↔
      u ∈ syzygySubmodule P j ∧ u ∈ (P.ker • ⊤ : Submodule P.Ring F) := Iff.rfl

/-- `P.ker • U(j)` lies inside `U(j) ⊓ (P.ker • ⊤)`. -/
theorem ker_smul_syzygySubmodule_le_kerSmulSyzygySubmodule :
    P.ker • syzygySubmodule P j ≤ kerSmulSyzygySubmodule P j :=
  le_inf (Submodule.smul_le.mpr fun _ _ _ hu ↦ Submodule.smul_mem _ _ hu)
    (Submodule.smul_mono le_rfl le_top)

/-- Every Koszul syzygy in `U₀(j)` lies inside `U(j) ⊓ (P.ker • ⊤)`. -/
theorem koszulSyzygySubmodule_le_kerSmulSyzygySubmodule :
    koszulSyzygySubmodule P j ≤ kerSmulSyzygySubmodule P j :=
  le_inf (koszulSyzygySubmodule_le_syzygySubmodule P j)
    (koszulSyzygySubmodule_le_ker_smul_top P j)

private theorem smul_eq_of_annihilated {M₀ : Type*} [AddCommGroup M₀] [Module P.Ring M₀]
    (hann : ∀ {a : P.Ring}, a ∈ P.ker → ∀ z : M₀, a • z = 0) {r₁ r₂ : P.Ring}
    (h : algebraMap P.Ring B r₁ = algebraMap P.Ring B r₂) (z : M₀) : r₁ • z = r₂ • z := by
  rw [← sub_eq_zero, ← sub_smul]; exact hann (by simp [RingHom.mem_ker, h]) z

/-- Denominator submodule `(P.ker • U(j)).comap (U(j) ⊓ P.ker • ⊤).subtype`. -/
def torSyzygyRel : Submodule P.Ring (kerSmulSyzygySubmodule P j) :=
  (P.ker • syzygySubmodule P j).comap (kerSmulSyzygySubmodule P j).subtype

/-- Characterization of `torSyzygyRel P j` as a submodule comap. -/
theorem torSyzygyRel_eq_comap :
    torSyzygyRel P j =
      (P.ker • syzygySubmodule P j).comap (kerSmulSyzygySubmodule P j).subtype := by rfl

/-- Membership characterization for `torSyzygyRel P j`. -/
@[simp, grind =]
theorem mem_torSyzygyRel_iff (u : kerSmulSyzygySubmodule P j) :
    u ∈ torSyzygyRel P j ↔ u.1 ∈ P.ker • syzygySubmodule P j := Iff.rfl

/-- The quotient `(U(j) ⊓ I F) / (I • U(j))`, equipped with its canonical `B`-module structure. -/
def TorSyzygy : Type w' := kerSmulSyzygySubmodule P j ⧸ torSyzygyRel P j

/-- Additive group structure on `TorSyzygy P j`. -/
instance : AddCommGroup (TorSyzygy P j) :=
  inferInstanceAs (AddCommGroup (kerSmulSyzygySubmodule P j ⧸ torSyzygyRel P j))

/-- Canonical `P.Ring`-module structure on `TorSyzygy P j`. -/
instance : Module P.Ring (TorSyzygy P j) :=
  inferInstanceAs (Module P.Ring (kerSmulSyzygySubmodule P j ⧸ torSyzygyRel P j))

/-- Quotient projection `(U(j) ⊓ I F) →ₗ[P.Ring] TorSyzygy P j`. -/
def TorSyzygy.mk : kerSmulSyzygySubmodule P j →ₗ[P.Ring] TorSyzygy P j := (torSyzygyRel P j).mkQ

/-- Surjectivity of `TorSyzygy.mk P j`. -/
theorem TorSyzygy.mk_surjective : Function.Surjective (TorSyzygy.mk P j) :=
  Submodule.mkQ_surjective (torSyzygyRel P j)

/-- Kernel criterion for `TorSyzygy.mk P j`: `mk u = 0` iff `u.1 ∈ P.ker • U(j)`. -/
@[simp, grind =]
theorem TorSyzygy.mk_eq_zero_iff (u : kerSmulSyzygySubmodule P j) :
    TorSyzygy.mk P j u = 0 ↔ u.1 ∈ P.ker • syzygySubmodule P j :=
  Submodule.Quotient.mk_eq_zero (torSyzygyRel P j)

/-- Every element of `P.ker` annihilates `TorSyzygy P j`. -/
theorem TorSyzygy.smul_eq_zero_of_mem_ker {a : P.Ring} (ha : a ∈ P.ker) (z : TorSyzygy P j) :
    a • z = 0 := by
  obtain ⟨u, rfl⟩ := TorSyzygy.mk_surjective P j z
  rw [← map_smul, TorSyzygy.mk_eq_zero_iff]; exact Submodule.smul_mem_smul ha u.2.1

/-- Canonical `B`-module structure on `TorSyzygy P j` via `P.σ : B → P.Ring`. -/
instance : Module B (TorSyzygy P j) where
  smul b z := (P.σ b : P.Ring) • z
  one_smul z := by
    exact (smul_eq_of_annihilated P (TorSyzygy.smul_eq_zero_of_mem_ker P j) (by simp) z).trans
      (one_smul _ z)
  mul_smul b₁ b₂ z := by
    exact (smul_eq_of_annihilated P (TorSyzygy.smul_eq_zero_of_mem_ker P j) (by simp) z).trans
      (mul_smul _ _ z)
  smul_zero b := by exact smul_zero (P.σ b : P.Ring)
  smul_add b x y := by exact smul_add (P.σ b : P.Ring) x y
  add_smul b₁ b₂ z := by
    exact (smul_eq_of_annihilated P (TorSyzygy.smul_eq_zero_of_mem_ker P j) (by simp) z).trans
      (add_smul _ _ z)
  zero_smul z := by exact TorSyzygy.smul_eq_zero_of_mem_ker P j (by simp [RingHom.mem_ker]) z

/-- Definitional formula for the `B`-scalar action on `TorSyzygy P j` via `P.σ`. -/
@[grind =]
theorem TorSyzygy.b_smul_def (b : B) (z : TorSyzygy P j) : b • z = (P.σ b : P.Ring) • z := by rfl

/-- Scalar tower compatibility between `P.Ring` and `B` on `TorSyzygy P j`. -/
instance : IsScalarTower P.Ring B (TorSyzygy P j) where
  smul_assoc r b z := by
    exact (smul_eq_of_annihilated P (TorSyzygy.smul_eq_zero_of_mem_ker P j)
      (by simp [Algebra.smul_def]) z).trans (mul_smul r (P.σ b) z)

/-- Canonical `P.Ring`-linear identification of `TorSyzygy P j` with the underlying quotient
`(U(j) ⊓ I F) ⧸ (I • U(j))`. -/
def torSyzygyEquivQuotient :
    TorSyzygy P j ≃ₗ[P.Ring]
      (syzygySubmodule P j ⊓ (P.ker • ⊤ : Submodule P.Ring F) : Submodule P.Ring F) ⧸
        (P.ker • syzygySubmodule P j).comap
          (syzygySubmodule P j ⊓ (P.ker • ⊤ : Submodule P.Ring F) :
            Submodule P.Ring F).subtype :=
  LinearEquiv.refl P.Ring _

/-- Action of `torSyzygyEquivQuotient P j` on `TorSyzygy.mk P j u`. -/
@[simp, grind =]
theorem torSyzygyEquivQuotient_apply_mk (u : kerSmulSyzygySubmodule P j) :
    torSyzygyEquivQuotient P j (TorSyzygy.mk P j u) =
      Submodule.Quotient.mk ⟨u.1, (mem_kerSmulSyzygySubmodule_iff P j u.1).mp u.2⟩ := by rfl

/-- Action of `(torSyzygyEquivQuotient P j).symm` on `Submodule.Quotient.mk u`. -/
@[simp, grind =]
theorem torSyzygyEquivQuotient_symm_apply_mk
    (u : (syzygySubmodule P j ⊓ (P.ker • ⊤ : Submodule P.Ring F) : Submodule P.Ring F)) :
    (torSyzygyEquivQuotient P j).symm (Submodule.Quotient.mk u) =
      TorSyzygy.mk P j ⟨u.1, (mem_kerSmulSyzygySubmodule_iff P j u.1).mpr u.2⟩ := by rfl

/-- Denominator submodule `(U₀(j) ⊔ P.ker • U(j)).comap (U(j) ⊓ P.ker • ⊤).subtype`. -/
def kerSyzygyRel : Submodule P.Ring (kerSmulSyzygySubmodule P j) :=
  (koszulSyzygySubmodule P j ⊔ P.ker • syzygySubmodule P j).comap
    (kerSmulSyzygySubmodule P j).subtype

/-- When `j` is surjective, `kerSyzygyRel P j` is the preimage of `U₀(j)`. -/
theorem kerSyzygyRel_eq_comap_of_surjective (hj : Function.Surjective j) :
    kerSyzygyRel P j =
      (koszulSyzygySubmodule P j).comap (kerSmulSyzygySubmodule P j).subtype := by
  rw [kerSyzygyRel, sup_eq_left.mpr (ker_smul_syzygySubmodule_le_koszulSyzygySubmodule P j hj)]

/-- The quotient `(U(j) ⊓ I F) / U₀(j)` with its canonical `B`-module structure. -/
def KerSyzygyQuot : Type w' := kerSmulSyzygySubmodule P j ⧸ kerSyzygyRel P j

/-- Additive group structure on `KerSyzygyQuot P j`. -/
instance : AddCommGroup (KerSyzygyQuot P j) :=
  inferInstanceAs (AddCommGroup (kerSmulSyzygySubmodule P j ⧸ kerSyzygyRel P j))

/-- Canonical `P.Ring`-module structure on `KerSyzygyQuot P j`. -/
instance : Module P.Ring (KerSyzygyQuot P j) :=
  inferInstanceAs (Module P.Ring (kerSmulSyzygySubmodule P j ⧸ kerSyzygyRel P j))

/-- Quotient projection `(U(j) ⊓ I F) →ₗ[P.Ring] KerSyzygyQuot P j`. -/
def KerSyzygyQuot.mk : kerSmulSyzygySubmodule P j →ₗ[P.Ring] KerSyzygyQuot P j :=
  (kerSyzygyRel P j).mkQ

/-- Surjectivity of `KerSyzygyQuot.mk P j`. -/
theorem KerSyzygyQuot.mk_surjective : Function.Surjective (KerSyzygyQuot.mk P j) :=
  Submodule.mkQ_surjective (kerSyzygyRel P j)

/-- Unconditional kernel criterion for `KerSyzygyQuot.mk P j`. -/
theorem KerSyzygyQuot.mk_eq_zero_iff_unconditional (u : kerSmulSyzygySubmodule P j) :
    KerSyzygyQuot.mk P j u = 0 ↔
      u.1 ∈ koszulSyzygySubmodule P j ⊔ P.ker • syzygySubmodule P j :=
  Submodule.Quotient.mk_eq_zero (kerSyzygyRel P j)

/-- When `j` is surjective, `KerSyzygyQuot.mk P j u = 0` iff `u.1 ∈ koszulSyzygySubmodule P j`. -/
@[simp, grind =]
theorem KerSyzygyQuot.mk_eq_zero_iff (hj : Function.Surjective j)
    (u : kerSmulSyzygySubmodule P j) :
    KerSyzygyQuot.mk P j u = 0 ↔ u.1 ∈ koszulSyzygySubmodule P j := by
  rw [mk_eq_zero_iff_unconditional,
    sup_eq_left.mpr (ker_smul_syzygySubmodule_le_koszulSyzygySubmodule P j hj)]

/-- Every element of `P.ker` annihilates `KerSyzygyQuot P j`. -/
theorem KerSyzygyQuot.smul_eq_zero_of_mem_ker {a : P.Ring} (ha : a ∈ P.ker)
    (z : KerSyzygyQuot P j) : a • z = 0 := by
  obtain ⟨u, rfl⟩ := KerSyzygyQuot.mk_surjective P j z
  rw [← map_smul, KerSyzygyQuot.mk_eq_zero_iff_unconditional]
  exact Submodule.mem_sup_right (Submodule.smul_mem_smul ha u.2.1)

/-- Canonical `B`-module structure on `KerSyzygyQuot P j` via `P.σ : B → P.Ring`. -/
instance : Module B (KerSyzygyQuot P j) where
  smul b z := (P.σ b : P.Ring) • z
  one_smul z := by
    exact (smul_eq_of_annihilated P (KerSyzygyQuot.smul_eq_zero_of_mem_ker P j) (by simp) z).trans
      (one_smul _ z)
  mul_smul b₁ b₂ z := by
    exact (smul_eq_of_annihilated P (KerSyzygyQuot.smul_eq_zero_of_mem_ker P j) (by simp) z).trans
      (mul_smul _ _ z)
  smul_zero b := by exact smul_zero (P.σ b : P.Ring)
  smul_add b x y := by exact smul_add (P.σ b : P.Ring) x y
  add_smul b₁ b₂ z := by
    exact (smul_eq_of_annihilated P (KerSyzygyQuot.smul_eq_zero_of_mem_ker P j) (by simp) z).trans
      (add_smul _ _ z)
  zero_smul z := by
    exact KerSyzygyQuot.smul_eq_zero_of_mem_ker P j (by simp [RingHom.mem_ker]) z

/-- Definitional formula for the `B`-scalar action on `KerSyzygyQuot P j` via `P.σ`. -/
@[grind =]
theorem KerSyzygyQuot.b_smul_def (b : B) (z : KerSyzygyQuot P j) :
    b • z = (P.σ b : P.Ring) • z := by rfl

/-- Scalar tower compatibility between `P.Ring` and `B` on `KerSyzygyQuot P j`. -/
instance : IsScalarTower P.Ring B (KerSyzygyQuot P j) where
  smul_assoc r b z := by
    exact (smul_eq_of_annihilated P (KerSyzygyQuot.smul_eq_zero_of_mem_ker P j)
      (by simp [Algebra.smul_def]) z).trans (mul_smul r (P.σ b) z)

/-- When `j` is surjective, `KerSyzygyQuot P j` is canonically `P.Ring`-linearly isomorphic to
`(U(j) ⊓ I F) ⧸ U₀(j)`. -/
def kerSyzygyQuotEquivQuotient (hj : Function.Surjective j) :
    KerSyzygyQuot P j ≃ₗ[P.Ring]
      kerSmulSyzygySubmodule P j ⧸
        (koszulSyzygySubmodule P j).comap (kerSmulSyzygySubmodule P j).subtype :=
  Submodule.quotEquivOfEq _ _ (kerSyzygyRel_eq_comap_of_surjective P j hj)

/-- Action of `kerSyzygyQuotEquivQuotient P j hj` on `KerSyzygyQuot.mk P j u`. -/
@[simp, grind =]
theorem kerSyzygyQuotEquivQuotient_apply_mk (hj : Function.Surjective j)
    (u : kerSmulSyzygySubmodule P j) :
    kerSyzygyQuotEquivQuotient P j hj (KerSyzygyQuot.mk P j u) =
      Submodule.Quotient.mk u := by rfl

/-- Action of `(kerSyzygyQuotEquivQuotient P j hj).symm` on `Submodule.Quotient.mk u`. -/
@[simp, grind =]
theorem kerSyzygyQuotEquivQuotient_symm_apply_mk (hj : Function.Surjective j)
    (u : kerSmulSyzygySubmodule P j) :
    (kerSyzygyQuotEquivQuotient P j hj).symm (Submodule.Quotient.mk u) =
      KerSyzygyQuot.mk P j u := by rfl

/-- For a `P.Ring`-module `M`, `(1 : B) ⊗ₜ[P.Ring] m = 0` in `B ⊗[P.Ring] M` iff `m ∈ P.ker • ⊤`. -/
theorem one_tmul_eq_zero_iff_mem_ker_smul_top {M : Type*} [AddCommGroup M] [Module P.Ring M]
    (m : M) : ((1 : B) ⊗ₜ[P.Ring] m) = 0 ↔ m ∈ (P.ker • ⊤ : Submodule P.Ring M) := by
  let eR : P.Ring ⧸ P.ker ≃+* B := RingHom.quotientKerEquivOfSurjective P.algebraMap_surjective
  let eL : (P.Ring ⧸ P.ker) ≃ₗ[P.Ring] B :=
    { eR with
      map_smul' r x := by
        change eR (Ideal.Quotient.mk P.ker r * x) = r • eR x
        rw [map_mul, RingHom.quotientKerEquivOfSurjective_apply_mk, Algebra.smul_def] }
  rw [← ((_root_.TensorProduct.congr eL.symm (LinearEquiv.refl P.Ring M)).trans
      (TensorProduct.quotTensorEquivQuotSMul M P.ker)).map_eq_zero_iff]
  change (TensorProduct.quotTensorEquivQuotSMul M P.ker) (eL.symm 1 ⊗ₜ[P.Ring] m) = 0 ↔ _
  rw [show eL.symm 1 = 1 from eL.injective ((eL.apply_symm_apply 1).trans (map_one eR).symm),
    TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, Submodule.Quotient.mk_eq_zero]

/-- A reduced syzygy `ReducedSyzygy.mk P j u` lies in `ker(∂₂)` iff `u.1 ∈ P.ker • ⊤`. -/
@[grind =]
theorem mk_mem_ker_lsDiffTwo_iff (u : syzygySubmodule P j) :
    ReducedSyzygy.mk P j u ∈ LinearMap.ker (lsDiffTwo P j) ↔
      u.1 ∈ (P.ker • ⊤ : Submodule P.Ring F) := by
  rw [LinearMap.mem_ker, lsDiffTwo_mk, one_tmul_eq_zero_iff_mem_ker_smul_top]

private def kerSmulToKerLsDiffTwo :
    kerSmulSyzygySubmodule P j →ₗ[P.Ring] LinearMap.ker (lsDiffTwo P j) :=
  (ReducedSyzygy.mk P j ∘ₗ Submodule.inclusion inf_le_left).codRestrict
    ((LinearMap.ker (lsDiffTwo P j)).restrictScalars P.Ring) fun u ↦ by
      rw [Submodule.restrictScalars_mem, LinearMap.comp_apply, mk_mem_ker_lsDiffTwo_iff]
      exact u.2.2

/-- Canonical `B`-linear isomorphism `ker(∂₂) ≃ₗ[B] (U(j) ⊓ I F) / U₀(j)`. -/
def kerLsDiffTwoEquivKerSyzygyQuot :
    LinearMap.ker (lsDiffTwo P j) ≃ₗ[B] KerSyzygyQuot P j := by
  let toKerP : KerSyzygyQuot P j →ₗ[P.Ring] LinearMap.ker (lsDiffTwo P j) :=
    Submodule.liftQ (kerSyzygyRel P j) (kerSmulToKerLsDiffTwo P j) fun u hu ↦
      Subtype.ext ((ReducedSyzygy.mk_eq_zero_iff_unconditional P j ⟨u.1, u.2.1⟩).mpr hu)
  refine ((LinearEquiv.ofBijective toKerP
    ⟨(injective_iff_map_eq_zero _).mpr fun z hz ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩).extendScalarsOfSurjective
      P.algebraMap_surjective).symm
  · obtain ⟨u, rfl⟩ := KerSyzygyQuot.mk_surjective P j z
    exact (Submodule.Quotient.mk_eq_zero (kerSyzygyRel P j)).mpr
      ((ReducedSyzygy.mk_eq_zero_iff_unconditional P j ⟨u.1, u.2.1⟩).mp (congrArg Subtype.val hz))
  · obtain ⟨u, rfl⟩ := ReducedSyzygy.mk_surjective P j z
    exact ⟨KerSyzygyQuot.mk P j ⟨u.1, u.2, (mk_mem_ker_lsDiffTwo_iff P j u).mp hz⟩, rfl⟩

/-- Underlying `ReducedSyzygy P j` value of `(kerLsDiffTwoEquivKerSyzygyQuot P j).symm` on
`KerSyzygyQuot.mk P j u`. -/
@[simp, grind =]
theorem kerLsDiffTwoEquivKerSyzygyQuot_symm_mk (u : kerSmulSyzygySubmodule P j) :
    ((kerLsDiffTwoEquivKerSyzygyQuot P j).symm (KerSyzygyQuot.mk P j u) : ReducedSyzygy P j) =
      ReducedSyzygy.mk P j ⟨u.1, ((mem_kerSmulSyzygySubmodule_iff P j u.1).mp u.2).1⟩ := by rfl

/-- Forward evaluation of `kerLsDiffTwoEquivKerSyzygyQuot P j` on a reduced syzygy in `ker(∂₂)`. -/
@[simp, grind =]
theorem kerLsDiffTwoEquivKerSyzygyQuot_apply_mk (u : kerSmulSyzygySubmodule P j) :
    kerLsDiffTwoEquivKerSyzygyQuot P j
      ⟨ReducedSyzygy.mk P j ⟨u.1, ((mem_kerSmulSyzygySubmodule_iff P j u.1).mp u.2).1⟩,
        (mk_mem_ker_lsDiffTwo_iff P j _).mpr
          ((mem_kerSmulSyzygySubmodule_iff P j u.1).mp u.2).2⟩ =
      KerSyzygyQuot.mk P j u := by
  apply (kerLsDiffTwoEquivKerSyzygyQuot P j).symm.injective
  apply Subtype.ext
  simp

/-- Canonical `B`-linear surjection `(U(j) ⊓ I F) / (I • U(j)) →ₗ[B] ker(∂₂)`. -/
def torSyzygyToKerLsDiffTwo : TorSyzygy P j →ₗ[B] LinearMap.ker (lsDiffTwo P j) := by
  let linP : TorSyzygy P j →ₗ[P.Ring] LinearMap.ker (lsDiffTwo P j) :=
    Submodule.liftQ (torSyzygyRel P j) (kerSmulToKerLsDiffTwo P j) fun u hu ↦
      Subtype.ext ((ReducedSyzygy.mk_eq_zero_iff_unconditional P j ⟨u.1, u.2.1⟩).mpr
        (Submodule.mem_sup_right hu))
  exact linP.extendScalarsOfSurjective P.algebraMap_surjective

/-- Underlying `ReducedSyzygy P j` value of `torSyzygyToKerLsDiffTwo P j` on
`TorSyzygy.mk P j u`. -/
@[simp, grind =]
theorem coe_torSyzygyToKerLsDiffTwo_mk (u : kerSmulSyzygySubmodule P j) :
    (torSyzygyToKerLsDiffTwo P j (TorSyzygy.mk P j u) : ReducedSyzygy P j) =
      ReducedSyzygy.mk P j ⟨u.1, ((mem_kerSmulSyzygySubmodule_iff P j u.1).mp u.2).1⟩ := by rfl

/-- Surjectivity of `(U(j) ⊓ I F) / (I • U(j)) →ₗ[B] ker(∂₂)`. -/
theorem torSyzygyToKerLsDiffTwo_surjective :
    Function.Surjective (torSyzygyToKerLsDiffTwo P j) := fun ⟨z, hz⟩ ↦ by
  obtain ⟨u, rfl⟩ := ReducedSyzygy.mk_surjective P j z
  exact ⟨TorSyzygy.mk P j ⟨u.1, u.2, (mk_mem_ker_lsDiffTwo_iff P j u).mp hz⟩,
    Subtype.ext (coe_torSyzygyToKerLsDiffTwo_mk P j _)⟩

/-- When `j` is surjective, `torSyzygyToKerLsDiffTwo P j (TorSyzygy.mk P j u) = 0` iff
`u.1 ∈ koszulSyzygySubmodule P j`. -/
@[simp, grind =]
theorem torSyzygyToKerLsDiffTwo_mk_eq_zero_iff (hj : Function.Surjective j)
    (u : kerSmulSyzygySubmodule P j) :
    torSyzygyToKerLsDiffTwo P j (TorSyzygy.mk P j u) = 0 ↔ u.1 ∈ koszulSyzygySubmodule P j := by
  rw [Subtype.ext_iff, coe_torSyzygyToKerLsDiffTwo_mk, Submodule.coe_zero,
    ReducedSyzygy.mk_eq_zero_iff P j hj]

private def alternatingOfBilinear {R₀ M₀ N₀ : Type*} [CommRing R₀]
    [AddCommGroup M₀] [Module R₀ M₀] [AddCommGroup N₀] [Module R₀ N₀]
    (B₀ : M₀ →ₗ[R₀] M₀ →ₗ[R₀] N₀) (hself : ∀ m, B₀ m m = 0) : M₀ [⋀^Fin 2]→ₗ[R₀] N₀ where
  toFun v := B₀ (v 0) (v 1)
  map_update_add' m i x y := by fin_cases i <;> simp
  map_update_smul' m i r x := by fin_cases i <;> simp
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · have hv' : v 0 = v 1 := hv; change B₀ (v 0) (v 1) = 0; rw [← hv']; exact hself (v 0)
    · have hv' : v 1 = v 0 := hv; change B₀ (v 0) (v 1) = 0; rw [hv']; exact hself (v 0)
    · exact absurd rfl hij

private theorem koszulPair_mem_of_mem_sq (hj : Function.Surjective j)
    {x : F} (hx : (j x : P.Ring) ∈ P.ker ^ 2) (y : F) :
    (j x : P.Ring) • y - (j y : P.Ring) • x ∈ P.ker • syzygySubmodule P j := by
  rw [sq] at hx
  suffices ∃ x' : F, j x' = j x ∧
      (j x : P.Ring) • y - (j y : P.Ring) • x' ∈ P.ker • syzygySubmodule P j by
    obtain ⟨x', hx', hm⟩ := this
    rw [show (j x : P.Ring) • y - (j y : P.Ring) • x =
        (j y : P.Ring) • (x' - x) + ((j x : P.Ring) • y - (j y : P.Ring) • x') by simp [smul_sub]]
    exact add_mem (Submodule.smul_mem_smul (j y).2 (by simp [mem_syzygySubmodule_iff, hx'])) hm
  refine Submodule.smul_induction_on' (p := fun r (hr : r ∈ P.ker * P.ker) ↦
    ∃ x' : F, j x' = ⟨r, Ideal.mul_le_left hr⟩ ∧
      r • y - (j y : P.Ring) • x' ∈ P.ker • syzygySubmodule P j) hx ?_ ?_
  · intro c hc d hd; obtain ⟨w, hw⟩ := hj ⟨d, hd⟩
    refine ⟨c • w, Subtype.ext (by simp [hw, smul_eq_mul]), ?_⟩
    rw [show (c • d) • y - (j y : P.Ring) • (c • w) = c • (d • y - (j y : P.Ring) • w) by
      rw [smul_eq_mul, mul_smul, smul_sub, smul_comm c (j y : P.Ring) w]]
    exact Submodule.smul_mem_smul hc (by
      rw [mem_syzygySubmodule_iff, map_sub, map_smul, map_smul, hw]
      exact Subtype.ext (by simp [smul_eq_mul, mul_comm]))
  · rintro r₁ _ r₂ _ ⟨x₁, hx₁, hm₁⟩ ⟨x₂, hx₂, hm₂⟩
    refine ⟨x₁ + x₂, Subtype.ext (by rw [map_add, AddSubmonoid.coe_add, hx₁, hx₂]), ?_⟩
    rw [show (r₁ + r₂) • y - (j y : P.Ring) • (x₁ + x₂) =
        (r₁ • y - (j y : P.Ring) • x₁) + (r₂ • y - (j y : P.Ring) • x₂) by
      rw [add_smul, smul_add]; abel]
    exact add_mem hm₁ hm₂

private def koszulBilinF : F →ₗ[P.Ring] F →ₗ[P.Ring] TorSyzygy P j :=
  LinearMap.mk₂ P.Ring
    (fun x y ↦ TorSyzygy.mk P j ⟨(j x : P.Ring) • y - (j y : P.Ring) • x,
      koszulSyzygySubmodule_le_kerSmulSyzygySubmodule P j (koszulSyzygyMap_ιMulti_mem P j x y)⟩)
    (fun _ _ _ ↦ by
      rw [← map_add]; congr 1; apply Subtype.ext
      simp only [map_add, Submodule.coe_add, smul_add, add_smul]; abel)
    (fun r _ y ↦ by
      rw [← map_smul]; congr 1; apply Subtype.ext
      simp only [map_smul, SetLike.val_smul, smul_eq_mul, smul_sub, mul_smul,
        smul_comm (j y : P.Ring) r])
    (fun _ _ _ ↦ by
      rw [← map_add]; congr 1; apply Subtype.ext
      simp only [map_add, Submodule.coe_add, smul_add, add_smul]; abel)
    (fun r x _ ↦ by
      rw [← map_smul]; congr 1; apply Subtype.ext
      simp only [map_smul, SetLike.val_smul, smul_eq_mul, smul_sub, mul_smul,
        smul_comm (j x : P.Ring) r])

private def koszulCotangentBilinAux (hj : Function.Surjective j) :
    { bilinCot : P.Cotangent →ₗ[B] P.Cotangent →ₗ[B] TorSyzygy P j //
      ∀ x y : F, bilinCot (Cotangent.mk (j x)) (Cotangent.mk (j y)) = koszulBilinF P j x y } := by
  let πF : F →ₗ[P.Ring] P.Cotangent := Cotangent.mk ∘ₗ j
  have hπF : Function.Surjective πF := Cotangent.mk_surjective.comp hj
  let eqQ : (F ⧸ LinearMap.ker πF) ≃ₗ[P.Ring] P.Cotangent := πF.quotKerEquivOfSurjective hπF
  have heqQ (z : F) : eqQ.symm (πF z) = Submodule.Quotient.mk z :=
    eqQ.injective (eqQ.apply_symm_apply (πF z))
  let bilinF := koszulBilinF P j
  have hker1 (x : F) : LinearMap.ker πF ≤ LinearMap.ker (bilinF x) := fun y hy ↦ by
    have hskew : bilinF x y = -bilinF y x := by
      change TorSyzygy.mk P j _ = -TorSyzygy.mk P j _
      rw [← map_neg]; congr 1; apply Subtype.ext; simp [neg_sub]
    rw [LinearMap.mem_ker, hskew, neg_eq_zero]
    exact (TorSyzygy.mk_eq_zero_iff P j _).mpr
      (koszulPair_mem_of_mem_sq P j hj ((Cotangent.mk_eq_zero_iff (j y)).mp hy) x)
  let step1 (x : F) : P.Cotangent →ₗ[B] TorSyzygy P j :=
    ((Submodule.liftQ (LinearMap.ker πF) (bilinF x) (hker1 x)).comp eqQ.symm.toLinearMap)
      |>.extendScalarsOfSurjective P.algebraMap_surjective
  have hstep1 (x y : F) : step1 x (πF y) = bilinF x y :=
    congrArg (Submodule.liftQ (LinearMap.ker πF) (bilinF x) (hker1 x)) (heqQ y)
  let step1L : F →ₗ[P.Ring] P.Cotangent →ₗ[B] TorSyzygy P j :=
    { toFun := step1
      map_add' x₁ x₂ := by
        ext c; obtain ⟨y, rfl⟩ := hπF c
        rw [LinearMap.add_apply, hstep1, hstep1, hstep1, map_add, LinearMap.add_apply]
      map_smul' r x := by
        ext c; obtain ⟨y, rfl⟩ := hπF c
        rw [RingHom.id_apply, LinearMap.smul_apply, hstep1, hstep1, map_smul,
          LinearMap.smul_apply] }
  have hker2 : LinearMap.ker πF ≤ LinearMap.ker step1L := fun x hx ↦ by
    ext c; obtain ⟨y, rfl⟩ := hπF c; change step1 x (πF y) = 0; rw [hstep1]
    exact (TorSyzygy.mk_eq_zero_iff P j _).mpr
      (koszulPair_mem_of_mem_sq P j hj ((Cotangent.mk_eq_zero_iff (j x)).mp hx) y)
  refine ⟨((Submodule.liftQ (LinearMap.ker πF) step1L hker2).comp eqQ.symm.toLinearMap)
      |>.extendScalarsOfSurjective P.algebraMap_surjective, fun x y ↦
    (congrFun (congrArg DFunLike.coe
      (congrArg (Submodule.liftQ (LinearMap.ker πF) step1L hker2) (heqQ x))) (πF y)).trans
      (hstep1 x y)⟩

/-- The antisymmetric Koszul pairing `κ̄_I : ⋀[B]^2 (I / I²) →ₗ[B] (U(j) ⊓ I F) / (I • U(j))`. -/
def koszulCotangentPairing (hj : Function.Surjective j) :
    ⋀[B]^2 P.Cotangent →ₗ[B] TorSyzygy P j :=
  exteriorPower.alternatingMapLinearEquiv
    (alternatingOfBilinear (koszulCotangentBilinAux P j hj).1 fun c ↦ by
      obtain ⟨a, rfl⟩ := Cotangent.mk_surjective c; obtain ⟨x, rfl⟩ := hj a
      rw [(koszulCotangentBilinAux P j hj).2 x x]
      exact (TorSyzygy.mk_eq_zero_iff P j _).mpr (by simp [sub_self]))

/-- Evaluation of `koszulCotangentPairing P j hj` on `Cotangent.mk (j x) ∧ Cotangent.mk (j y)`. -/
@[simp, grind =]
theorem koszulCotangentPairing_ιMulti_mk_j (hj : Function.Surjective j) (x y : F) :
    koszulCotangentPairing P j hj
        (exteriorPower.ιMulti B 2 ![Cotangent.mk (j x), Cotangent.mk (j y)]) =
      TorSyzygy.mk P j ⟨(j x : P.Ring) • y - (j y : P.Ring) • x,
        koszulSyzygySubmodule_le_kerSmulSyzygySubmodule P j
          (koszulSyzygyMap_ιMulti_mem P j x y)⟩ := by
  rw [koszulCotangentPairing, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  exact (koszulCotangentBilinAux P j hj).2 x y

/-- Evaluation of `koszulCotangentPairing P j hj` on `Cotangent.mk a ∧ Cotangent.mk b` for any lifts
`j x = a`, `j y = b`. -/
theorem koszulCotangentPairing_ιMulti_mk (hj : Function.Surjective j)
    {a b : P.ker} {x y : F} (hx : j x = a) (hy : j y = b) :
    koszulCotangentPairing P j hj
        (exteriorPower.ιMulti B 2 ![Cotangent.mk a, Cotangent.mk b]) =
      TorSyzygy.mk P j ⟨(a : P.Ring) • y - (b : P.Ring) • x, by
        subst hx hy
        exact koszulSyzygySubmodule_le_kerSmulSyzygySubmodule P j
          (koszulSyzygyMap_ιMulti_mem P j x y)⟩ := by
  subst hx hy; exact koszulCotangentPairing_ιMulti_mk_j P j hj x y

/-- Exactness of `⋀[B]^2 (I / I²) →[κ̄_I] (U(j) ⊓ I F) / (I • U(j)) → ker(∂₂)`. -/
theorem exact_koszulCotangentPairing_torSyzygyToKerLsDiffTwo (hj : Function.Surjective j) :
    Function.Exact (koszulCotangentPairing P j hj) (torSyzygyToKerLsDiffTwo P j) := by
  have hcomp : torSyzygyToKerLsDiffTwo P j ∘ₗ koszulCotangentPairing P j hj = 0 := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v ↦ ?_)
    obtain ⟨a, ha⟩ := Cotangent.mk_surjective (v 0); obtain ⟨b, hb⟩ := Cotangent.mk_surjective (v 1)
    obtain ⟨x, rfl⟩ := hj a; obtain ⟨y, rfl⟩ := hj b
    rw [show v = ![Cotangent.mk (j x), Cotangent.mk (j y)] by
        ext i; fin_cases i
        · exact ha.symm
        · exact hb.symm,
      LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
      koszulCotangentPairing_ιMulti_mk_j P j hj x y]
    exact (torSyzygyToKerLsDiffTwo_mk_eq_zero_iff P j hj _).mpr
      (koszulSyzygyMap_ιMulti_mem P j x y)
  refine LinearMap.exact_of_comp_of_mem_range hcomp fun z hz ↦ ?_
  obtain ⟨u, rfl⟩ := TorSyzygy.mk_surjective P j z
  rw [torSyzygyToKerLsDiffTwo_mk_eq_zero_iff P j hj] at hz
  have hspanEq : koszulSyzygySubmodule P j = Submodule.span P.Ring (Set.range fun v : Fin 2 → F ↦
      koszulSyzygyMap P j (exteriorPower.ιMulti P.Ring 2 v)) := by
    rw [koszulSyzygySubmodule_def, ← Submodule.map_top, ← exteriorPower.ιMulti_span P.Ring 2 F,
      LinearMap.map_span, ← Set.range_comp]; rfl
  refine Submodule.span_induction (p := fun w _ ↦ ∀ hw : w ∈ kerSmulSyzygySubmodule P j,
    TorSyzygy.mk P j ⟨w, hw⟩ ∈ LinearMap.range (koszulCotangentPairing P j hj)) ?_
    (fun hw' ↦ by
      rw [show (⟨0, hw'⟩ : kerSmulSyzygySubmodule P j) = 0 from rfl, map_zero]; exact zero_mem _)
    ?_ ?_ (hspanEq ▸ hz) u.2
  · rintro _ ⟨v, rfl⟩ _
    refine ⟨exteriorPower.ιMulti B 2 ![Cotangent.mk (j (v 0)), Cotangent.mk (j (v 1))], ?_⟩
    rw [koszulCotangentPairing_ιMulti_mk_j P j hj (v 0) (v 1)]; congr 1; apply Subtype.ext; simp
  · intro w₁ w₂ hw₁ _ ih₁ ih₂ hw₁₂
    have m₁ : w₁ ∈ kerSmulSyzygySubmodule P j :=
      koszulSyzygySubmodule_le_kerSmulSyzygySubmodule P j (hspanEq.symm ▸ hw₁)
    have m₂ : w₂ ∈ kerSmulSyzygySubmodule P j := by simpa using sub_mem hw₁₂ m₁
    rw [show (⟨w₁ + w₂, hw₁₂⟩ : kerSmulSyzygySubmodule P j) = ⟨w₁, m₁⟩ + ⟨w₂, m₂⟩ from rfl, map_add]
    exact add_mem (ih₁ m₁) (ih₂ m₂)
  · intro r w hw₀ ih hwr
    have m₀ : w ∈ kerSmulSyzygySubmodule P j :=
      koszulSyzygySubmodule_le_kerSmulSyzygySubmodule P j (hspanEq.symm ▸ hw₀)
    rw [show (⟨r • w, hwr⟩ : kerSmulSyzygySubmodule P j) = r • ⟨w, m₀⟩ from rfl, map_smul,
      ← algebraMap_smul B r]
    exact Submodule.smul_mem _ _ (ih m₀)

end KoszulPairing

section HomologyTwoKoszulSequence

universe u v
variable {R : Type u} {B : Type v} [CommRing R] [CommRing B] [Algebra R B]
variable (P : _root_.Algebra.Extension.{v} R B)
variable {F : Type v} [AddCommGroup F] [Module P.Ring F] (j : F →ₗ[P.Ring] P.ker)

/-- Canonical `B`-linear isomorphism `H₂(T_•(P, F, j)) ≃ₗ[B] (U(j) ⊓ I F) / U₀(j)`. -/
def lichtenbaumSchlessingerHomologyTwoEquivKerSyzygyQuot :
    (lichtenbaumSchlessingerComplex P j).homology 2 ≃ₗ[B] KerSyzygyQuot P j :=
  (lichtenbaumSchlessingerHomologyTwoEquiv P j).trans (kerLsDiffTwoEquivKerSyzygyQuot P j)

/-- Factorization of `lichtenbaumSchlessingerHomologyTwoEquivKerSyzygyQuot P j` through
`lichtenbaumSchlessingerHomologyTwoEquiv P j` and `kerLsDiffTwoEquivKerSyzygyQuot P j`. -/
theorem lichtenbaumSchlessingerHomologyTwoEquivKerSyzygyQuot_apply
    (x : (lichtenbaumSchlessingerComplex P j).homology 2) :
    lichtenbaumSchlessingerHomologyTwoEquivKerSyzygyQuot P j x =
      kerLsDiffTwoEquivKerSyzygyQuot P j (lichtenbaumSchlessingerHomologyTwoEquiv P j x) := by rfl

/-- Canonical `B`-linear surjection `(U(j) ⊓ I F) / (I • U(j)) →ₗ[B] H₂(T_•(P, F, j))`. -/
def torSyzygyToHomologyTwo :
    TorSyzygy P j →ₗ[B] (lichtenbaumSchlessingerComplex P j).homology 2 :=
  (lichtenbaumSchlessingerHomologyTwoEquiv P j).symm.toLinearMap ∘ₗ torSyzygyToKerLsDiffTwo P j

/-- Evaluation of `torSyzygyToHomologyTwo P j` via `lichtenbaumSchlessingerHomologyTwoEquiv`
and `torSyzygyToKerLsDiffTwo`. -/
theorem torSyzygyToHomologyTwo_apply (z : TorSyzygy P j) :
    torSyzygyToHomologyTwo P j z =
      (lichtenbaumSchlessingerHomologyTwoEquiv P j).symm (torSyzygyToKerLsDiffTwo P j z) := by rfl

/-- Surjectivity of `torSyzygyToHomologyTwo P j`. -/
theorem torSyzygyToHomologyTwo_surjective :
    Function.Surjective (torSyzygyToHomologyTwo P j) :=
  (lichtenbaumSchlessingerHomologyTwoEquiv P j).symm.surjective.comp
    (torSyzygyToKerLsDiffTwo_surjective P j)

/-- Exactness of `⋀[B]^2 (I / I²) →[κ̄_I] (U(j) ⊓ I F) / (I • U(j)) → H₂(T_•(P, F, j))`. -/
theorem exact_koszulCotangentPairing_torSyzygyToHomologyTwo (hj : Function.Surjective j) :
    Function.Exact (koszulCotangentPairing P j hj) (torSyzygyToHomologyTwo P j) :=
  (lichtenbaumSchlessingerHomologyTwoEquiv P j).symm.injective.comp_exact_iff_exact.mpr
    (exact_koszulCotangentPairing_torSyzygyToKerLsDiffTwo P j hj)

end HomologyTwoKoszulSequence

end PaperLib.Algebra.Extension
