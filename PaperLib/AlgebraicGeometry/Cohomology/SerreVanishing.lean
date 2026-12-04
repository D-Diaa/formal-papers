module

public import PaperLib.AlgebraicGeometry.Cohomology.Acyclicity
public import PaperLib.AlgebraicGeometry.Cohomology.CastelnuovoMumford
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Basic
public import PaperLib.AlgebraicGeometry.Modules.Coherent.Oka
public import PaperLib.AlgebraicGeometry.Modules.Coherent.WeakSerre
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver

import PaperLib.AlgebraicGeometry.Cohomology.FujitaCharP
import PaperLib.AlgebraicGeometry.Cohomology.FujitaCharZero
import PaperLib.AlgebraicGeometry.Cohomology.KodairaAkizukiNakano
import PaperLib.AlgebraicGeometry.Cohomology.SerreDualityProjective
import PaperLib.AlgebraicGeometry.Cohomology.SerreVanishingProof
import PaperLib.AlgebraicGeometry.NoriConnectivityLefschetz.UniformTwistVanishing
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Serre Vanishing, Fujita Vanishing, and Uniform Globally Generated Twist Vanishing

Let `X` be a proper scheme over a Noetherian ring `R` (or field `k`), `L` (resp. `A`) an ample
invertible sheaf on `X`, and `M` a coherent `𝒪_X`-module. **Serre's vanishing theorem** (Serre 1955,
FAC; Grothendieck 1961, EGA III₁, Thm. 2.2.1; Hartshorne III.5.2) asserts that there exists an
integer `m₀ : ℤ` such that `H^q(X, M ⊗ L^{⊗ m}) = 0` for all `m ≥ m₀` and all `q > 0`.
**Fujita's vanishing theorem** (Fujita 1983, Thm. 1; Keeler 2003, Thm. 1.5) strengthens this over a
field `k` to a single threshold `m₀ : ℤ` uniform over all globally generated (more generally nef)
invertible sheaves `G`: `H^q(X, (M ⊗ A^{⊗ m}) ⊗ G) = 0` for all `m ≥ m₀`, every globally generated
`G : InvertibleSheaf X`, and every `q > 0`.

This module develops five structured components:

1. **Base cases (under standard Lean axioms) (`Spec R`, `ℙ^{n+1}_R`, `ℙ¹_k`, and `ℙ¹_ℚ`)**:
   unconditional proofs of
   Serre and Fujita vanishing for every coherent module on `Spec R` (where `𝒪_{Spec R}` is ample),
   for every twisting sheaf `𝒪(d)` on `ℙ^{n+1}_R` with explicit threshold `m₀ = -(n + 1) - d`, and
   for twisting sheaves twisted by arbitrary globally generated line bundles on `ℙ¹_k` and `ℙ¹_ℚ`.
2. **Under standard Lean axioms, hypothesis-sharpness counterexamples**: sharp failures on `ℙ¹_ℚ`
   when ampleness is
   dropped (`L = 𝒪`, `M = 𝒪(-2)` has `H^1(M ⊗ L^{⊗ m}) ≠ 0` for every `m : ℤ`), when `0 < q` is
   dropped (`L = 𝒪(1)`, `M = 𝒪` has `H^0(M ⊗ L^{⊗ m}) ≠ 0` for all `m ≥ 0`), and Green's `q = 1`
   evaluation-kernel obstruction (`H^1(ℙ¹_ℚ, 𝒪(m - e)) ≠ 0` whenever `m + 2 ≤ e`).
3. **Serre vanishing and Fujita vanishing (theorems under standard Lean axioms)**:
   `serre_vanishing`
   and `fujita_vanishing_globallyGenerated`.
4. **Standard consequences of Serre vanishing**: cohomological
   acyclicity, natural-power form `L.npow m`, `finrank` vanishing, stabilization of
   `eulerCharBelow` to `dim_k H^0`, asymptotic surjectivity of global sections along short exact
   sequences, and eventual Castelnuovo–Mumford regularity under finite quasi-coherent cohomological
   dimension.
5. **Standard consequences of Fujita vanishing and uniform Kodaira vanishing**: uniform
   cohomological acyclicity, `finrank` vanishing, double globally generated twists, Green's
   evaluation-kernel vanishing for `q ≥ 2` and `H^0`-surjectivity characterization at `q = 1`,
   together with characteristic-zero uniform Kodaira vanishing for arbitrary invertible sheaves
   proved directly from `kodaira_vanishing_ample` and ample absorption.

## Main declarations

* `AlgebraicGeometry.isAmple_trivial_spec_commRing`,
  `AlgebraicGeometry.serre_vanishing_spec`,
  `AlgebraicGeometry.fujita_vanishing_spec`,
  `AlgebraicGeometry.serre_and_fujita_vanishing_spec_witness`,
  `AlgebraicGeometry.isAmple_twistingSheaf_one_projectiveSpace`,
  `AlgebraicGeometry.serre_vanishing_twistingSheaf_projectiveSpace`,
  `AlgebraicGeometry.fujita_vanishing_twistingSheaf_projectiveLine`,
  `AlgebraicGeometry.serre_and_fujita_vanishing_projectiveLine_rat`.
* `AlgebraicGeometry.nontrivial_cohomology_one_neg_two_trivial_zpow_projectiveLine_rat`,
  `AlgebraicGeometry.not_serre_vanishing_trivial_projectiveLine_rat`,
  `AlgebraicGeometry.nontrivial_cohomology_zero_unit_tensor_twistingSheaf_zpow_projectiveLine_rat`,
  `AlgebraicGeometry.not_serre_vanishing_degree_zero_projectiveLine_rat`,
  `AlgebraicGeometry.nontrivial_cohomology_one_twistingSheaf_sub_projectiveLine_rat`,
  `AlgebraicGeometry.green_evaluationKernel_obstruction_projectiveLine_rat`.
* `AlgebraicGeometry.serre_vanishing`,
  `AlgebraicGeometry.fujita_vanishing_globallyGenerated`.
* `AlgebraicGeometry.serre_vanishing_acyclic_and_npow`,
  `AlgebraicGeometry.serre_vanishing_finrank_and_eulerCharBelow`,
  `AlgebraicGeometry.serre_vanishing_surjective_globalSections_of_shortExact`,
  `AlgebraicGeometry.exists_isCastelnuovoMumfordRegular_of_isCoherent`.
* `AlgebraicGeometry.fujita_vanishing_globallyGenerated_acyclic_and_tensor_two`,
  `AlgebraicGeometry.fujita_vanishing_evaluationKernel`,
  `AlgebraicGeometry.kodaira_uniform_globallyGenerated_vanishing`.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)

universe u

namespace AlgebraicGeometry

/-! ### Private Cohomology and Invertible-Sheaf Helpers -/

section Helpers

private lemma subsingleton_cohomology_congr {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (q : ℕ) :
    Subsingleton (Cohomology M q) ↔ Subsingleton (Cohomology N q) :=
  ((cohomologyFunctor X q).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr

private lemma nontrivial_cohomology_congr {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (q : ℕ) :
    Nontrivial (Cohomology M q) ↔ Nontrivial (Cohomology N q) :=
  ((cohomologyFunctor X q).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.nontrivial_congr

private lemma isQuasicoherent_invertibleObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsQuasicoherent :=
  let : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  inferInstance

private lemma isLocallyFree_invertibleObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsLocallyFree :=
  let : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  inferInstanceAs M.IsLocallyFree

private lemma isFiniteType_invertibleObj {X : Scheme.{u}} (L : InvertibleSheaf X) :
    L.obj.IsFiniteType :=
  let : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L.obj := L.property
  let M : _root_.SheafOfModules X.ringCatSheaf := L.obj
  inferInstanceAs M.IsFiniteType

private lemma shortExact_map_tensorRight_invertible {X : Scheme.{u}} (L : InvertibleSheaf X)
    {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    (S.map (tensorRight L.obj)).ShortExact := by
  have : L.obj.IsLocallyFree := isLocallyFree_invertibleObj L
  have : L.obj.IsFiniteType := isFiniteType_invertibleObj L
  exact Scheme.Modules.shortExact_map_tensorRight L.obj hS

end Helpers

/-! ### 1. Base Cases (under standard Lean axioms) (`Spec R`, `ℙ^{n+1}_R`, and `ℙ¹_k`) -/

section BaseCases

/-! #### Base Case 1: Affine spectra `Spec R` -/

/-- On `Spec R` for any commutative ring `R`, the trivial invertible sheaf `𝒪_{Spec R}` is ample. -/
theorem isAmple_trivial_spec_commRing (R : Type u) [CommRing R] :
    (InvertibleSheaf.trivial (Spec (.of R))).IsAmple := by
  rw [InvertibleSheaf.isAmple_iff, LineBundleClass.mk_trivial]
  exact LineBundleClass.isAmple_one

/-- **Base Case 1a (Serre vanishing on `Spec R`, under standard Lean axioms)**: for any
commutative ring `R`, any
quasi-coherent `𝒪_{Spec R}`-module `M`, and any invertible sheaf `L` on `Spec R`, we have
`H^q(Spec R, M ⊗ L^{⊗ m}) = 0` for all `m : ℤ` and all `q > 0`. -/
theorem serre_vanishing_spec {R : Type u} [CommRing R]
    (M : (Spec (.of R)).Modules) [M.IsQuasicoherent]
    (L : InvertibleSheaf (Spec (.of R))) (m : ℤ) {q : ℕ} (hq : 0 < q) :
    Subsingleton (Cohomology (M ⊗ (L.zpow m).obj) q) := by
  have : (L.zpow m).obj.IsQuasicoherent := isQuasicoherent_invertibleObj (L.zpow m)
  exact (Scheme.Modules.isCohomologicallyAcyclic_of_isAffine
    (M ⊗ (L.zpow m).obj)).subsingleton_cohomology_of_pos hq

/-- **Base Case 1b (Fujita vanishing on `Spec R`, under standard Lean axioms)**: for any
commutative ring `R`, any
quasi-coherent `𝒪_{Spec R}`-module `M`, and any invertible sheaves `L, G` on `Spec R`, we have
`H^q(Spec R, (M ⊗ L^{⊗ m}) ⊗ G) = 0` for all `m : ℤ` and all `q > 0`. -/
theorem fujita_vanishing_spec {R : Type u} [CommRing R]
    (M : (Spec (.of R)).Modules) [M.IsQuasicoherent]
    (L G : InvertibleSheaf (Spec (.of R))) (m : ℤ) {q : ℕ} (hq : 0 < q) :
    Subsingleton (Cohomology ((M ⊗ (L.zpow m).obj) ⊗ G.obj) q) := by
  have : (L.zpow m).obj.IsQuasicoherent := isQuasicoherent_invertibleObj (L.zpow m)
  have : G.obj.IsQuasicoherent := isQuasicoherent_invertibleObj G
  exact (Scheme.Modules.isCohomologicallyAcyclic_of_isAffine
    ((M ⊗ (L.zpow m).obj) ⊗ G.obj)).subsingleton_cohomology_of_pos hq

/-- **Base Case 1 (bundled Noetherian `Spec R` witness, under standard Lean axioms)**: over any
Noetherian ring `R`,
`Spec R ↘ Spec R` is proper, `𝒪_{Spec R}` is coherent and ample, and for every coherent
`M : (Spec R).Modules` both Serre vanishing and Fujita vanishing hold with threshold `m₀ = 0`. -/
theorem serre_and_fujita_vanishing_spec_witness (R : Type u) [CommRing R] [IsNoetherianRing R]
    (M : (Spec (.of R)).Modules) [M.IsCoherent] :
    let L := InvertibleSheaf.trivial (Spec (.of R))
    IsProper (Spec (.of R) ↘ Spec (.of R)) ∧
    (𝟙_ (Spec (.of R)).Modules).IsCoherent ∧
    L.IsAmple ∧
    (∀ m : ℤ, 0 ≤ m → ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology (M ⊗ (L.zpow m).obj) q)) ∧
    (∀ m : ℤ, 0 ≤ m → ∀ (G : InvertibleSheaf (Spec (.of R))), G.IsGloballyGenerated →
      ∀ q : ℕ, 0 < q →
        Subsingleton (Cohomology ((M ⊗ (L.zpow m).obj) ⊗ G.obj) q)) := by
  intro L
  have hProper : IsProper (Spec (.of R) ↘ Spec (.of R)) := by
    rw [specOverSpec_over, show (CommRingCat.ofHom (algebraMap R R) :
        CommRingCat.of R ⟶ CommRingCat.of R) = 𝟙 _ from rfl, Spec.map_id]
    infer_instance
  have : IsLocallyNoetherian (Spec (.of R)) := isLocallyNoetherian_Spec.mpr ‹IsNoetherianRing R›
  exact ⟨hProper, inferInstance, isAmple_trivial_spec_commRing R,
    fun m _ _ hq ↦ serre_vanishing_spec M L m hq,
    fun m _ G _ _ hq ↦ fujita_vanishing_spec M L G m hq⟩

/-! #### Base Case 2: Twisting sheaves on projective space `ℙ^{n+1}_R` and `ℙ¹_k` -/

section ProjectiveSpaceBaseCase

variable {R M : Type u} [CommRing R] [AddCommMonoid M] [Module R M]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R M

/-- On projective space `ℙ^r_R = Proj (Sym_R M)` attached to a free `R`-module `M` with a finite
basis `b : Module.Basis κ R M`, the twisting sheaf `𝒪(1)` is ample. -/
theorem isAmple_twistingSheaf_one_projectiveSpace {κ : Type*} [Finite κ]
    (b : Module.Basis κ R M) :
    InvertibleSheaf.IsAmple
      (⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩ : InvertibleSheaf (Proj 𝒜)) := by
  have : Module.Finite R M := Module.Finite.of_basis b
  rw [InvertibleSheaf.isAmple_iff]
  exact TauCeti.SymmetricAlgebra.isAmple_twistingSheaf R M Nat.one_pos

/-- **Base Case 2a (Serre vanishing for `𝒪(d)` on `ℙ^{n+1}_R`, under standard Lean axioms)**: for
any commutative
ring `R`, any free `R`-module `M` with a finite basis `b : Module.Basis κ R M` of cardinality
`n + 2`, any twisting sheaf `𝒪(d)`, and `L = 𝒪(1)`, we have
`H^q(ℙ^{n+1}_R, 𝒪(d) ⊗ L^{⊗ m}) = 0` for every `m ≥ -(n + 1) - d` and every `q > 0`. -/
theorem serre_vanishing_twistingSheaf_projectiveSpace {κ : Type*} [Fintype κ]
    (b : Module.Basis κ R M) {n : ℕ}
    (hn : Fintype.card κ = n + 2) (d : ℤ) {m : ℤ} (hm : -(n + 1 : ℤ) - d ≤ m)
    {q : ℕ} (hq : 0 < q) :
    let L : InvertibleSheaf (Proj 𝒜) := ⟨Proj.twistingSheaf 𝒜 1, inferInstance⟩
    Subsingleton (Cohomology (Proj.twistingSheaf 𝒜 d ⊗ (L.zpow m).obj) q) := by
  intro L
  have hcover := TauCeti.SymmetricAlgebra.iSup_basicOpen_ι_eq_top R M id (by simp)
  have hmk : LineBundleClass.mk (L.zpow m) =
      LineBundleClass.mk
        (⟨Proj.twistingSheaf 𝒜 m, inferInstance⟩ : InvertibleSheaf (Proj 𝒜)) := by
    rw [InvertibleSheaf.mk_zpow]
    exact (Proj.lineBundleClass_twistingSheaf_eq_zpow (_root_.SymmetricAlgebra.ι R M)
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M) hcover m).symm
  obtain ⟨ez⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  let e : Proj.twistingSheaf 𝒜 d ⊗ (L.zpow m).obj ≅ Proj.twistingSheaf 𝒜 (d + m) :=
    whiskerLeftIso (Proj.twistingSheaf 𝒜 d) ez ≪≫
      Proj.twistingSheafMonoidalIso (_root_.SymmetricAlgebra.ι R M)
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R M) hcover d m
  refine (subsingleton_cohomology_congr e q).mpr ?_
  have : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  exact b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt (by omega) hq

end ProjectiveSpaceBaseCase

section ProjectiveLineBaseCase

variable (k : Type u) [Field k]

local notation "𝒜₁" => TauCeti.SymmetricAlgebra.homogeneousSubmodule k (Fin 2 → k)

private lemma nonempty_twistingSheaf_tensor_iso_p1 (a b : ℤ) :
    Nonempty (Proj.twistingSheaf 𝒜₁ a ⊗ Proj.twistingSheaf 𝒜₁ b ≅
      Proj.twistingSheaf 𝒜₁ (a + b)) := by
  let L₁ : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ a, inferInstance⟩
  let L₂ : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ b, inferInstance⟩
  let L₃ : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ (a + b), inferInstance⟩
  have hmk : LineBundleClass.mk (InvertibleSheaf.tensorProduct L₁ L₂) = LineBundleClass.mk L₃ := by
    apply (projectiveLine.picardDegreeEquiv k).injective.comp Additive.ofMul.injective
    simp only [Function.comp_apply, LineBundleClass.mk_tensorProduct, ofMul_mul, map_add,
      projectiveLine.picardDegreeEquiv_apply, toMul_ofMul, LineBundleClass.eulerDegree_mk,
      L₁, L₂, L₃, projectiveLine.eulerDegree_twistingSheaf]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  exact ⟨(InvertibleSheaf.tensorProductObjIso L₁ L₂).symm ≪≫ e⟩

private lemma nonempty_twistingSheaf_one_zpow_iso_p1 (m : ℤ) :
    let L : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ 1, inferInstance⟩
    Nonempty ((L.zpow m).obj ≅ Proj.twistingSheaf 𝒜₁ m) := by
  intro L
  let Lm : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ m, inferInstance⟩
  have hmk : LineBundleClass.mk (L.zpow m) = LineBundleClass.mk Lm := by
    apply (projectiveLine.picardDegreeEquiv k).injective.comp Additive.ofMul.injective
    simp only [Function.comp_apply, InvertibleSheaf.mk_zpow, ofMul_zpow, map_zsmul,
      projectiveLine.picardDegreeEquiv_apply, toMul_ofMul, LineBundleClass.eulerDegree_mk,
      L, Lm, projectiveLine.eulerDegree_twistingSheaf, zsmul_eq_mul, mul_one, Int.cast_id]
  exact LineBundleClass.mk_eq_mk_iff.mp hmk

/-- **Base Case 2b (uniform Fujita vanishing for `𝒪(d)` on `ℙ¹_k`, under standard Lean axioms)**:
over any field `k`,
for `L = 𝒪(1)` on `ℙ¹_k` and any twisting sheaf `𝒪(d)`, we have
`H^q(ℙ¹_k, (𝒪(d) ⊗ L^{⊗ m}) ⊗ G) = 0` for every `m ≥ -1 - d`, every globally generated invertible
sheaf `G` on `ℙ¹_k`, and every `q > 0`. -/
theorem fujita_vanishing_twistingSheaf_projectiveLine (d : ℤ) {m : ℤ} (hm : -1 - d ≤ m)
    (G : InvertibleSheaf (projectiveLine k)) (hG : G.IsGloballyGenerated)
    {q : ℕ} (hq : 0 < q) :
    let L : InvertibleSheaf (projectiveLine k) := ⟨Proj.twistingSheaf 𝒜₁ 1, inferInstance⟩
    Subsingleton (Cohomology ((Proj.twistingSheaf 𝒜₁ d ⊗ (L.zpow m).obj) ⊗ G.obj) q) := by
  intro L
  let g : ℤ := G.eulerDegree k
  have hg_nonneg : 0 ≤ g := by
    have hgg : (LineBundleClass.mk G).IsGloballyGenerated :=
      LineBundleClass.isGloballyGenerated_mk_iff.mpr hG
    rw [projectiveLine.isGloballyGenerated_iff k, projectiveLine.picardDegreeEquiv_apply,
      toMul_ofMul, LineBundleClass.eulerDegree_mk] at hgg
    exact hgg
  obtain ⟨eG⟩ := (projectiveLine.nonempty_iso_twistingSheaf_iff k G g).mpr rfl
  obtain ⟨ez⟩ := nonempty_twistingSheaf_one_zpow_iso_p1 k m
  obtain ⟨e1⟩ := nonempty_twistingSheaf_tensor_iso_p1 k d m
  obtain ⟨e2⟩ := nonempty_twistingSheaf_tensor_iso_p1 k (d + m) g
  let e : (Proj.twistingSheaf 𝒜₁ d ⊗ (L.zpow m).obj) ⊗ G.obj ≅
      Proj.twistingSheaf 𝒜₁ (d + m + g) :=
    whiskerRightIso (whiskerLeftIso _ ez ≪≫ e1) G.obj ≪≫ whiskerLeftIso _ eG ≪≫ e2
  refine (subsingleton_cohomology_congr e q).mpr ?_
  exact (Pi.basisFun k (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
    (by simp; omega) hq

/-- **Concrete `ℙ¹_ℚ` base-case witness (under standard Lean axioms)**: on `ℙ¹_ℚ`, `L = 𝒪(1)` is
ample and for any
twisting sheaf `𝒪(d)`, both Serre vanishing and Fujita vanishing hold unconditionally for all
`m ≥ -1 - d` and all `q > 0`. -/
theorem serre_and_fujita_vanishing_projectiveLine_rat (d : ℤ) :
    let 𝒜ℚ := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)
    let L : InvertibleSheaf (projectiveLine ℚ) := ⟨Proj.twistingSheaf 𝒜ℚ 1, inferInstance⟩
    L.IsAmple ∧
    (∀ m : ℤ, -1 - d ≤ m → ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology (Proj.twistingSheaf 𝒜ℚ d ⊗ (L.zpow m).obj) q)) ∧
    (∀ m : ℤ, -1 - d ≤ m → ∀ (G : InvertibleSheaf (projectiveLine ℚ)), G.IsGloballyGenerated →
      ∀ q : ℕ, 0 < q →
        Subsingleton (Cohomology ((Proj.twistingSheaf 𝒜ℚ d ⊗ (L.zpow m).obj) ⊗ G.obj) q)) :=
  ⟨isAmple_twistingSheaf_projectiveLine_of_pos ℚ Int.one_pos,
    fun _ hm _ hq ↦
      serre_vanishing_twistingSheaf_projectiveSpace (Pi.basisFun ℚ (Fin 2)) (n := 0)
        (Fintype.card_fin 2) d (by omega) hq,
    fun _ hm G hG _ hq ↦ fujita_vanishing_twistingSheaf_projectiveLine ℚ d hm G hG hq⟩

end ProjectiveLineBaseCase

end BaseCases

/-! ### 2. Hypothesis (under standard Lean axioms)-Sharpness Counterexamples on `ℙ¹_ℚ` -/

section SharpnessCounterexamples

local notation "𝒜ℚ" => TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (Fin 2 → ℚ)

/-! #### Sharpness 1: Dropping ampleness of `L` (`L = 𝒪`, `M = 𝒪(-2)` on `ℙ¹_ℚ`) -/

/-- **Sharpness Counterexample 1a (dropping ampleness)**: on smooth projective `ℙ¹_ℚ`, the trivial
invertible sheaf `L = 𝒪_{ℙ¹_ℚ}` is not ample, and for `M = 𝒪(-2)`, `H^1(ℙ¹_ℚ, 𝒪(-2) ⊗ L^{⊗ m})`
is nontrivial for **every** integer `m : ℤ`. -/
theorem nontrivial_cohomology_one_neg_two_trivial_zpow_projectiveLine_rat
    (m : ℤ) :
    let L := InvertibleSheaf.trivial (projectiveLine ℚ)
    ¬ L.IsAmple ∧
      Nontrivial (Cohomology (Proj.twistingSheaf 𝒜ℚ (-2) ⊗ (L.zpow m).obj) 1) := by
  intro L
  refine ⟨not_isAmple_trivial_projectiveLine_rat, ?_⟩
  have hmk : LineBundleClass.mk (L.zpow m) = LineBundleClass.mk L := by
    rw [InvertibleSheaf.mk_zpow, LineBundleClass.mk_trivial, one_zpow]
  obtain ⟨ez⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
  let e : Proj.twistingSheaf 𝒜ℚ (-2) ⊗ (L.zpow m).obj ≅ Proj.twistingSheaf 𝒜ℚ (-2) :=
    whiskerLeftIso _ (ez ≪≫ InvertibleSheaf.trivialObjIsoUnit (projectiveLine ℚ)) ≪≫ ρ_ _
  refine (nontrivial_cohomology_congr e 1).mpr ?_
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hzero : Module.finrank ℚ (Cohomology (Proj.twistingSheaf 𝒜ℚ (-2)) 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hone : Module.finrank ℚ (Cohomology (Proj.twistingSheaf 𝒜ℚ (-2)) 1) = 1 :=
    (Pi.basisFun ℚ (Fin 2)).finrank_cohomology_top_twistingSheaf_canonical (n := 0)
      (Fintype.card_fin 2)
  omega

/-- **Sharpness Counterexample 1b (no Serre vanishing threshold for `L = 𝒪`)**: on `ℙ¹_ℚ`, there is
no integer `m₀ : ℤ` such that `H^q(ℙ¹_ℚ, 𝒪(-2) ⊗ 𝒪^{⊗ m}) = 0` for all `m ≥ m₀` and `q > 0`. -/
theorem not_serre_vanishing_trivial_projectiveLine_rat :
    let L := InvertibleSheaf.trivial (projectiveLine ℚ)
    ¬ ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology (Proj.twistingSheaf 𝒜ℚ (-2) ⊗ (L.zpow m).obj) q) := by
  intro L ⟨m₀, hm₀⟩
  have hsub := hm₀ m₀ le_rfl 1 Nat.one_pos
  have hnt := (nontrivial_cohomology_one_neg_two_trivial_zpow_projectiveLine_rat m₀).2
  exact not_subsingleton_iff_nontrivial.mpr hnt hsub

/-! #### Sharpness 2: Dropping `0 < q` (`q = 0`, `L = 𝒪(1)`, `M = 𝒪` on `ℙ¹_ℚ`) -/

/-- **Sharpness Counterexample 2a (dropping `0 < q`)**: on smooth projective `ℙ¹_ℚ`, `L = 𝒪(1)` is
ample and `M = 𝒪_{ℙ¹_ℚ}`, yet for every integer `m ≥ 0`, `H^0(ℙ¹_ℚ, 𝒪 ⊗ L^{⊗ m})` is nontrivial. -/
theorem nontrivial_cohomology_zero_unit_tensor_twistingSheaf_zpow_projectiveLine_rat
    {m : ℤ} (hm : 0 ≤ m) :
    let L : InvertibleSheaf (projectiveLine ℚ) := ⟨Proj.twistingSheaf 𝒜ℚ 1, inferInstance⟩
    L.IsAmple ∧
      Nontrivial (Cohomology ((𝟙_ (projectiveLine ℚ).Modules) ⊗ (L.zpow m).obj) 0) := by
  intro L
  refine ⟨isAmple_twistingSheaf_projectiveLine_of_pos ℚ Int.one_pos, ?_⟩
  obtain ⟨ez⟩ := nonempty_twistingSheaf_one_zpow_iso_p1 ℚ m
  let e : (𝟙_ (projectiveLine ℚ).Modules) ⊗ (L.zpow m).obj ≅ Proj.twistingSheaf 𝒜ℚ m :=
    λ_ (L.zpow m).obj ≪≫ ez
  refine (nontrivial_cohomology_congr e 0).mpr ?_
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hzero : Module.finrank ℚ (Cohomology (Proj.twistingSheaf 𝒜ℚ m) 0) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [projectiveLine.finrank_cohomology_zero_twistingSheaf ℚ m] at hzero
  omega

/-- **Sharpness Counterexample 2b (`q = 0` never vanishes for large twists)**: on `ℙ¹_ℚ` with ample
`L = 𝒪(1)`, there is no `m₀ : ℤ` such that `H^0(ℙ¹_ℚ, 𝒪 ⊗ L^{⊗ m}) = 0` for all `m ≥ m₀`. -/
theorem not_serre_vanishing_degree_zero_projectiveLine_rat :
    let L : InvertibleSheaf (projectiveLine ℚ) := ⟨Proj.twistingSheaf 𝒜ℚ 1, inferInstance⟩
    ¬ ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m →
      Subsingleton (Cohomology ((𝟙_ (projectiveLine ℚ).Modules) ⊗ (L.zpow m).obj) 0) := by
  intro L ⟨m₀, hm₀⟩
  have hsub := hm₀ (max m₀ 0) (le_max_left m₀ 0)
  have hnt :=
    (nontrivial_cohomology_zero_unit_tensor_twistingSheaf_zpow_projectiveLine_rat
      (le_max_right m₀ 0)).2
  exact not_subsingleton_iff_nontrivial.mpr hnt hsub

/-! #### Sharpness 3: Green's `q = 1` evaluation-kernel obstruction on `ℙ¹_ℚ` -/

/-- **Sharpness Counterexample 3a (`H^1(ℙ¹_ℚ, 𝒪(m - e)) ≠ 0` for `m + 2 ≤ e`)**: for any integers
`e, m : ℤ` with `m + 2 ≤ e`, the first cohomology group `H^1(ℙ¹_ℚ, 𝒪(m - e))` is nontrivial. -/
theorem nontrivial_cohomology_one_twistingSheaf_sub_projectiveLine_rat
    {e m : ℤ} (h : m + 2 ≤ e) :
    Nontrivial (Cohomology (Proj.twistingSheaf 𝒜ℚ (m - e)) 1) := by
  by_contra hnt
  rw [not_nontrivial_iff_subsingleton] at hnt
  have hzero : Module.finrank ℚ (Cohomology (Proj.twistingSheaf 𝒜ℚ (m - e)) 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hchoose := (Pi.basisFun ℚ (Fin 2)).finrank_cohomology_top_twistingSheaf_eq_choose
    (n := 0) (Fintype.card_fin 2) (m := m - e) (by omega)
  rw [hzero, Nat.choose_one_right] at hchoose
  omega

/-- **Sharpness Counterexample 3b (Green's `q = 1` evaluation-kernel obstruction on `ℙ¹_ℚ`)**: for
every integer `e ≥ 2`, the twisting sheaf `𝒪(e)` on `ℙ¹_ℚ` is ample (hence globally generated),
yet for every `m : ℤ` with `m + 2 ≤ e`, `H^1(ℙ¹_ℚ, 𝒪(m - e))` is nontrivial—witnessing why
global-section surjectivity is indispensable for `q = 1` vanishing of evaluation kernels. -/
theorem green_evaluationKernel_obstruction_projectiveLine_rat {e : ℤ} (he : 2 ≤ e) :
    let E : InvertibleSheaf (projectiveLine ℚ) := ⟨Proj.twistingSheaf 𝒜ℚ e, inferInstance⟩
    E.IsAmple ∧ E.IsGloballyGenerated ∧
      ∀ m : ℤ, m + 2 ≤ e → Nontrivial (Cohomology (Proj.twistingSheaf 𝒜ℚ (m - e)) 1) := by
  intro E
  refine ⟨isAmple_twistingSheaf_projectiveLine_of_pos ℚ (by omega), ?_,
    fun _ hm ↦ nontrivial_cohomology_one_twistingSheaf_sub_projectiveLine_rat hm⟩
  rw [← LineBundleClass.isGloballyGenerated_mk_iff,
    projectiveLine.isGloballyGenerated_twistingSheaf_iff ℚ e]
  omega

end SharpnessCounterexamples

/-! ### 3. Serre Vanishing and Fujita Vanishing -/

section MainTheorems

/-- **Serre's Vanishing Theorem** (Serre 1955, FAC; Grothendieck 1961, EGA III₁, Thm. 2.2.1;
Hartshorne III.5.2): let `R` be a Noetherian commutative ring, `X` a proper `R`-scheme, `L` an
ample invertible sheaf on `X`, and `M` a coherent `𝒪_X`-module. Then there exists an integer
`m₀ : ℤ` such that `H^q(X, M ⊗ L^{⊗ m}) = 0` for every `m ≥ m₀` and every `q > 0`. -/
theorem serre_vanishing {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    (M : X.Modules) [M.IsCoherent] :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology (M ⊗ (L.zpow m).obj) q) :=
  AlgebraicGeometry.SerreVanishingProof.serre_vanishing_proof (R := R) L hL M

/-- **Fujita's Vanishing Theorem for Globally Generated Line Bundles** (Fujita 1983, Thm. 1;
Keeler 2003, Thm. 1.5): let `k` be a field, `X` a proper `k`-scheme, `A` an ample invertible sheaf
on `X`, and `M` a coherent `𝒪_X`-module. Then there exists an integer `m₀ : ℤ` (independent of `G`)
such that `H^q(X, (M ⊗ A^{⊗ m}) ⊗ G) = 0` for every `m ≥ m₀`, every globally generated invertible
sheaf `G` on `X`, and every `q > 0`. -/
theorem fujita_vanishing_globallyGenerated {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (A : InvertibleSheaf X) (hA : A.IsAmple)
    (M : X.Modules) [M.IsCoherent] :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m →
      ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
        ∀ q : ℕ, 0 < q →
          Subsingleton (Cohomology ((M ⊗ (A.zpow m).obj) ⊗ G.obj) q) := by
  obtain ⟨p, _⟩ := CharP.exists k
  by_cases hp : p = 0
  · subst hp
    have : CharZero k := CharP.charP_to_charZero k
    exact fujita_vanishing_globallyGenerated_of_charZero (k := k) A hA M
  · have : Fact p.Prime := ⟨(CharP.char_is_prime_or_zero k p).resolve_right hp⟩
    exact fujita_vanishing_globallyGenerated_of_charP (k := k) (p := p) A hA M

end MainTheorems

/-! ### 4. Standard Consequences of Serre Vanishing -/

section SerreVanishingCorollaries

/-- **Asymptotic cohomological acyclicity and natural-power Serre vanishing**: under the hypotheses
of Serre vanishing (`X` proper over a Noetherian ring `R`, ample `L`, coherent `M`), there exists
`m₀ : ℤ` such that `M ⊗ L^{⊗ m}` is cohomologically acyclic for every `m ≥ m₀`, and for every
`n : ℕ` with `m₀ ≤ n` and every `q > 0`, `H^q(X, M ⊗ L^{⊗ n}) = 0` (`InvertibleSheaf.npow`). -/
theorem serre_vanishing_acyclic_and_npow {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    (M : X.Modules) [M.IsCoherent] :
    ∃ m₀ : ℤ,
      (∀ m : ℤ, m₀ ≤ m → Scheme.Modules.IsCohomologicallyAcyclic (M ⊗ (L.zpow m).obj)) ∧
      (∀ n : ℕ, m₀ ≤ (n : ℤ) → ∀ q : ℕ, 0 < q →
        Subsingleton (Cohomology (M ⊗ (L.npow n).obj) q)) := by
  obtain ⟨m₀, hm₀⟩ := serre_vanishing (R := R) L hL M
  refine ⟨m₀, fun m hm ↦ Scheme.Modules.isCohomologicallyAcyclic_iff_forall_pos.mpr (hm₀ m hm),
    fun n hn q hq ↦ ?_⟩
  simpa only [InvertibleSheaf.zpow_natCast] using hm₀ (n : ℤ) hn q hq

/-- **Higher Betti-number vanishing and Euler-characteristic stabilization**: over a field `k`, for
a proper `k`-scheme `X`, ample `L`, and coherent `M`, there exists `m₀ : ℤ` such that for all
`m ≥ m₀`:
1. `dim_k H^q(X, M ⊗ L^{⊗ m}) = 0` for all `q > 0`;
2. `χ_{≤ n}(X, M ⊗ L^{⊗ m}) = dim_k H^0(X, M ⊗ L^{⊗ m})` for all `n ≥ 1`. -/
theorem serre_vanishing_finrank_and_eulerCharBelow {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    (M : X.Modules) [M.IsCoherent] :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m →
      (∀ q : ℕ, 0 < q → Module.finrank k (Cohomology (M ⊗ (L.zpow m).obj) q) = 0) ∧
      (∀ n : ℕ, 1 ≤ n →
        Scheme.Modules.eulerCharBelow k X (M ⊗ (L.zpow m).obj) n =
          (Module.finrank k (Cohomology (M ⊗ (L.zpow m).obj) 0) : ℤ)) := by
  obtain ⟨m₀, hm₀⟩ := serre_vanishing (R := k) L hL M
  refine ⟨m₀, fun m hm ↦ ⟨fun q hq ↦ ?_, fun n hn ↦ ?_⟩⟩
  · have : Subsingleton (Cohomology (M ⊗ (L.zpow m).obj) q) := hm₀ m hm q hq
    exact Module.finrank_zero_of_subsingleton
  · have hamp : Scheme.Modules.HasCohomologicalAmplitude (M ⊗ (L.zpow m).obj) 0 :=
      Scheme.Modules.hasCohomologicalAmplitude_zero_iff.mpr
        (Scheme.Modules.isCohomologicallyAcyclic_iff_forall_pos.mpr (hm₀ m hm))
    rw [hamp.eulerCharBelow_eq k hn, Scheme.Modules.eulerCharBelow_succ,
      Scheme.Modules.eulerCharBelow_zero]
    ring

/-- **Asymptotic surjectivity of global sections along short exact sequences**: for a short exact
sequence `0 → S.X₁ → S.X₂ → S.X₃ → 0` on a proper scheme `X` over a Noetherian ring `R` with
coherent kernel `S.X₁`, and any ample `L`, there exists `m₀ : ℤ` such that
`Γ(X, S.X₂ ⊗ L^{⊗ m}) → Γ(X, S.X₃ ⊗ L^{⊗ m})` is surjective for all `m ≥ m₀`. -/
theorem serre_vanishing_surjective_globalSections_of_shortExact
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    {S : ShortComplex X.Modules} (hS : S.ShortExact) [S.X₁.IsCoherent] :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m →
      Function.Surjective ⇑((S.g ▷ (L.zpow m).obj).app ⊤) := by
  obtain ⟨m₀, hm₀⟩ := serre_vanishing (R := R) L hL S.X₁
  refine ⟨m₀, fun m hm ↦ ?_⟩
  exact Scheme.Modules.sections_surjective
    (shortExact_map_tensorRight_invertible (L.zpow m) hS) (hm₀ m hm 1 Nat.one_pos)

/-- **Eventual Castelnuovo–Mumford regularity of coherent sheaves**: if `X` is proper over a
Noetherian ring `R` and has quasi-coherent cohomological dimension at most `d`, then for any ample
invertible sheaf `L` and any coherent `𝒪_X`-module `M`, there exists `m₀ : ℤ` such that `M` is
Castelnuovo–Mumford `m`-regular with respect to `L` for all `m ≥ m₀`. -/
theorem exists_isCastelnuovoMumfordRegular_of_isCoherent
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    {d : ℕ} (hdim : X.HasQuasicoherentCohomologicalDim d)
    (L : InvertibleSheaf X) (hL : L.IsAmple)
    (M : X.Modules) [M.IsCoherent] :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → Scheme.Modules.IsCastelnuovoMumfordRegular L M m := by
  obtain ⟨m₁, hm₁⟩ := serre_vanishing (R := R) L hL M
  refine ⟨m₁ + d, fun m hm ↦ Scheme.Modules.isCastelnuovoMumfordRegular_iff.mpr fun i hi ↦ ?_⟩
  rcases le_or_gt i d with hid | hdi
  · exact hm₁ (m - i) (by omega) i hi
  · have : (L.zpow (m - i)).obj.IsQuasicoherent := isQuasicoherent_invertibleObj (L.zpow (m - i))
    exact Scheme.Modules.hasCohomologicalAmplitude_iff.mp
      (Scheme.hasQuasicoherentCohomologicalDim_iff.mp hdim (M ⊗ (L.zpow (m - i)).obj)) i hdi

end SerreVanishingCorollaries

/-! ### 5. Standard Consequences of Fujita Vanishing and Uniform Kodaira Vanishing -/

section FujitaAndKodairaCorollaries

/-- **Uniform acyclicity, Betti-number vanishing, and double globally generated Fujita vanishing**:
under Fujita vanishing (`k` a field, `X` proper over `k`, ample `A`, coherent `M`), there exists
`m₀ : ℤ` such that for all `m ≥ m₀`:
1. for every globally generated `G`, `(M ⊗ A^{⊗ m}) ⊗ G` is cohomologically acyclic and
   `dim_k H^q(X, (M ⊗ A^{⊗ m}) ⊗ G) = 0` for all `q > 0`;
2. for all globally generated `G₁, G₂` and all `q > 0`,
   `H^q(X, ((M ⊗ A^{⊗ m}) ⊗ G₁) ⊗ G₂) = 0`. -/
theorem fujita_vanishing_globallyGenerated_acyclic_and_tensor_two {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (A : InvertibleSheaf X) (hA : A.IsAmple)
    (M : X.Modules) [M.IsCoherent] :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m →
      (∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
        Scheme.Modules.IsCohomologicallyAcyclic ((M ⊗ (A.zpow m).obj) ⊗ G.obj) ∧
        ∀ q : ℕ, 0 < q →
          Module.finrank k (Cohomology ((M ⊗ (A.zpow m).obj) ⊗ G.obj) q) = 0) ∧
      (∀ (G₁ G₂ : InvertibleSheaf X), G₁.IsGloballyGenerated → G₂.IsGloballyGenerated →
        ∀ q : ℕ, 0 < q →
          Subsingleton (Cohomology (((M ⊗ (A.zpow m).obj) ⊗ G₁.obj) ⊗ G₂.obj) q)) := by
  obtain ⟨m₀, hm₀⟩ := fujita_vanishing_globallyGenerated (k := k) A hA M
  refine ⟨m₀, fun m hm ↦ ⟨fun G hG ↦ ⟨Scheme.Modules.isCohomologicallyAcyclic_iff_forall_pos.mpr
    (hm₀ m hm G hG), fun q hq ↦ ?_⟩, fun G₁ G₂ hG₁ hG₂ q hq ↦ ?_⟩⟩
  · have : Subsingleton (Cohomology ((M ⊗ (A.zpow m).obj) ⊗ G.obj) q) := hm₀ m hm G hG q hq
    exact Module.finrank_zero_of_subsingleton
  · let G : InvertibleSheaf X := InvertibleSheaf.tensorProduct G₁ G₂
    have hG : G.IsGloballyGenerated := hG₁.tensorProduct hG₂
    let e : ((M ⊗ (A.zpow m).obj) ⊗ G₁.obj) ⊗ G₂.obj ≅ (M ⊗ (A.zpow m).obj) ⊗ G.obj :=
      α_ (M ⊗ (A.zpow m).obj) G₁.obj G₂.obj ≪≫
        whiskerLeftIso _ (InvertibleSheaf.tensorProductObjIso G₁ G₂).symm
    exact (subsingleton_cohomology_congr e q).mpr (hm₀ m hm G hG q hq)

/-- **Green's evaluation-kernel vanishing and acyclicity criteria**: for any short exact sequence
`0 → S.X₁ → S.X₂ → S.X₃ → 0` on a proper `k`-scheme `X` with coherent middle term `S.X₂` and any
ample invertible sheaf `A`:
1. there exists `m₀ : ℤ` such that for all `m ≥ m₀` and every globally generated `G`,
   `H^1(X, (S.X₁ ⊗ A^{⊗ m}) ⊗ G) = 0` iff `Γ(X, (S.X₂ ⊗ A^{⊗ m}) ⊗ G) → Γ(X, (S.X₃ ⊗ A^{⊗ m}) ⊗ G)`
   is surjective;
2. if `S.X₃` is also coherent, there exists `m₀ : ℤ` such that for all `m ≥ m₀` and every globally
   generated `G`, `H^q(X, (S.X₁ ⊗ A^{⊗ m}) ⊗ G) = 0` for all `q ≥ 2`, and
   `(S.X₁ ⊗ A^{⊗ m}) ⊗ G` is cohomologically acyclic iff the twisted global-section map is
   surjective. -/
theorem fujita_vanishing_evaluationKernel {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (A : InvertibleSheaf X) (hA : A.IsAmple)
    {S : ShortComplex X.Modules} (hS : S.ShortExact) [S.X₂.IsCoherent] :
    (∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
      (Subsingleton (Cohomology ((S.X₁ ⊗ (A.zpow m).obj) ⊗ G.obj) 1) ↔
        Function.Surjective ⇑(((S.g ▷ (A.zpow m).obj) ▷ G.obj).app ⊤))) ∧
    (S.X₃.IsCoherent →
      ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m → ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
        (∀ q : ℕ, 2 ≤ q → Subsingleton (Cohomology ((S.X₁ ⊗ (A.zpow m).obj) ⊗ G.obj) q)) ∧
        (Scheme.Modules.IsCohomologicallyAcyclic ((S.X₁ ⊗ (A.zpow m).obj) ⊗ G.obj) ↔
          Function.Surjective ⇑(((S.g ▷ (A.zpow m).obj) ▷ G.obj).app ⊤))) := by
  obtain ⟨m₂, hm₂⟩ := fujita_vanishing_globallyGenerated (k := k) A hA S.X₂
  refine ⟨⟨m₂, fun m hm G hG ↦ ?_⟩, fun hCoh₃ ↦ ?_⟩
  · have hS' : ((S.map (tensorRight (A.zpow m).obj)).map (tensorRight G.obj)).ShortExact :=
      shortExact_map_tensorRight_invertible G (shortExact_map_tensorRight_invertible (A.zpow m) hS)
    exact ⟨fun h1 ↦ Scheme.Modules.sections_surjective hS' h1,
      fun hsurj ↦ Scheme.Modules.subsingleton_cohomology_one_X₁_of_surjective_sections hS'
        (hm₂ m hm G hG 1 Nat.one_pos) hsurj⟩
  · obtain ⟨m₃, hm₃⟩ := @fujita_vanishing_globallyGenerated k _ X _ _ A hA S.X₃ hCoh₃
    refine ⟨max m₂ m₃, fun m hm G hG ↦ ?_⟩
    have hS' : ((S.map (tensorRight (A.zpow m).obj)).map (tensorRight G.obj)).ShortExact :=
      shortExact_map_tensorRight_invertible G (shortExact_map_tensorRight_invertible (A.zpow m) hS)
    have hAcyc₂ : Scheme.Modules.IsCohomologicallyAcyclic ((S.X₂ ⊗ (A.zpow m).obj) ⊗ G.obj) :=
      Scheme.Modules.isCohomologicallyAcyclic_iff_forall_pos.mpr
        (hm₂ m ((le_max_left m₂ m₃).trans hm) G hG)
    have hAcyc₃ : Scheme.Modules.IsCohomologicallyAcyclic ((S.X₃ ⊗ (A.zpow m).obj) ⊗ G.obj) :=
      Scheme.Modules.isCohomologicallyAcyclic_iff_forall_pos.mpr
        (hm₃ m ((le_max_right m₂ m₃).trans hm) G hG)
    exact ⟨fun q hq ↦ Scheme.Modules.subsingleton_cohomology_X₁ hS' (q - 1) q (by omega)
        (hm₃ m ((le_max_right m₂ m₃).trans hm) G hG (q - 1) (by omega))
        (hm₂ m ((le_max_left m₂ m₃).trans hm) G hG q (by omega)),
      Scheme.Modules.isCohomologicallyAcyclic_X₁_iff_surjective_sections hS' hAcyc₂ hAcyc₃⟩

/-- **Characteristic-zero uniform Kodaira vanishing and acyclicity for arbitrary invertible
sheaves**: on a smooth projective `k`-scheme `X` of relative dimension `d` over a
characteristic-zero field `k`, given an ample invertible sheaf `A` and an arbitrary invertible sheaf
`N`, there exists `m₀ : ℤ` (proved directly from `kodaira_vanishing` and ample absorption, without
invoking Fujita vanishing) such that for every `m ≥ m₀` and every globally generated invertible
sheaf `G`, `(N ⊗ A^{⊗ m}) ⊗ G` is cohomologically acyclic (`H^q = 0` for all `q > 0`). -/
theorem kodaira_uniform_globallyGenerated_vanishing (k : Type u) [Field k] [CharZero k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]
    (A : InvertibleSheaf X) (hA : A.IsAmple) (N : InvertibleSheaf X) :
    ∃ m₀ : ℤ, ∀ m : ℤ, m₀ ≤ m →
      ∀ (G : InvertibleSheaf X), G.IsGloballyGenerated →
        Scheme.Modules.IsCohomologicallyAcyclic ((N.obj ⊗ (A.zpow m).obj) ⊗ G.obj) ∧
        ∀ q : ℕ, 0 < q →
          Subsingleton (Cohomology ((N.obj ⊗ (A.zpow m).obj) ⊗ G.obj) q) := by
  have : Smooth (X ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  let ω : LineBundleClass X := LineBundleClass.mk (canonicalSheaf k X)
  obtain ⟨n₀, _, hamp⟩ :=
    (InvertibleSheaf.isAmple_iff.mp hA).exists_forall_ge_inv_mul_globallyGenerated_isAmple
      ω (LineBundleClass.mk N)
  refine ⟨(n₀ : ℤ), fun m hm G hG ↦ ?_⟩
  have hvan : ∀ q : ℕ, 0 < q →
      Subsingleton (Cohomology ((N.obj ⊗ (A.zpow m).obj) ⊗ G.obj) q) := by
    intro q hq
    lift m to ℕ using (by omega : 0 ≤ m)
    have hmn : n₀ ≤ m := by omega
    have hg : (LineBundleClass.mk G).IsGloballyGenerated :=
      LineBundleClass.isGloballyGenerated_mk_iff.mpr hG
    obtain ⟨K, hKmk⟩ := LineBundleClass.mk_surjective
      (ω⁻¹ * (LineBundleClass.mk N * LineBundleClass.mk A ^ m * LineBundleClass.mk G))
    have hK : K.IsAmple := by
      rw [InvertibleSheaf.isAmple_iff, hKmk]
      exact hamp hg hmn
    have hClass :
        LineBundleClass.mk (InvertibleSheaf.tensorProduct (canonicalSheaf k X) K) =
        LineBundleClass.mk
          (InvertibleSheaf.tensorProduct (InvertibleSheaf.tensorProduct N (A.zpow (m : ℤ))) G) := by
      rw [LineBundleClass.mk_tensorProduct, hKmk, show LineBundleClass.mk (canonicalSheaf k X) = ω
          from rfl, mul_inv_cancel_left, LineBundleClass.mk_tensorProduct,
        LineBundleClass.mk_tensorProduct, InvertibleSheaf.mk_zpow, zpow_natCast]
    obtain ⟨eClass⟩ := LineBundleClass.mk_eq_mk_iff.mp hClass
    let e : (canonicalSheaf k X).obj ⊗ K.obj ≅ (N.obj ⊗ (A.zpow (m : ℤ)).obj) ⊗ G.obj :=
      (InvertibleSheaf.tensorProductObjIso (canonicalSheaf k X) K).symm ≪≫
        eClass ≪≫
        InvertibleSheaf.tensorProductObjIso (InvertibleSheaf.tensorProduct N (A.zpow (m : ℤ))) G ≪≫
        whiskerRightIso (InvertibleSheaf.tensorProductObjIso N (A.zpow (m : ℤ))) G.obj
    exact (subsingleton_cohomology_congr e q).mp (kodaira_vanishing_ample k X d K hK hq)
  exact ⟨Scheme.Modules.isCohomologicallyAcyclic_iff_forall_pos.mpr hvan, hvan⟩

end FujitaAndKodairaCorollaries

end AlgebraicGeometry
