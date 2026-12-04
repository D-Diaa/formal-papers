module

public import PaperLib.NumberTheory.Selmer.Duality
public import PaperLib.NumberTheory.Selmer.SingularQuotient
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.FractionRing

import PaperLib.NumberTheory.Selmer.EulerCharacteristic
import PaperLib.RingTheory.DiscreteValuationRing.TorsionLength
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import TauCeti.LinearAlgebra.LinearMap.Cardinality

/-!
# Poitou–Tate Reciprocity, Singular Quotient Pairings, and Euler-System Selmer Bounds

This module develops local singular residue projections, transverse Kolyvagin local modifications,
induced local singular pairings, Poitou–Tate global reciprocity annihilation for Kolyvagin
derivative classes and base zeta elements, Pontryagin–Matlis fraction-quotient torsion duality, and
the resulting index divisibility, Jordan–Hölder length, annihilator, and unit-valuation vanishing
theorems for Bloch–Kato Selmer modules, following K. Rubin (*Euler Systems*, Annals of Mathematics
Studies, vol. 147, Princeton University Press, 2000, Theorem 2.2.3) and K. Kato (*p-adic Hodge
theory and values of zeta functions of modular forms*, *Astérisque*, vol. 295, Société Mathématique
de France, 2004, Theorem 14.2).

## Main declarations

* `NumberTheory.Selmer.singularResidueProj`, `NumberTheory.Selmer.transverseSingularMap`,
  `NumberTheory.Selmer.transverseSingularEquiv`, `NumberTheory.Selmer.kolyvaginModifiedStructure`,
  `NumberTheory.Selmer.inducedSingularPairing`: local singular residue projections, transverse
  Kolyvagin complements, Kolyvagin-modified Selmer structures, and induced local singular pairings.
* `NumberTheory.Selmer.kolyvagin_reciprocity_sum_eq_zero`,
  `NumberTheory.Selmer.kolyvagin_strict_at_p_sum_eq_zero`,
  `NumberTheory.Selmer.kolyvagin_single_prime_reciprocity`,
  `NumberTheory.Selmer.kolyvagin_single_prime_strict_at_p_eq_zero`,
  `NumberTheory.Selmer.zeta_base_class_local_orthogonality_at_p`,
  `NumberTheory.Selmer.strict_at_p_selmer_eq_bot_of_kolyvagin_detection`,
  `NumberTheory.Selmer.strict_at_p_selmer_annihilated_of_kolyvagin_defect`: Poitou–Tate global
  reciprocity annihilation laws for multi-prime Kolyvagin derivatives, single-prime Kolyvagin
  derivatives, and base zeta elements.
* `NumberTheory.Selmer.fractionQuotient`, `NumberTheory.Selmer.quotientSpanToFractionTorsion`,
  `NumberTheory.Selmer.quotientSpanEquivFractionTorsion`,
  `NumberTheory.Selmer.natCard_fractionTorsion_eq_quotient_span`,
  `NumberTheory.Selmer.length_fractionTorsion_eq_quotient_span`: discrete Pontryagin–Matlis
  dualizing module `K ⧸ R` and canonical `R`-linear isomorphism `R ⧸ (a) ≃ₗ[R] (K ⧸ R)[a]`.
* `NumberTheory.Selmer.dualExpElement`, `NumberTheory.Selmer.localTateFunctional`,
  `NumberTheory.Selmer.selmerQuotientStrictifyToTorsion`,
  `NumberTheory.Selmer.finite_selmer_of_expDual_ne_zero`,
  `NumberTheory.Selmer.natCard_selmer_dvd_index_mul_strict`,
  `NumberTheory.Selmer.length_selmer_le_addVal_add_length_strict`,
  `NumberTheory.Selmer.selmer_annihilated_by_defect_mul_expDual`,
  `NumberTheory.Selmer.selmer_eq_bot_of_isUnit_expDual`: dual exponential torsion embedding,
  Selmer index divisibility, discrete valuation ring length bound, defect-product annihilation, and
  unit-valuation Selmer vanishing.
* `NumberTheory.Selmer.exists_zmodNine_nontrivial_singular_selmer_bound`,
  `NumberTheory.Selmer.exists_int_fractionQuotient_nontrivial_selmer_bound`,
  `NumberTheory.Selmer.exists_infinite_selmer_when_expDual_eq_zero`: two concrete non-degenerate
  ground realizations over `ZMod 9` and `ℤ` / `ℚ ⧸ ℤ`, together with a sharpness counterexample
  exhibiting an infinite Selmer group when `exp*(loc_p(z_1)) = 0`.
-/

@[expose] public section

open CategoryTheory NumberTheory

namespace NumberTheory.Selmer

/-! ### 1. Singular Residue Projections, Transverse Complements, and Induced Singular Pairings -/

section SingularResidueAndTransverse

variable {R V : Type*} {Hloc : V → Type*} [Ring R]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]

/-- The local singular residue projection `∂_v : Hloc v →ₗ[R] Hloc v ⧸ F.localCond v` sending each
local cohomology class at `v` to its coset modulo the finite local condition `F.localCond v`. -/
def singularResidueProj (F : LinearSelmerStructure R Hloc) (v : V) :
    Hloc v →ₗ[R] Hloc v ⧸ F.localCond v :=
  (F.localCond v).mkQ

/-- Definitional equation for `singularResidueProj F v`. -/
theorem singularResidueProj_def (F : LinearSelmerStructure R Hloc) (v : V) :
    singularResidueProj F v = (F.localCond v).mkQ :=
  rfl

/-- Evaluating `singularResidueProj F v` on `z : Hloc v` returns the quotient class of `z`. -/
@[scoped simp, scoped grind =]
theorem singularResidueProj_apply (F : LinearSelmerStructure R Hloc) (v : V) (z : Hloc v) :
    singularResidueProj F v z = Submodule.Quotient.mk z :=
  rfl

/-- The kernel of `singularResidueProj F v` equals the local condition `F.localCond v`. -/
theorem ker_singularResidueProj (F : LinearSelmerStructure R Hloc) (v : V) :
    LinearMap.ker (singularResidueProj F v) = F.localCond v :=
  Submodule.ker_mkQ (F.localCond v)

/-- The local singular residue projection `singularResidueProj F v` is surjective. -/
theorem singularResidueProj_surjective (F : LinearSelmerStructure R Hloc) (v : V) :
    Function.Surjective (singularResidueProj F v) :=
  Submodule.mkQ_surjective (F.localCond v)

/-- A local class `z : Hloc v` maps to `0` under `singularResidueProj F v` if and only if
`z ∈ F.localCond v`. -/
theorem singularResidueProj_eq_zero_iff (F : LinearSelmerStructure R Hloc) (v : V) {z : Hloc v} :
    singularResidueProj F v z = 0 ↔ z ∈ F.localCond v :=
  Submodule.Quotient.mk_eq_zero (F.localCond v)

/-- Restriction of `singularResidueProj F v` to a local Kolyvagin transverse submodule
`Lv : Submodule R (Hloc v)`. -/
def transverseSingularMap (F : LinearSelmerStructure R Hloc) (v : V)
    (Lv : Submodule R (Hloc v)) :
    Lv →ₗ[R] Hloc v ⧸ F.localCond v :=
  (singularResidueProj F v).comp Lv.subtype

/-- Evaluating `transverseSingularMap F v Lv` on `x : Lv` returns the singular class of `x.1`. -/
@[scoped simp, scoped grind =]
theorem transverseSingularMap_apply (F : LinearSelmerStructure R Hloc) (v : V)
    (Lv : Submodule R (Hloc v)) (x : Lv) :
    transverseSingularMap F v Lv x = Submodule.Quotient.mk x.1 :=
  rfl

/-- If `F.localCond v` and `Lv` are disjoint, `transverseSingularMap F v Lv` has trivial kernel. -/
theorem ker_transverseSingularMap_eq_bot {F : LinearSelmerStructure R Hloc} {v : V}
    {Lv : Submodule R (Hloc v)} (hdisj : Disjoint (F.localCond v) Lv) :
    LinearMap.ker (transverseSingularMap F v Lv) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker, transverseSingularMap_apply, Submodule.Quotient.mk_eq_zero] at hx
  have hmem : x.1 ∈ F.localCond v ⊓ Lv := ⟨hx, x.2⟩
  rw [hdisj.eq_bot, Submodule.mem_bot] at hmem
  exact Subtype.ext hmem

/-- If `F.localCond v ⊔ Lv = ⊤`, `transverseSingularMap F v Lv` is surjective (`range = ⊤`). -/
theorem range_transverseSingularMap_eq_top {F : LinearSelmerStructure R Hloc} {v : V}
    {Lv : Submodule R (Hloc v)} (hsup : F.localCond v ⊔ Lv = ⊤) :
    LinearMap.range (transverseSingularMap F v Lv) = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro q
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (F.localCond v) q
  have hz : z ∈ F.localCond v ⊔ Lv := hsup ▸ Submodule.mem_top
  rcases Submodule.mem_sup.mp hz with ⟨a, ha, b, hb, rfl⟩
  refine ⟨⟨b, hb⟩, ?_⟩
  rw [transverseSingularMap_apply, Submodule.Quotient.eq]
  have hba : b - (a + b) = -a := by abel
  change b - (a + b) ∈ F.localCond v
  rw [hba]
  exact (F.localCond v).neg_mem ha

/-- Canonical `R`-linear isomorphism `Lv ≃ₗ[R] Hloc v ⧸ F.localCond v` induced by
`transverseSingularMap` whenever `F.localCond v` and `Lv` are complementary submodules. -/
noncomputable def transverseSingularEquiv {F : LinearSelmerStructure R Hloc} {v : V}
    {Lv : Submodule R (Hloc v)} (hcompl : IsCompl (F.localCond v) Lv) :
    Lv ≃ₗ[R] Hloc v ⧸ F.localCond v :=
  LinearEquiv.ofBijective (transverseSingularMap F v Lv)
    ⟨LinearMap.ker_eq_bot.mp (ker_transverseSingularMap_eq_bot hcompl.disjoint),
      LinearMap.range_eq_top.mp (range_transverseSingularMap_eq_top hcompl.sup_eq_top)⟩

/-- Evaluating `transverseSingularEquiv` on `x : Lv` produces `Submodule.Quotient.mk x.1`. -/
@[scoped simp, scoped grind =]
theorem transverseSingularEquiv_apply {F : LinearSelmerStructure R Hloc} {v : V}
    {Lv : Submodule R (Hloc v)} (hcompl : IsCompl (F.localCond v) Lv) (x : Lv) :
    transverseSingularEquiv hcompl x = Submodule.Quotient.mk x.1 :=
  rfl

/-- For every singular class `q`, the inverse `transverseSingularEquiv hcompl` lifts `q` into `Lv`
with matching quotient image. -/
theorem transverseSingularEquiv_symm_mem {F : LinearSelmerStructure R Hloc} {v : V}
    {Lv : Submodule R (Hloc v)} (hcompl : IsCompl (F.localCond v) Lv)
    (q : Hloc v ⧸ F.localCond v) :
    ((transverseSingularEquiv hcompl).symm q : Hloc v) ∈ Lv ∧
      singularResidueProj F v ((transverseSingularEquiv hcompl).symm q : Hloc v) = q :=
  ⟨((transverseSingularEquiv hcompl).symm q).2,
    (transverseSingularEquiv hcompl).apply_symm_apply q⟩

/-- Kolyvagin-modified Selmer structure `(F.relax {p}).replace S L` obtained by relaxing `F` at a
distinguished place `p` and replacing local conditions along `S` by transverse conditions `L`. -/
noncomputable def kolyvaginModifiedStructure (F : LinearSelmerStructure R Hloc) (p : V)
    (S : Set V) (L : LinearSelmerStructure R Hloc) : LinearSelmerStructure R Hloc :=
  (F.relax {p}).replace S L

/-- Definitional equation for `kolyvaginModifiedStructure F p S L`. -/
theorem kolyvaginModifiedStructure_def (F : LinearSelmerStructure R Hloc) (p : V)
    (S : Set V) (L : LinearSelmerStructure R Hloc) :
    kolyvaginModifiedStructure F p S L = (F.relax {p}).replace S L :=
  rfl

/-- When `p ∉ S`, `kolyvaginModifiedStructure F p S L` has local condition `⊤` at `p`. -/
theorem kolyvaginModifiedStructure_localCond_at_p (F : LinearSelmerStructure R Hloc) {p : V}
    {S : Set V} (hpS : p ∉ S) (L : LinearSelmerStructure R Hloc) :
    (kolyvaginModifiedStructure F p S L).localCond p = ⊤ := by
  rw [kolyvaginModifiedStructure_def, LinearSelmerStructure.replace_localCond_of_notMem hpS,
    LinearSelmerStructure.relax_localCond_of_mem (Set.mem_singleton p)]

/-- At any Kolyvagin place `v ∈ S`, `kolyvaginModifiedStructure F p S L` imposes `L.localCond v`. -/
theorem kolyvaginModifiedStructure_localCond_of_mem (F : LinearSelmerStructure R Hloc) (p : V)
    {S : Set V} {v : V} (hv : v ∈ S) (L : LinearSelmerStructure R Hloc) :
    (kolyvaginModifiedStructure F p S L).localCond v = L.localCond v :=
  LinearSelmerStructure.replace_localCond_of_mem hv

/-- Outside `{p} ∪ S`, `kolyvaginModifiedStructure F p S L` retains `F.localCond v`. -/
theorem kolyvaginModifiedStructure_localCond_of_notMem (F : LinearSelmerStructure R Hloc) {p : V}
    {S : Set V} {v : V} (hvp : v ≠ p) (hvS : v ∉ S) (L : LinearSelmerStructure R Hloc) :
    (kolyvaginModifiedStructure F p S L).localCond v = F.localCond v := by
  rw [kolyvaginModifiedStructure_def, LinearSelmerStructure.replace_localCond_of_notMem hvS,
    LinearSelmerStructure.relax_localCond_of_notMem (Set.notMem_singleton_iff.mpr hvp)]

/-- Every Kolyvagin-modified Selmer structure `kolyvaginModifiedStructure F p S L` refines the
`({p} ∪ S)`-relaxed Selmer structure `F.relax ({p} ∪ S)`. -/
theorem kolyvaginModifiedStructure_le_relax (F : LinearSelmerStructure R Hloc) (p : V)
    (S : Set V) (L : LinearSelmerStructure R Hloc) :
    kolyvaginModifiedStructure F p S L ≤ F.relax ({p} ∪ S) := by
  intro v
  by_cases hvS : v ∈ S
  · rw [F.relax_localCond_of_mem (Set.mem_union_right {p} hvS)]
    exact le_top
  · by_cases hvp : v = p
    · subst hvp
      rw [F.relax_localCond_of_mem (Set.mem_union_left S (Set.mem_singleton v))]
      exact le_top
    · rw [kolyvaginModifiedStructure_localCond_of_notMem F hvp hvS L]
      have hnot : v ∉ ({p} : Set V) ∪ S := fun hu ↦
        hu.elim (fun hp ↦ hvp (Set.mem_singleton_iff.mp hp)) hvS
      rw [F.relax_localCond_of_notMem hnot]

/-- Global inclusion of the Kolyvagin-modified Selmer module into the `({p} ∪ S)`-relaxed Selmer
module. -/
theorem selmerModule_kolyvaginModified_le_relax {Hglob : Type*} [AddCommGroup Hglob]
    [Module R Hglob] (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) (F : LinearSelmerStructure R Hloc)
    (p : V) (S : Set V) (L : LinearSelmerStructure R Hloc) :
    selmerModule loc (kolyvaginModifiedStructure F p S L) ≤
      selmerModule loc (F.relax ({p} ∪ S)) :=
  selmerModule_mono_of_le (kolyvaginModifiedStructure_le_relax F p S L)

end SingularResidueAndTransverse

section InducedSingularPairing

variable {R V D : Type*} {Hloc HlocDual : V → Type*}
  [CommRing R] [AddCommGroup D] [Module R D]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module R (HlocDual v)]

/-- The induced `R`-bilinear local singular pairing
`(Hloc v ⧸ F.localCond v) →ₗ[R] G.localCond v →ₗ[R] D` attached to mutually orthogonal Selmer
structures `F` and `G` under `B`. -/
def inducedSingularPairing
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G) (v : V) :
    (Hloc v ⧸ F.localCond v) →ₗ[R] G.localCond v →ₗ[R] D :=
  (F.localCond v).liftQ
    (((B v).flip.comp (G.localCond v).subtype).flip)
    (fun x hx ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun w ↦
      areMutuallyOrthogonalSelmer_iff.mp horth v x hx w.1 w.2)

/-- Factorization identity `(inducedSingularPairing horth v) ∘ₗ (singularResidueProj F v)` for the
induced local singular pairing. -/
theorem inducedSingularPairing_def
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G) (v : V) :
    (inducedSingularPairing horth v).comp (singularResidueProj F v) =
      ((B v).flip.comp (G.localCond v).subtype).flip :=
  Submodule.liftQ_mkQ _ _ _

/-- Evaluating `inducedSingularPairing horth v` on `singularResidueProj F v z` and `w` returns
`B v z w.1`. -/
@[scoped simp, scoped grind =]
theorem inducedSingularPairing_apply_mk
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G) (v : V)
    (z : Hloc v) (w : G.localCond v) :
    inducedSingularPairing horth v (Submodule.Quotient.mk z) w = B v z w.1 :=
  rfl

/-- If `F.localCond v` equals the left orthogonal complement of `G.localCond v` under `B v`, then
`inducedSingularPairing horth v` is left-separating. -/
theorem inducedSingularPairing_separatingLeft_of_doubleOrthogonal
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G) (v : V)
    (hdouble : (G.localCond v).orthogonalBilin (B v).flip ≤ F.localCond v) :
    (inducedSingularPairing horth v).SeparatingLeft := by
  intro q hq
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (F.localCond v) q
  rw [Submodule.Quotient.mk_eq_zero]
  exact hdouble fun y hy ↦ hq ⟨y, hy⟩

/-- Cochain-complex singular pairing compatibility: on Nekovář's singular quotient complex
`singularQuotientComplex (gDual v)`, any cocycle `(u', 0)` with zero ambient local component lies
in the left kernel of `localSingularPairing`. -/
theorem localSingularPairing_ker_ge_image {ι : Type}
    {UDual ClocDual U Cloc Eloc : ι → CochainComplex (ModuleCat R) ℤ}
    (gDual : ∀ v : ι, UDual v ⟶ ClocDual v) (g : ∀ v : ι, U v ⟶ Cloc v)
    (cupLoc : ∀ (v : ι) (p q : ℤ),
      (ClocDual v).X p →ₗ[R] (Cloc v).X q →ₗ[R] (Eloc v).X (p + q))
    (inv : ∀ v : ι, (Eloc v).X 2 →ₗ[R] D)
    (hlocLeibniz : ∀ (v : ι) (p q : ℤ) (x : (ClocDual v).X p) (y : (Cloc v).X q),
      ((Eloc v).d (p + q) (p + q + 1)).hom (cupLoc v p q x y) =
        ((Eloc v).XIsoOfEq (by omega : p + 1 + q = p + q + 1)).hom.hom
            (cupLoc v (p + 1) q (((ClocDual v).d p (p + 1)).hom x) y) +
          p.negOnePow • ((Eloc v).XIsoOfEq (by omega : p + (q + 1) = p + q + 1)).hom.hom
            (cupLoc v p (q + 1) x (((Cloc v).d q (q + 1)).hom y)))
    (horth : ∀ (v : ι) (p q : ℤ) (x : (UDual v).X p) (y : (U v).X q),
      cupLoc v p q (((gDual v).f p).hom x) (((g v).f q).hom y) = 0)
    (hinv_d : ∀ (v : ι) (b : (Eloc v).X 1), inv v (((Eloc v).d 1 2).hom b) = 0)
    (v : ι) (i : ℤ) (u' : (UDual v).X (i + 1))
    (hcycle : ((singularQuotientComplex (gDual v)).d i (i + 1)).hom
      (singMk (gDual v) u' 0) = 0)
    (z : (U v).homology (2 - i)) :
    localSingularPairing gDual g cupLoc inv hlocLeibniz horth hinv_d v i
      (((singularQuotientComplex (gDual v)).homologyπ i).hom
        ((singularQuotientComplex (gDual v)).moduleCatCyclesMk
          (singMk (gDual v) u' 0) (i + 1) (by simp) hcycle)) z = 0 := by
  obtain ⟨cz, rfl⟩ := (U v).moduleCat_homologyπ_surjective (2 - i) z
  let u0 := (U v).iCycles (2 - i) cz
  have hu0 : ((U v).d (2 - i) (2 - i + 1)).hom u0 = 0 :=
    (U v).moduleCat_d_iCycles_apply (2 - i) (2 - i + 1) cz
  have hcz_eq : ((U v).homologyπ (2 - i)).hom cz =
      ((U v).homologyπ (2 - i)).hom
        ((U v).moduleCatCyclesMk u0 (2 - i + 1) (by simp) hu0) := by
    congr 1
    exact (U v).moduleCat_iCycles_injective (2 - i)
      (HomologicalComplex.iCycles_moduleCatCyclesMk ..).symm
  rw [hcz_eq, localSingularPairing_homologyπ]
  simp [singSnd_singMk]

end InducedSingularPairing

/-! ### 2. Poitou–Tate Global Reciprocity Annihilation for Kolyvagin Derivative Classes -/

section KolyvaginReciprocity

variable {R V D Hglob HglobDual : Type*} {Hloc HlocDual : V → Type*}
  [CommRing R] [AddCommGroup D] [Module R D]
  [AddCommGroup Hglob] [Module R Hglob]
  [AddCommGroup HglobDual] [Module R HglobDual]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module R (HlocDual v)]

/-- **Multi-prime Kolyvagin–Poitou–Tate reciprocity law** (Rubin 2000, Theorem 2.2.3): for any
distinguished place `p`, finite set `Rkol` of Kolyvagin places with `p ∉ Rkol`, relaxed derivative
class `κ ∈ selmerModule loc (F.relax (insert p Rkol))`, and dual Selmer class
`s ∈ selmerModule locDual G`, the sum of local singular pairings over `Rkol` plus the local
singular pairing at `p` vanishes in `D`. -/
theorem kolyvagin_reciprocity_sum_eq_zero
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G)
    {p : V} {Rkol : Finset V} (hp : p ∉ Rkol)
    {κ : Hglob} (hκ : κ ∈ selmerModule loc (F.relax (({p} : Set V) ∪ (Rkol : Set V))))
    (s : selmerModule locDual G) :
    (∑ ℓ ∈ Rkol,
        inducedSingularPairing horth ℓ (singularResidueProj F ℓ (loc ℓ κ))
          ⟨locDual ℓ s.1, mem_selmerModule_iff.mp s.2 ℓ⟩) +
      inducedSingularPairing horth p (singularResidueProj F p (loc p κ))
        ⟨locDual p s.1, mem_selmerModule_iff.mp s.2 p⟩ = 0 := by
  classical
  have hsDual : s.1 ∈ selmerModule locDual (dualSelmerStructure B F) :=
    selmerModule_mono_of_le horth s.2
  have hset : ((insert p Rkol : Finset V) : Set V) = ({p} : Set V) ∪ (Rkol : Set V) := by
    ext v
    simp
  have hκ_ins : κ ∈ selmerModule loc (F.relax ((insert p Rkol : Finset V) : Set V)) := by
    rwa [hset]
  have hsum :=
    finsum_subset_sum_eq_zero_of_mem_relax_selmerModule hrec (insert p Rkol) hκ_ins hsDual
  rw [Finset.sum_insert hp, add_comm] at hsum
  exact hsum

/-- When the dual Selmer class `s` lies in the `p`-strictified Selmer module
`selmerModule locDual (G.strictify {p})`, the local pairing at `p` vanishes and the sum of local
singular pairings over `Rkol` equals `0`. -/
theorem kolyvagin_strict_at_p_sum_eq_zero
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G)
    {p : V} {Rkol : Finset V} (hp : p ∉ Rkol)
    {κ : Hglob} (hκ : κ ∈ selmerModule loc (F.relax (({p} : Set V) ∪ (Rkol : Set V))))
    {s : HglobDual} (hs : s ∈ selmerModule locDual (G.strictify {p})) :
    ∑ ℓ ∈ Rkol,
      inducedSingularPairing horth ℓ (singularResidueProj F ℓ (loc ℓ κ))
        ⟨locDual ℓ s, mem_selmerModule_iff.mp (selmerModule_strictify_le locDual G {p} hs) ℓ⟩ =
      0 := by
  have hsG : s ∈ selmerModule locDual G := selmerModule_strictify_le locDual G {p} hs
  have hsp : locDual p s = 0 := (mem_selmerModule_strictify_iff.mp hs).2 p (Set.mem_singleton p)
  have htot := kolyvagin_reciprocity_sum_eq_zero hrec horth hp hκ ⟨s, hsG⟩
  have hp0 :
      inducedSingularPairing horth p (singularResidueProj F p (loc p κ))
        ⟨locDual p s, mem_selmerModule_iff.mp hsG p⟩ = 0 := by
    rw [singularResidueProj_apply, inducedSingularPairing_apply_mk]
    change B p (loc p κ) (locDual p s) = 0
    rw [hsp, map_zero]
  rw [hp0, add_zero] at htot
  exact htot

/-- **Single-prime Kolyvagin reciprocity law**: for `ℓ ≠ p`, a two-place relaxed class
`κ_ℓ ∈ selmerModule loc (F.relax {p, ℓ})` pairs at `ℓ` with minus its local singular pairing at `p`
against any dual Selmer class `s`. -/
theorem kolyvagin_single_prime_reciprocity
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G)
    {p ℓ : V} (hpℓ : p ≠ ℓ)
    {κ : Hglob} (hκ : κ ∈ selmerModule loc (F.relax ({p, ℓ} : Set V)))
    (s : selmerModule locDual G) :
    inducedSingularPairing horth ℓ (singularResidueProj F ℓ (loc ℓ κ))
        ⟨locDual ℓ s.1, mem_selmerModule_iff.mp s.2 ℓ⟩ =
      -(inducedSingularPairing horth p (singularResidueProj F p (loc p κ))
        ⟨locDual p s.1, mem_selmerModule_iff.mp s.2 p⟩) := by
  have hp_notMem : p ∉ ({ℓ} : Finset V) := by simpa using hpℓ
  have hset : ({p} : Set V) ∪ (({ℓ} : Finset V) : Set V) = ({p, ℓ} : Set V) := by
    ext v
    simp [or_comm]
  have hκ' : κ ∈ selmerModule loc (F.relax (({p} : Set V) ∪ (({ℓ} : Finset V) : Set V))) := by
    rwa [hset]
  have hsum := kolyvagin_reciprocity_sum_eq_zero hrec horth hp_notMem hκ' s
  rw [Finset.sum_singleton] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- Against a `p`-strict dual Selmer class `s ∈ selmerModule locDual (G.strictify {p})`, any
two-place relaxed Kolyvagin class `κ ∈ selmerModule loc (F.relax {p, ℓ})` (`p ≠ ℓ`) pairs to `0`
at `ℓ`. -/
theorem kolyvagin_single_prime_strict_at_p_eq_zero
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G)
    {p ℓ : V} (hpℓ : p ≠ ℓ)
    {κ : Hglob} (hκ : κ ∈ selmerModule loc (F.relax ({p, ℓ} : Set V)))
    {s : HglobDual} (hs : s ∈ selmerModule locDual (G.strictify {p})) :
    inducedSingularPairing horth ℓ (singularResidueProj F ℓ (loc ℓ κ))
      ⟨locDual ℓ s, mem_selmerModule_iff.mp (selmerModule_strictify_le locDual G {p} hs) ℓ⟩ =
      0 := by
  have hp_notMem : p ∉ ({ℓ} : Finset V) := by simpa using hpℓ
  have hset : ({p} : Set V) ∪ (({ℓ} : Finset V) : Set V) = ({p, ℓ} : Set V) := by
    ext v
    simp [or_comm]
  have hκ' : κ ∈ selmerModule loc (F.relax (({p} : Set V) ∪ (({ℓ} : Finset V) : Set V))) := by
    rwa [hset]
  simpa using kolyvagin_strict_at_p_sum_eq_zero hrec horth hp_notMem hκ' hs

/-- **Base zeta-element local orthogonality at `p`**: any `{p}`-relaxed class
`z₁ ∈ selmerModule loc (F.relax {p})` pairs to `0` at `p` against every dual Selmer class
`s ∈ selmerModule locDual G`. -/
theorem zeta_base_class_local_orthogonality_at_p
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G)
    (p : V) {z₁ : Hglob} (hz₁ : z₁ ∈ selmerModule loc (F.relax {p}))
    (s : selmerModule locDual G) :
    inducedSingularPairing horth p (singularResidueProj F p (loc p z₁))
      ⟨locDual p s.1, mem_selmerModule_iff.mp s.2 p⟩ = 0 := by
  have hp_notMem : p ∉ (∅ : Finset V) := Finset.notMem_empty p
  have hset : ({p} : Set V) ∪ ((∅ : Finset V) : Set V) = ({p} : Set V) := by simp
  have hz₁' : z₁ ∈ selmerModule loc (F.relax (({p} : Set V) ∪ ((∅ : Finset V) : Set V))) := by
    rwa [hset]
  simpa using kolyvagin_reciprocity_sum_eq_zero hrec horth hp_notMem hz₁' s

/-- **Kolyvagin prime-by-prime rigidity**: if every nonzero `p`-strict dual Selmer class is
detected at some Kolyvagin place `ℓ ≠ p` by a two-place relaxed Kolyvagin derivative class in
`selmerModule loc (F.relax {p, ℓ})`, then `selmerModule locDual (G.strictify {p}) = ⊥`. -/
theorem strict_at_p_selmer_eq_bot_of_kolyvagin_detection
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G) (p : V)
    (hdetect : ∀ s ∈ selmerModule locDual (G.strictify {p}), s ≠ 0 →
      ∃ ℓ : V, p ≠ ℓ ∧ ∃ κ ∈ selmerModule loc (F.relax ({p, ℓ} : Set V)),
        B ℓ (loc ℓ κ) (locDual ℓ s) ≠ 0) :
    selmerModule locDual (G.strictify {p}) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro s hs
  by_contra hs0
  rcases hdetect s hs hs0 with ⟨ℓ, hpℓ, κ, hκ, hne⟩
  have hzero := kolyvagin_single_prime_strict_at_p_eq_zero hrec horth hpℓ hκ hs
  rw [singularResidueProj_apply, inducedSingularPairing_apply_mk] at hzero
  exact hne hzero

/-- **Kolyvagin defect annihilation**: if an Euler-system defect scalar `c_kol : R` has the
property that every `p`-strict dual Selmer class `s` with `c_kol • s ≠ 0` is detected at some
`ℓ ≠ p` by a class in `selmerModule loc (F.relax {p, ℓ})`, then `c_kol` annihilates
`selmerModule locDual (G.strictify {p})`. -/
theorem strict_at_p_selmer_annihilated_of_kolyvagin_defect
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G) (p : V) (c_kol : R)
    (hdetect : ∀ s ∈ selmerModule locDual (G.strictify {p}), c_kol • s ≠ 0 →
      ∃ ℓ : V, p ≠ ℓ ∧ ∃ κ ∈ selmerModule loc (F.relax ({p, ℓ} : Set V)),
        B ℓ (loc ℓ κ) (locDual ℓ (c_kol • s)) ≠ 0)
    {s : HglobDual} (hs : s ∈ selmerModule locDual (G.strictify {p})) :
    c_kol • s = 0 := by
  by_contra hcs
  have hcs_mem : c_kol • s ∈ selmerModule locDual (G.strictify {p}) :=
    (selmerModule locDual (G.strictify {p})).smul_mem c_kol hs
  rcases hdetect s hs hcs with ⟨ℓ, hpℓ, κ, hκ, hne⟩
  have hzero := kolyvagin_single_prime_strict_at_p_eq_zero hrec horth hpℓ hκ hcs_mem
  rw [singularResidueProj_apply, inducedSingularPairing_apply_mk] at hzero
  exact hne hzero

end KolyvaginReciprocity

/-! ### 3. Discrete Fraction-Quotient Dualizing Module and Pontryagin–Matlis Torsion Isomorphism -/

section FractionQuotientDuality

/-- The canonical discrete Pontryagin–Matlis dualizing `R`-module `K ⧸ R`, realized as the quotient
of a commutative `R`-algebra `K` by the image of `Algebra.linearMap R K` (specializing to `ℚ ⧸ ℤ`
and `ℚ_p ⧸ ℤ_p` when `K = Frac(R)`). -/
abbrev fractionQuotient (R K : Type*) [CommRing R] [CommRing K] [Algebra R K] : Type _ :=
  K ⧸ LinearMap.range (Algebra.linearMap R K)

section DomainFractionField

variable {R : Type*} [CommRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- Canonical `R`-linear map `(R ⧸ Ideal.span {a}) →ₗ[R] (fractionQuotient R K)[a]` sending
`r mod (a)` to `(r / a) mod R`. -/
noncomputable def quotientSpanToFractionTorsion {a : R} (ha : a ≠ 0) :
    (R ⧸ Ideal.span {a}) →ₗ[R] Submodule.torsionBy R (fractionQuotient R K) a :=
  (Ideal.span {a}).liftQ
    { toFun := fun r ↦
        ⟨Submodule.Quotient.mk (algebraMap R K r * (algebraMap R K a)⁻¹), by
          rw [Submodule.mem_torsionBy_iff]
          change Submodule.Quotient.mk (a • (algebraMap R K r * (algebraMap R K a)⁻¹)) = 0
          rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
          refine ⟨r, ?_⟩
          have haK : algebraMap R K a ≠ 0 := fun h0 ↦
            ha (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
          rw [Algebra.smul_def, Algebra.linearMap_apply]
          calc
            algebraMap R K r
              = algebraMap R K r * ((algebraMap R K a)⁻¹ * algebraMap R K a) := by
                rw [inv_mul_cancel₀ haK, mul_one]
            _ = algebraMap R K a * (algebraMap R K r * (algebraMap R K a)⁻¹) := by ring⟩
      map_add' := fun r₁ r₂ ↦ Subtype.ext <| by
        change Submodule.Quotient.mk (algebraMap R K (r₁ + r₂) * (algebraMap R K a)⁻¹) =
          Submodule.Quotient.mk (algebraMap R K r₁ * (algebraMap R K a)⁻¹) +
            Submodule.Quotient.mk (algebraMap R K r₂ * (algebraMap R K a)⁻¹)
        rw [map_add, add_mul, Submodule.Quotient.mk_add]
      map_smul' := fun c r ↦ Subtype.ext <| by
        change Submodule.Quotient.mk (algebraMap R K (c • r) * (algebraMap R K a)⁻¹) =
          c • Submodule.Quotient.mk (algebraMap R K r * (algebraMap R K a)⁻¹)
        rw [smul_eq_mul, map_mul, mul_assoc, ← Algebra.smul_def]
        rfl }
    (fun r hr ↦ by
      rcases Ideal.mem_span_singleton.mp hr with ⟨q, rfl⟩
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      change Submodule.Quotient.mk (algebraMap R K (a * q) * (algebraMap R K a)⁻¹) = 0
      rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
      refine ⟨q, ?_⟩
      have haK : algebraMap R K a ≠ 0 := fun h0 ↦
        ha (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
      rw [Algebra.linearMap_apply, map_mul, mul_right_comm, mul_inv_cancel₀ haK, one_mul])

/-- Evaluating `quotientSpanToFractionTorsion` on `Submodule.Quotient.mk r` gives
`(r / a) mod R`. -/
@[scoped simp, scoped grind =]
theorem quotientSpanToFractionTorsion_apply_mk {a : R} (ha : a ≠ 0) (r : R) :
    (quotientSpanToFractionTorsion (K := K) ha (Submodule.Quotient.mk r) :
      fractionQuotient R K) =
      Submodule.Quotient.mk (algebraMap R K r * (algebraMap R K a)⁻¹) :=
  rfl

/-- Canonical `R`-linear Pontryagin–Matlis torsion equivalence
`(R ⧸ Ideal.span {a}) ≃ₗ[R] Submodule.torsionBy R (fractionQuotient R K) a` for every nonzero
`a : R`. -/
noncomputable def quotientSpanEquivFractionTorsion {a : R} (ha : a ≠ 0) :
    (R ⧸ Ideal.span {a}) ≃ₗ[R] Submodule.torsionBy R (fractionQuotient R K) a :=
  LinearEquiv.ofBijective (quotientSpanToFractionTorsion ha)
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective (Ideal.span {a}) q
      rw [LinearMap.mem_ker, Subtype.ext_iff, Submodule.coe_zero,
        quotientSpanToFractionTorsion_apply_mk, Submodule.Quotient.mk_eq_zero,
        LinearMap.mem_range] at hq
      rcases hq with ⟨c, hc⟩
      rw [Algebra.linearMap_apply] at hc
      have haK : algebraMap R K a ≠ 0 := fun h0 ↦
        ha (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
      have hmul : algebraMap R K (a * c) = algebraMap R K r := by
        rw [map_mul, hc, mul_left_comm, mul_inv_cancel₀ haK, mul_one]
      rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
      exact ⟨c, (IsFractionRing.injective R K hmul).symm⟩,
     by
      rintro ⟨u, hu⟩
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      rw [Submodule.mem_torsionBy_iff] at hu
      change Submodule.Quotient.mk (a • x) = 0 at hu
      rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at hu
      rcases hu with ⟨r, hr⟩
      rw [Algebra.linearMap_apply, Algebra.smul_def] at hr
      have haK : algebraMap R K a ≠ 0 := fun h0 ↦
        ha (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
      refine ⟨Submodule.Quotient.mk r, Subtype.ext ?_⟩
      rw [quotientSpanToFractionTorsion_apply_mk, hr]
      congr 1
      calc
        (algebraMap R K a * x) * (algebraMap R K a)⁻¹
          = x * (algebraMap R K a * (algebraMap R K a)⁻¹) := by ring
        _ = x := by rw [mul_inv_cancel₀ haK, mul_one]⟩

/-- Evaluating `quotientSpanEquivFractionTorsion` on `Submodule.Quotient.mk r` gives
`(r / a) mod R`. -/
@[scoped simp, scoped grind =]
theorem quotientSpanEquivFractionTorsion_apply_mk {a : R} (ha : a ≠ 0) (r : R) :
    (quotientSpanEquivFractionTorsion (K := K) ha (Submodule.Quotient.mk r) :
      fractionQuotient R K) =
      Submodule.Quotient.mk (algebraMap R K r * (algebraMap R K a)⁻¹) :=
  rfl

variable (K) in
/-- For any nonzero `a : R`, the `a`-torsion of `fractionQuotient R K` has the same `Nat.card` as
`R ⧸ Ideal.span {a}`. -/
theorem natCard_fractionTorsion_eq_quotient_span {a : R} (ha : a ≠ 0) :
    Nat.card (Submodule.torsionBy R (fractionQuotient R K) a) =
      Nat.card (R ⧸ Ideal.span {a}) :=
  (Nat.card_congr (quotientSpanEquivFractionTorsion (K := K) ha).toEquiv).symm

variable (K) in
/-- For any nonzero `a : R`, the `a`-torsion of `fractionQuotient R K` has the same `R`-module
Jordan–Hölder length as `R ⧸ Ideal.span {a}`. -/
theorem length_fractionTorsion_eq_quotient_span {a : R} (ha : a ≠ 0) :
    Module.length R (Submodule.torsionBy R (fractionQuotient R K) a) =
      Module.length R (R ⧸ Ideal.span {a}) :=
  (quotientSpanEquivFractionTorsion (K := K) ha).symm.length_eq

end DomainFractionField

end FractionQuotientDuality

/-! ### 4. Dual Exponential Annihilation, Torsion Embedding, and Selmer Index Bounds -/

section SingularSelmerIndexBound

variable {R V D Hglob HglobDual : Type*} {Hloc HlocDual : V → Type*}
  [CommRing R] [AddCommGroup D] [Module R D]
  [AddCommGroup Hglob] [Module R Hglob]
  [AddCommGroup HglobDual] [Module R HglobDual]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module R (HlocDual v)]

/-- The scalar dual exponential coordinate `η_p(z) := expDual (∂_p (loc_p z)) ∈ R` of a global
cohomology class `z : Hglob` at place `p`. -/
def dualExpElement (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) (F : LinearSelmerStructure R Hloc)
    (p : V) (expDual : (Hloc p ⧸ F.localCond p) →ₗ[R] R) (z : Hglob) : R :=
  expDual (singularResidueProj F p (loc p z))

/-- Definitional equation for `dualExpElement loc F p expDual z`. -/
theorem dualExpElement_def (loc : ∀ v : V, Hglob →ₗ[R] Hloc v) (F : LinearSelmerStructure R Hloc)
    (p : V) (expDual : (Hloc p ⧸ F.localCond p) →ₗ[R] R) (z : Hglob) :
    dualExpElement loc F p expDual z = expDual (singularResidueProj F p (loc p z)) :=
  rfl

/-- The local Tate functional `ψ_p : G.localCond p →ₗ[R] D` determined by `inducedSingularPairing`
and an `R`-linear dual exponential isomorphism `eExp : (Hloc p ⧸ F.localCond p) ≃ₗ[R] R`, sending
`w` to `⟨eExp.symm 1, w⟩_p`. -/
def localTateFunctional
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G) (p : V)
    (eExp : (Hloc p ⧸ F.localCond p) ≃ₗ[R] R) :
    G.localCond p →ₗ[R] D :=
  inducedSingularPairing horth p (eExp.symm 1)

/-- Evaluating `localTateFunctional horth p eExp` on `w` equals `inducedSingularPairing` at
`eExp.symm 1` and `w`. -/
@[scoped simp, scoped grind =]
theorem localTateFunctional_apply
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G) (p : V)
    (eExp : (Hloc p ⧸ F.localCond p) ≃ₗ[R] R) (w : G.localCond p) :
    localTateFunctional horth p eExp w = inducedSingularPairing horth p (eExp.symm 1) w :=
  rfl

/-- Factorization of `inducedSingularPairing` through `eExp`: for every singular class `q` and local
dual class `w`, `⟨q, w⟩_p = eExp q • ψ_p w`. -/
theorem inducedSingularPairing_eq_dualExp_smul_functional
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G) (p : V)
    (eExp : (Hloc p ⧸ F.localCond p) ≃ₗ[R] R)
    (q : Hloc p ⧸ F.localCond p) (w : G.localCond p) :
    inducedSingularPairing horth p q w = eExp q • localTateFunctional horth p eExp w := by
  have hq : q = eExp q • eExp.symm 1 := by
    calc
      q = eExp.symm (eExp q) := (eExp.symm_apply_apply q).symm
      _ = eExp.symm (eExp q • (1 : R)) := by rw [smul_eq_mul, mul_one]
      _ = eExp q • eExp.symm 1 := eExp.symm.map_smul (eExp q) 1
  conv_lhs => rw [hq]
  rw [map_smul, LinearMap.smul_apply, localTateFunctional_apply]

/-- `localTateFunctional horth p eExp` is injective if and only if `inducedSingularPairing horth p`
is right-separating. -/
theorem injective_localTateFunctional_iff_separatingRight
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G) (p : V)
    (eExp : (Hloc p ⧸ F.localCond p) ≃ₗ[R] R) :
    Function.Injective (localTateFunctional horth p eExp) ↔
      (inducedSingularPairing horth p).SeparatingRight := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  constructor
  · intro hinj w hw
    apply hinj
    rw [LinearMap.mem_ker, localTateFunctional_apply]
    exact hw (eExp.symm 1)
  · intro hsep w hw
    rw [LinearMap.mem_ker] at hw
    refine hsep w fun q ↦ ?_
    rw [inducedSingularPairing_eq_dualExp_smul_functional horth p eExp q w, hw, smul_zero]

/-- **Local-at-`p` dual exponential annihilation**: under global reciprocity and right-separability
of `inducedSingularPairing horth p`, for any `z₁ ∈ selmerModule loc (F.relax {p})` and any
`s ∈ selmerModule locDual G`, `dualExpElement loc F p eExp.toLinearMap z₁` annihilates
`locDual p s`. -/
theorem dualExpElement_smul_locDual_eq_zero
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G) (p : V)
    (eExp : (Hloc p ⧸ F.localCond p) ≃ₗ[R] R)
    (hsep : (inducedSingularPairing horth p).SeparatingRight)
    {z₁ : Hglob} (hz₁ : z₁ ∈ selmerModule loc (F.relax {p}))
    {s : HglobDual} (hs : s ∈ selmerModule locDual G) :
    dualExpElement loc F p eExp.toLinearMap z₁ • locDual p s = 0 := by
  have hzero := zeta_base_class_local_orthogonality_at_p hrec horth p hz₁ ⟨s, hs⟩
  rw [inducedSingularPairing_eq_dualExp_smul_functional horth p eExp] at hzero
  have hinj := (injective_localTateFunctional_iff_separatingRight horth p eExp).mpr hsep
  let w : G.localCond p := ⟨locDual p s, mem_selmerModule_iff.mp hs p⟩
  have hw0 : localTateFunctional horth p eExp
      (dualExpElement loc F p eExp.toLinearMap z₁ • w) = 0 := by
    rw [map_smul]
    exact hzero
  exact congrArg Subtype.val (hinj (hw0.trans (map_zero _).symm))

/-- Scalar multiplication by `dualExpElement loc F p eExp.toLinearMap z₁` carries every global dual
Selmer class `s ∈ selmerModule locDual G` into the `p`-strictified Selmer module
`selmerModule locDual (G.strictify {p})`. -/
theorem dualExpElement_smul_mem_strictify_singleton
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G) (p : V)
    (eExp : (Hloc p ⧸ F.localCond p) ≃ₗ[R] R)
    (hsep : (inducedSingularPairing horth p).SeparatingRight)
    {z₁ : Hglob} (hz₁ : z₁ ∈ selmerModule loc (F.relax {p}))
    {s : HglobDual} (hs : s ∈ selmerModule locDual G) :
    dualExpElement loc F p eExp.toLinearMap z₁ • s ∈
      selmerModule locDual (G.strictify {p}) := by
  rw [mem_selmerModule_strictify_iff]
  refine ⟨(selmerModule locDual G).smul_mem _ hs, fun v hv ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hv, map_smul]
  exact dualExpElement_smul_locDual_eq_zero hrec horth p eExp hsep hz₁ hs

/-- Canonical `R`-linear map descending local Tate evaluation at `p` from the relative dual Selmer
quotient `Sel ⧸ Sel_{p}` into the `η_p(z₁)`-torsion submodule `D[η_p(z₁)]`. -/
noncomputable def selmerQuotientStrictifyToTorsion
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G) (p : V)
    (eExp : (Hloc p ⧸ F.localCond p) ≃ₗ[R] R)
    {z₁ : Hglob} (hz₁ : z₁ ∈ selmerModule loc (F.relax {p})) :
    (selmerModule locDual G ⧸
      (selmerModule locDual (G.strictify {p})).comap (selmerModule locDual G).subtype) →ₗ[R]
      Submodule.torsionBy R D (dualExpElement loc F p eExp.toLinearMap z₁) :=
  Submodule.liftQ
    ((selmerModule locDual (G.strictify {p})).comap (selmerModule locDual G).subtype)
    (((localTateFunctional horth p eExp).comp
      (((locDual p).comp (selmerModule locDual G).subtype).codRestrict
        (G.localCond p) (fun s ↦ mem_selmerModule_iff.mp s.2 p))).codRestrict
      (Submodule.torsionBy R D (dualExpElement loc F p eExp.toLinearMap z₁))
      (fun s ↦ by
        rw [Submodule.mem_torsionBy_iff]
        have hzero := zeta_base_class_local_orthogonality_at_p hrec horth p hz₁ s
        rw [inducedSingularPairing_eq_dualExp_smul_functional horth p eExp] at hzero
        exact hzero))
    (fun s hs ↦ by
      rw [Submodule.mem_comap, Submodule.subtype_apply, mem_selmerModule_strictify_iff] at hs
      have hsp : locDual p s.1 = 0 := hs.2 p (Set.mem_singleton p)
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      change localTateFunctional horth p eExp ⟨locDual p s.1, mem_selmerModule_iff.mp s.2 p⟩ = 0
      have hw0 : (⟨locDual p s.1, mem_selmerModule_iff.mp s.2 p⟩ : G.localCond p) = 0 :=
        Subtype.ext hsp
      rw [hw0, map_zero])

/-- When `inducedSingularPairing horth p` is right-separating, `selmerQuotientStrictifyToTorsion`
is injective (`Sel ⧸ Sel_{p} ↪ D[η_p(z₁)]`). -/
theorem selmerQuotientStrictifyToTorsion_injective
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G) (p : V)
    (eExp : (Hloc p ⧸ F.localCond p) ≃ₗ[R] R)
    (hsep : (inducedSingularPairing horth p).SeparatingRight)
    {z₁ : Hglob} (hz₁ : z₁ ∈ selmerModule loc (F.relax {p})) :
    Function.Injective (selmerQuotientStrictifyToTorsion hrec horth p eExp hz₁) := by
  have hinj := (injective_localTateFunctional_iff_separatingRight horth p eExp).mpr hsep
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro q hq
  obtain ⟨s, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [LinearMap.mem_ker] at hq
  have hraw : localTateFunctional horth p eExp ⟨locDual p s.1, mem_selmerModule_iff.mp s.2 p⟩ = 0 :=
    (congrArg Subtype.val hq).trans Submodule.coe_zero
  have hw0 : (⟨locDual p s.1, mem_selmerModule_iff.mp s.2 p⟩ : G.localCond p) = 0 :=
    hinj (hraw.trans (map_zero _).symm)
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
    mem_selmerModule_strictify_iff]
  refine ⟨s.2, fun v hv ↦ ?_⟩
  rw [Set.mem_singleton_iff.mp hv]
  exact congrArg Subtype.val hw0

private noncomputable def strictifyComapEquiv
    (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (G : LinearSelmerStructure R HlocDual) (p : V) :
    selmerModule locDual (G.strictify {p}) ≃ₗ[R]
      (selmerModule locDual (G.strictify {p})).comap (selmerModule locDual G).subtype where
  toFun x := ⟨⟨x.1, selmerModule_strictify_le locDual G {p} x.2⟩, x.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Defect-product Selmer annihilation**: if `c_def : R` annihilates the `p`-strict Selmer
submodule `selmerModule locDual (G.strictify {p})`, then `c_def * η_p(z₁)` annihilates the entire
dual Selmer module `selmerModule locDual G`. -/
theorem selmer_annihilated_by_defect_mul_expDual
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G) (p : V)
    (eExp : (Hloc p ⧸ F.localCond p) ≃ₗ[R] R)
    (hsep : (inducedSingularPairing horth p).SeparatingRight)
    {z₁ : Hglob} (hz₁ : z₁ ∈ selmerModule loc (F.relax {p}))
    {c_def : R}
    (hc : ∀ y ∈ selmerModule locDual (G.strictify {p}), c_def • y = 0)
    {s : HglobDual} (hs : s ∈ selmerModule locDual G) :
    (c_def * dualExpElement loc F p eExp.toLinearMap z₁) • s = 0 := by
  rw [mul_smul]
  exact hc _ (dualExpElement_smul_mem_strictify_singleton hrec horth p eExp hsep hz₁ hs)

/-- **Unit-valuation Selmer vanishing**: if `dualExpElement loc F p eExp.toLinearMap z₁` is a unit
in `R` and the `p`-strict Selmer submodule vanishes, then `selmerModule locDual G = ⊥`. -/
theorem selmer_eq_bot_of_isUnit_expDual
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G) (p : V)
    (eExp : (Hloc p ⧸ F.localCond p) ≃ₗ[R] R)
    (hsep : (inducedSingularPairing horth p).SeparatingRight)
    {z₁ : Hglob} (hz₁ : z₁ ∈ selmerModule loc (F.relax {p}))
    (hunit : IsUnit (dualExpElement loc F p eExp.toLinearMap z₁))
    (hstrict : selmerModule locDual (G.strictify {p}) = ⊥) :
    selmerModule locDual G = ⊥ := by
  rcases hunit with ⟨u, hu⟩
  rw [Submodule.eq_bot_iff]
  intro s hs
  have hmem := dualExpElement_smul_mem_strictify_singleton hrec horth p eExp hsep hz₁ hs
  rw [← hu, hstrict, Submodule.mem_bot] at hmem
  calc
    s = (1 : R) • s := (one_smul R s).symm
    _ = ((↑u⁻¹ : R) * (↑u : R)) • s := by rw [Units.inv_mul]
    _ = (↑u⁻¹ : R) • ((↑u : R) • s) := mul_smul _ _ s
    _ = 0 := by rw [hmem, smul_zero]

/-- Cardinality decomposition and divisibility for a general dualizing module `D` with finite
`η_p(z₁)`-torsion: `#Sel = #(Sel ⧸ Sel_{p}) * #Sel_{p}` and `#(Sel ⧸ Sel_{p}) ∣ #D[η_p(z₁)]`. -/
theorem natCard_selmer_eq_mul_strict_and_dvd
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G) (p : V)
    (eExp : (Hloc p ⧸ F.localCond p) ≃ₗ[R] R)
    (hsep : (inducedSingularPairing horth p).SeparatingRight)
    {z₁ : Hglob} (hz₁ : z₁ ∈ selmerModule loc (F.relax {p})) :
    let S_comap :=
      (selmerModule locDual (G.strictify {p})).comap (selmerModule locDual G).subtype
    Nat.card (selmerModule locDual G) =
        Nat.card (selmerModule locDual G ⧸ S_comap) *
          Nat.card (selmerModule locDual (G.strictify {p})) ∧
      Nat.card (selmerModule locDual G ⧸ S_comap) ∣
        Nat.card (Submodule.torsionBy R D (dualExpElement loc F p eExp.toLinearMap z₁)) := by
  intro S_comap
  have hsub_eq : Nat.card S_comap = Nat.card (selmerModule locDual (G.strictify {p})) :=
    (Nat.card_congr (strictifyComapEquiv locDual G p).toEquiv).symm
  refine ⟨?_, ?_⟩
  · rw [Submodule.card_eq_card_quotient_mul_card S_comap, hsub_eq, Nat.mul_comm]
  · let θ := selmerQuotientStrictifyToTorsion hrec horth p eExp hz₁
    have hinj := selmerQuotientStrictifyToTorsion_injective hrec horth p eExp hsep hz₁
    have hran : Nat.card (LinearMap.range θ) = Nat.card (selmerModule locDual G ⧸ S_comap) :=
      Nat.card_congr (LinearEquiv.ofInjective θ hinj).symm.toEquiv
    rw [Submodule.card_eq_card_quotient_mul_card (LinearMap.range θ), hran]
    exact dvd_mul_right _ _

end SingularSelmerIndexBound

section DomainAndDvrSelmerBounds

variable {R V Hglob HglobDual : Type*} {Hloc HlocDual : V → Type*}
  [CommRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup Hglob] [Module R Hglob]
  [AddCommGroup HglobDual] [Module R HglobDual]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module R (HlocDual v)]

/-- **Finiteness of the discrete Bloch–Kato Selmer module** when `η_p(z₁) ≠ 0`, `R ⧸ (η_p(z₁))` is
finite, and `Sel_{p}` is finite. -/
theorem finite_selmer_of_expDual_ne_zero
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] fractionQuotient R K}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G) (p : V)
    (eExp : (Hloc p ⧸ F.localCond p) ≃ₗ[R] R)
    (hsep : (inducedSingularPairing horth p).SeparatingRight)
    {z₁ : Hglob} (hz₁ : z₁ ∈ selmerModule loc (F.relax {p}))
    (hne : dualExpElement loc F p eExp.toLinearMap z₁ ≠ 0)
    (hfinQ : Finite (R ⧸ Ideal.span {dualExpElement loc F p eExp.toLinearMap z₁}))
    (hfinS : Finite (selmerModule locDual (G.strictify {p}))) :
    Finite (selmerModule locDual G) := by
  have hfinT :
      Finite (Submodule.torsionBy R (fractionQuotient R K)
        (dualExpElement loc F p eExp.toLinearMap z₁)) :=
    @Finite.of_equiv _ _ hfinQ (quotientSpanEquivFractionTorsion (K := K) hne).toEquiv
  let S_comap := (selmerModule locDual (G.strictify {p})).comap (selmerModule locDual G).subtype
  have hfinRel : Finite (selmerModule locDual G ⧸ S_comap) :=
    @Finite.of_injective _ _ hfinT
      (selmerQuotientStrictifyToTorsion hrec horth p eExp hz₁)
      (selmerQuotientStrictifyToTorsion_injective hrec horth p eExp hsep hz₁)
  have hfinSub : Finite S_comap :=
    @Finite.of_equiv _ _ hfinS (strictifyComapEquiv locDual G p).toEquiv
  exact (finite_iff_of_exact S_comap.injective_subtype
    (LinearMap.exact_subtype_mkQ S_comap) (Submodule.mkQ_surjective S_comap)).mpr
      ⟨hfinSub, hfinRel⟩

/-- **Rubin–Kato Selmer index divisibility bound** (Rubin 2000, Theorem 2.2.3): for `η_p(z₁) ≠ 0`
with finite quotient `R ⧸ (η_p(z₁))` and finite `p`-strict Selmer module `Sel_{p}`,
`Nat.card Sel ∣ Nat.card (R ⧸ Ideal.span {η_p(z₁)}) * Nat.card Sel_{p}`. -/
theorem natCard_selmer_dvd_index_mul_strict
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] fractionQuotient R K}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G) (p : V)
    (eExp : (Hloc p ⧸ F.localCond p) ≃ₗ[R] R)
    (hsep : (inducedSingularPairing horth p).SeparatingRight)
    {z₁ : Hglob} (hz₁ : z₁ ∈ selmerModule loc (F.relax {p}))
    (hne : dualExpElement loc F p eExp.toLinearMap z₁ ≠ 0) :
    Nat.card (selmerModule locDual G) ∣
      Nat.card (R ⧸ Ideal.span {dualExpElement loc F p eExp.toLinearMap z₁}) *
        Nat.card (selmerModule locDual (G.strictify {p})) := by
  rcases natCard_selmer_eq_mul_strict_and_dvd hrec horth p eExp hsep hz₁ with ⟨hmul, hdvd⟩
  rw [natCard_fractionTorsion_eq_quotient_span K hne] at hdvd
  rw [hmul]
  exact mul_dvd_mul_right hdvd _

/-- **Discrete valuation ring Jordan–Hölder length bound**: over a discrete valuation ring `R` with
fraction field `K`, for any nonzero `η_p(z₁) ≠ 0`,
`Module.length R Sel ≤ IsDiscreteValuationRing.addVal R η_p(z₁) + Module.length R Sel_{p}`. -/
theorem length_selmer_le_addVal_add_length_strict [IsDomain R] [IsDiscreteValuationRing R]
    {B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] fractionQuotient R K}
    {loc : ∀ v : V, Hglob →ₗ[R] Hloc v}
    {locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure R Hloc} {G : LinearSelmerStructure R HlocDual}
    (horth : AreMutuallyOrthogonalSelmer B F G) (p : V)
    (eExp : (Hloc p ⧸ F.localCond p) ≃ₗ[R] R)
    (hsep : (inducedSingularPairing horth p).SeparatingRight)
    {z₁ : Hglob} (hz₁ : z₁ ∈ selmerModule loc (F.relax {p}))
    (hne : dualExpElement loc F p eExp.toLinearMap z₁ ≠ 0) :
    Module.length R (selmerModule locDual G) ≤
      IsDiscreteValuationRing.addVal R (dualExpElement loc F p eExp.toLinearMap z₁) +
        Module.length R (selmerModule locDual (G.strictify {p})) := by
  let S_comap := (selmerModule locDual (G.strictify {p})).comap (selmerModule locDual G).subtype
  have hex : Module.length R (selmerModule locDual G) =
      Module.length R S_comap + Module.length R (selmerModule locDual G ⧸ S_comap) :=
    Module.length_eq_add_of_exact S_comap.subtype S_comap.mkQ
      S_comap.injective_subtype (Submodule.mkQ_surjective S_comap)
      (LinearMap.exact_subtype_mkQ S_comap)
  have hsub_len :
      Module.length R S_comap = Module.length R (selmerModule locDual (G.strictify {p})) :=
    (strictifyComapEquiv locDual G p).symm.length_eq
  have hq_le :
      Module.length R (selmerModule locDual G ⧸ S_comap) ≤
        IsDiscreteValuationRing.addVal R (dualExpElement loc F p eExp.toLinearMap z₁) := by
    calc
      Module.length R (selmerModule locDual G ⧸ S_comap)
        ≤ Module.length R
            (Submodule.torsionBy R (fractionQuotient R K)
              (dualExpElement loc F p eExp.toLinearMap z₁)) :=
          Module.length_le_of_injective
            (selmerQuotientStrictifyToTorsion hrec horth p eExp hz₁)
            (selmerQuotientStrictifyToTorsion_injective hrec horth p eExp hsep hz₁)
      _ = Module.length R
            (R ⧸ Ideal.span {dualExpElement loc F p eExp.toLinearMap z₁}) :=
          length_fractionTorsion_eq_quotient_span K hne
      _ = IsDiscreteValuationRing.addVal R (dualExpElement loc F p eExp.toLinearMap z₁) :=
          IsDiscreteValuationRing.length_quotient_span_eq_addVal _
  rw [hex, hsub_len, add_comm]
  exact add_le_add hq_le le_rfl

end DomainAndDvrSelmerBounds

/-! ### 5. Concrete Non-Degenerate Ground Producers and Sharpness Counterexample -/

section ConcreteWitnessesAndSharpness

private def hyperbolicLocalPairing (R : Type*) [CommRing R] :
    (R × R) →ₗ[R] (R × R) →ₗ[R] R where
  toFun x :=
    { toFun := fun y ↦ x.1 * y.2 + x.2 * y.1
      map_add' := fun y₁ y₂ ↦ by
        dsimp
        ring
      map_smul' := fun c y ↦ by
        dsimp
        ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    dsimp
    ring
  map_smul' c x := LinearMap.ext fun y ↦ by
    dsimp
    ring

private def hyperbolicModulePairing (R D : Type*) [CommRing R] [AddCommGroup D] [Module R D] :
    (R × R) →ₗ[R] (D × D) →ₗ[R] D where
  toFun x :=
    { toFun := fun y ↦ x.1 • y.2 + x.2 • y.1
      map_add' := fun y₁ y₂ ↦ by
        dsimp
        rw [smul_add, smul_add]
        abel
      map_smul' := fun c y ↦ by
        dsimp
        rw [smul_comm x.1 c y.2, smul_comm x.2 c y.1, smul_add] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    dsimp
    rw [add_smul, add_smul]
    abel
  map_smul' c x := LinearMap.ext fun y ↦ by
    dsimp
    rw [mul_smul, mul_smul, smul_add]

private def fstComponentStructure (R V M : Type*) [CommRing R] [AddCommGroup M] [Module R M] :
    LinearSelmerStructure R (fun _ : V ↦ M × M) where
  localCond _ := LinearMap.ker (LinearMap.snd R M M)

private noncomputable def sndQuotEquiv (R : Type*) [CommRing R] :
    ((R × R) ⧸ LinearMap.ker (LinearMap.snd R R R)) ≃ₗ[R] R :=
  LinearMap.quotKerEquivOfSurjective (LinearMap.snd R R R) Prod.snd_surjective

/-- **Concrete Ground Producer 1** (`ZMod 9` over `Fin 3`): non-degenerate three-place hyperbolic
Tate pairing system over `R = ZMod 9` where every local singular quotient is isomorphic to
`ZMod 9`, global reciprocity holds across `{0, 1, 2}`, `F` is Lagrangian under `B`,
`η_0(z₁) = 3 ≠ 0`, `Sel_{0} = ⊥`, and the global dual Selmer module has exact cardinality `3`. -/
theorem exists_zmodNine_nontrivial_singular_selmer_bound :
    ∃ (B : ∀ _ : Fin 3, (ZMod 9 × ZMod 9) →ₗ[ZMod 9] (ZMod 9 × ZMod 9) →ₗ[ZMod 9] ZMod 9)
      (loc : ∀ _ : Fin 3, (ZMod 9 × ZMod 9) →ₗ[ZMod 9] (ZMod 9 × ZMod 9))
      (locDual : ∀ _ : Fin 3, ZMod 9 →ₗ[ZMod 9] (ZMod 9 × ZMod 9))
      (F : LinearSelmerStructure (ZMod 9) (fun _ : Fin 3 ↦ ZMod 9 × ZMod 9))
      (eExp : ((ZMod 9 × ZMod 9) ⧸ F.localCond 0) ≃ₗ[ZMod 9] ZMod 9)
      (z₁ : ZMod 9 × ZMod 9),
      SatisfiesGlobalReciprocity B loc locDual ∧
        F.IsLagrangian B ∧
        z₁ ∈ selmerModule loc (F.relax {0}) ∧
        dualExpElement loc F 0 eExp.toLinearMap z₁ = 3 ∧
        selmerModule locDual (F.strictify {0}) = ⊥ ∧
        Nat.card (selmerModule locDual F) = 3 := by
  let R := ZMod 9
  let B : ∀ _ : Fin 3, (R × R) →ₗ[R] (R × R) →ₗ[R] R := fun _ ↦ hyperbolicLocalPairing R
  let F : LinearSelmerStructure R (fun _ : Fin 3 ↦ R × R) := fstComponentStructure R (Fin 3) R
  let loc : ∀ _ : Fin 3, (R × R) →ₗ[R] (R × R) := fun v ↦
    match v with
    | 0 => (0 : (R × R) →ₗ[R] R).prod ((3 : R) • LinearMap.fst R R R)
    | 1 => (-LinearMap.fst R R R).prod (LinearMap.snd R R R)
    | 2 => (0 : (R × R) →ₗ[R] R).prod (-LinearMap.snd R R R)
  let locDual : ∀ _ : Fin 3, R →ₗ[R] (R × R) := fun v ↦
    match v with
    | 0 => (LinearMap.id : R →ₗ[R] R).prod 0
    | 1 => (LinearMap.id : R →ₗ[R] R).prod ((3 : R) • (LinearMap.id : R →ₗ[R] R))
    | 2 => (LinearMap.id : R →ₗ[R] R).prod 0
  let eExp : ((R × R) ⧸ F.localCond 0) ≃ₗ[R] R := sndQuotEquiv R
  have hrec : SatisfiesGlobalReciprocity B loc locDual := by
    intro x y
    refine ⟨Set.toFinite _, ?_⟩
    rw [finsum_eq_sum_of_fintype, Fin.sum_univ_three]
    change (0 * 0 + (3 * x.1) * y) + ((-x.1) * (3 * y) + x.2 * y) + (0 * 0 + (-x.2) * y) = 0
    ring
  have hlag : F.IsLagrangian B := by
    ext v ⟨a, b⟩
    simp only [F, fstComponentStructure, dualSelmerStructure_localCond,
      Submodule.mem_orthogonalBilin, LinearMap.mem_ker, LinearMap.snd_apply]
    constructor
    · intro hb u hu
      change u.1 * b + u.2 * a = 0
      rw [hb, hu, mul_zero, zero_mul, add_zero]
    · intro h
      have h1 := h (1, 0) rfl
      change (1 : R) * b + (0 : R) * a = 0 at h1
      simpa using h1
  have hz₁ : ((1 : R), (0 : R)) ∈ selmerModule loc (F.relax {0}) := by
    rw [mem_selmerModule_relax_iff]
    intro v hv
    fin_cases v
    · exact absurd (Set.mem_singleton 0) hv
    · rfl
    · change -(0 : R) = 0
      exact neg_zero
  have hexp : dualExpElement loc F 0 eExp.toLinearMap (1, 0) = 3 := by
    change (LinearMap.snd R R R) (0, (3 : R) * 1) = 3
    simp
  have hstr : selmerModule locDual (F.strictify {0}) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    exact congrArg Prod.fst ((mem_selmerModule_strictify_iff.mp hy).2 0 (Set.mem_singleton 0))
  have hmem_iff : ∀ y : R, y ∈ selmerModule locDual F ↔ (3 : R) * y = 0 := by
    intro y
    rw [mem_selmerModule_iff]
    refine ⟨fun h ↦ h 1, fun h3 v ↦ ?_⟩
    fin_cases v
    · rfl
    · exact h3
    · rfl
  have hcard : Nat.card (selmerModule locDual F) = 3 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hmem_iff), Nat.card_eq_fintype_card]
    decide
  exact ⟨B, loc, locDual, F, eExp, (1, 0), hrec, hlag, hz₁, hexp, hstr, hcard⟩

/-- **Concrete Ground Producer 2** (`ℤ` and `fractionQuotient ℤ ℚ = ℚ ⧸ ℤ` over `Bool`):
non-degenerate integral–discrete local-global pairing system satisfying global reciprocity, exact
local duality `G = dualSelmerStructure B F`, right-separability at `true`, `η_true(z₁) = 6 ≠ 0`,
`Sel_{true} = ⊥`, and finite nontrivial discrete Selmer module of exact cardinality `6`. -/
theorem exists_int_fractionQuotient_nontrivial_selmer_bound :
    ∃ (B : ∀ _ : Bool, (ℤ × ℤ) →ₗ[ℤ]
        (fractionQuotient ℤ ℚ × fractionQuotient ℤ ℚ) →ₗ[ℤ] fractionQuotient ℤ ℚ)
      (loc : ∀ _ : Bool, ℤ →ₗ[ℤ] (ℤ × ℤ))
      (locDual : ∀ _ : Bool, fractionQuotient ℤ ℚ →ₗ[ℤ]
        (fractionQuotient ℤ ℚ × fractionQuotient ℤ ℚ))
      (F : LinearSelmerStructure ℤ (fun _ : Bool ↦ ℤ × ℤ))
      (G : LinearSelmerStructure ℤ
        (fun _ : Bool ↦ fractionQuotient ℤ ℚ × fractionQuotient ℤ ℚ))
      (eExp : ((ℤ × ℤ) ⧸ F.localCond true) ≃ₗ[ℤ] ℤ)
      (horth : AreMutuallyOrthogonalSelmer B F G)
      (z₁ : ℤ),
      SatisfiesGlobalReciprocity B loc locDual ∧
        AreDualSelmer B F G ∧
        (inducedSingularPairing horth true).SeparatingRight ∧
        z₁ ∈ selmerModule loc (F.relax {true}) ∧
        dualExpElement loc F true eExp.toLinearMap z₁ = 6 ∧
        selmerModule locDual (G.strictify {true}) = ⊥ ∧
        Nat.card (selmerModule locDual G) = 6 := by
  let D := fractionQuotient ℤ ℚ
  let B : ∀ _ : Bool, (ℤ × ℤ) →ₗ[ℤ] (D × D) →ₗ[ℤ] D := fun _ ↦ hyperbolicModulePairing ℤ D
  let F : LinearSelmerStructure ℤ (fun _ : Bool ↦ ℤ × ℤ) := fstComponentStructure ℤ Bool ℤ
  let G : LinearSelmerStructure ℤ (fun _ : Bool ↦ D × D) := fstComponentStructure ℤ Bool D
  let loc : ∀ _ : Bool, ℤ →ₗ[ℤ] (ℤ × ℤ) := fun b ↦
    if b then (0 : ℤ →ₗ[ℤ] ℤ).prod ((6 : ℤ) • LinearMap.id)
    else (-LinearMap.id).prod 0
  let locDual : ∀ _ : Bool, D →ₗ[ℤ] (D × D) := fun b ↦
    if b then (LinearMap.id : D →ₗ[ℤ] D).prod 0
    else (LinearMap.id : D →ₗ[ℤ] D).prod ((6 : ℤ) • LinearMap.id)
  let eExp : ((ℤ × ℤ) ⧸ F.localCond true) ≃ₗ[ℤ] ℤ := sndQuotEquiv ℤ
  have hdual : AreDualSelmer B F G := by
    ext v ⟨u, w⟩
    simp only [G, F, fstComponentStructure, dualSelmerStructure_localCond,
      Submodule.mem_orthogonalBilin, LinearMap.mem_ker, LinearMap.snd_apply]
    constructor
    · intro hw x hx
      change x.1 • w + x.2 • u = 0
      rw [hw, hx, smul_zero, zero_smul, add_zero]
    · intro h
      have h1 := h (1, 0) rfl
      change (1 : ℤ) • w + (0 : ℤ) • u = 0 at h1
      simpa using h1
  have horth : AreMutuallyOrthogonalSelmer B F G := hdual.areMutuallyOrthogonalSelmer
  have hsep : (inducedSingularPairing horth true).SeparatingRight := by
    intro w hw
    have h01 := hw (Submodule.Quotient.mk (0, 1))
    rw [inducedSingularPairing_apply_mk] at h01
    change (0 : ℤ) • w.1.2 + (1 : ℤ) • w.1.1 = 0 at h01
    rw [zero_smul, one_smul, zero_add] at h01
    exact Subtype.ext (Prod.ext h01 w.2)
  have hrec : SatisfiesGlobalReciprocity B loc locDual := by
    intro n u
    refine ⟨Set.toFinite _, ?_⟩
    rw [finsum_eq_sum_of_fintype, Fintype.sum_bool]
    change ((0 : ℤ) • (0 : D) + (6 * n) • u) + ((-n) • ((6 : ℤ) • u) + (0 : ℤ) • u) = 0
    rw [smul_zero, zero_smul, zero_add, add_zero, smul_smul, neg_mul, mul_comm n 6, neg_smul,
      add_neg_cancel]
  have hz₁ : (1 : ℤ) ∈ selmerModule loc (F.relax {true}) := by
    rw [mem_selmerModule_relax_iff]
    intro b hb
    cases b
    · rfl
    · exact absurd (Set.mem_singleton true) hb
  have hexp : dualExpElement loc F true eExp.toLinearMap 1 = 6 := by
    change (LinearMap.snd ℤ ℤ ℤ) (0, (6 : ℤ) * 1) = 6
    simp
  have hstr : selmerModule locDual (G.strictify {true}) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    exact congrArg Prod.fst ((mem_selmerModule_strictify_iff.mp hu).2 true (Set.mem_singleton true))
  have hsel_eq : selmerModule locDual G = Submodule.torsionBy ℤ D 6 := by
    ext u
    rw [mem_selmerModule_iff, Submodule.mem_torsionBy_iff]
    refine ⟨fun h ↦ h false, fun h6 b ↦ ?_⟩
    cases b
    · exact h6
    · rfl
  have hcard : Nat.card (selmerModule locDual G) = 6 := by
    rw [hsel_eq, natCard_fractionTorsion_eq_quotient_span ℚ (by decide : (6 : ℤ) ≠ 0)]
    have heq : Ideal.span {(6 : ℤ)} = Ideal.span {((6 : ℕ) : ℤ)} := rfl
    rw [heq, Nat.card_congr (Int.quotientSpanNatEquivZMod 6).toEquiv, Nat.card_eq_fintype_card,
      ZMod.card]
  exact ⟨B, loc, locDual, F, G, eExp, horth, 1, hrec, hdual, hsep, hz₁, hexp, hstr, hcard⟩

/-- **Sharpness Counterexample** (`exp*(loc_p(z)) = 0`): over `R = ℤ` and `D = ℚ ⧸ ℤ`, there exists
a local-global pairing system satisfying global reciprocity, exact local duality
`G = dualSelmerStructure B F`, right-separability at `true`, and `Sel_{true} = ⊥`, in which every
relaxed class at `true` has `dualExpElement = 0` and the resulting dual Selmer module is infinite
and nonzero. -/
theorem exists_infinite_selmer_when_expDual_eq_zero :
    ∃ (B : ∀ _ : Bool, (ℤ × ℤ) →ₗ[ℤ]
        (fractionQuotient ℤ ℚ × fractionQuotient ℤ ℚ) →ₗ[ℤ] fractionQuotient ℤ ℚ)
      (loc : ∀ _ : Bool, ℤ →ₗ[ℤ] (ℤ × ℤ))
      (locDual : ∀ _ : Bool, fractionQuotient ℤ ℚ →ₗ[ℤ]
        (fractionQuotient ℤ ℚ × fractionQuotient ℤ ℚ))
      (F : LinearSelmerStructure ℤ (fun _ : Bool ↦ ℤ × ℤ))
      (G : LinearSelmerStructure ℤ
        (fun _ : Bool ↦ fractionQuotient ℤ ℚ × fractionQuotient ℤ ℚ))
      (eExp : ((ℤ × ℤ) ⧸ F.localCond true) ≃ₗ[ℤ] ℤ)
      (horth : AreMutuallyOrthogonalSelmer B F G),
      SatisfiesGlobalReciprocity B loc locDual ∧
        AreDualSelmer B F G ∧
        (inducedSingularPairing horth true).SeparatingRight ∧
        selmerModule locDual (G.strictify {true}) = ⊥ ∧
        (∀ z ∈ selmerModule loc (F.relax {true}),
          dualExpElement loc F true eExp.toLinearMap z = 0) ∧
        Infinite (selmerModule locDual G) ∧
        selmerModule locDual G ≠ ⊥ := by
  let D := fractionQuotient ℤ ℚ
  let B : ∀ _ : Bool, (ℤ × ℤ) →ₗ[ℤ] (D × D) →ₗ[ℤ] D := fun _ ↦ hyperbolicModulePairing ℤ D
  let F : LinearSelmerStructure ℤ (fun _ : Bool ↦ ℤ × ℤ) := fstComponentStructure ℤ Bool ℤ
  let G : LinearSelmerStructure ℤ (fun _ : Bool ↦ D × D) := fstComponentStructure ℤ Bool D
  let loc : ∀ _ : Bool, ℤ →ₗ[ℤ] (ℤ × ℤ) := fun b ↦
    if b then (LinearMap.id : ℤ →ₗ[ℤ] ℤ).prod 0
    else (-LinearMap.id).prod 0
  let locDual : ∀ _ : Bool, D →ₗ[ℤ] (D × D) := fun _ ↦ (LinearMap.id : D →ₗ[ℤ] D).prod 0
  let eExp : ((ℤ × ℤ) ⧸ F.localCond true) ≃ₗ[ℤ] ℤ := sndQuotEquiv ℤ
  have hdual : AreDualSelmer B F G := by
    ext v ⟨u, w⟩
    simp only [G, F, fstComponentStructure, dualSelmerStructure_localCond,
      Submodule.mem_orthogonalBilin, LinearMap.mem_ker, LinearMap.snd_apply]
    constructor
    · intro hw x hx
      change x.1 • w + x.2 • u = 0
      rw [hw, hx, smul_zero, zero_smul, add_zero]
    · intro h
      have h1 := h (1, 0) rfl
      change (1 : ℤ) • w + (0 : ℤ) • u = 0 at h1
      simpa using h1
  have horth : AreMutuallyOrthogonalSelmer B F G := hdual.areMutuallyOrthogonalSelmer
  have hsep : (inducedSingularPairing horth true).SeparatingRight := by
    intro w hw
    have h01 := hw (Submodule.Quotient.mk (0, 1))
    rw [inducedSingularPairing_apply_mk] at h01
    change (0 : ℤ) • w.1.2 + (1 : ℤ) • w.1.1 = 0 at h01
    rw [zero_smul, one_smul, zero_add] at h01
    exact Subtype.ext (Prod.ext h01 w.2)
  have hrec : SatisfiesGlobalReciprocity B loc locDual := by
    intro n u
    refine ⟨Set.toFinite _, ?_⟩
    rw [finsum_eq_sum_of_fintype, Fintype.sum_bool]
    change (n • (0 : D) + (0 : ℤ) • u) + ((-n) • (0 : D) + (0 : ℤ) • u) = 0
    simp
  have hstr : selmerModule locDual (G.strictify {true}) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    exact congrArg Prod.fst ((mem_selmerModule_strictify_iff.mp hu).2 true (Set.mem_singleton true))
  have hexp0 : ∀ z ∈ selmerModule loc (F.relax {true}),
      dualExpElement loc F true eExp.toLinearMap z = 0 := by
    intro z _
    rfl
  have hsel_top : selmerModule locDual G = ⊤ := by
    ext u
    simp only [mem_selmerModule_iff, Submodule.mem_top, iff_true]
    intro b
    rfl
  have hinfD : Infinite D := by
    refine Infinite.of_injective
      (fun n : ℕ ↦ (Submodule.Quotient.mk ((1 : ℚ) / ((n + 2 : ℕ) : ℚ)) : D)) ?_
    intro m n hmn
    rw [Submodule.Quotient.eq, LinearMap.mem_range] at hmn
    rcases hmn with ⟨k, hk⟩
    rw [Algebra.linearMap_apply, eq_intCast] at hk
    have hm_pos : (0 : ℚ) < ((m + 2 : ℕ) : ℚ) := by positivity
    have hn_pos : (0 : ℚ) < ((n + 2 : ℕ) : ℚ) := by positivity
    have hm_gt1 : (1 : ℚ) < ((m + 2 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 < m + 2)
    have hn_gt1 : (1 : ℚ) < ((n + 2 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 < n + 2)
    have hlt1 : (1 : ℚ) / ((m + 2 : ℕ) : ℚ) < 1 := (div_lt_one hm_pos).mpr hm_gt1
    have hgt0 : (0 : ℚ) < (1 : ℚ) / ((n + 2 : ℕ) : ℚ) := div_pos zero_lt_one hn_pos
    have hlt1' : (1 : ℚ) / ((n + 2 : ℕ) : ℚ) < 1 := (div_lt_one hn_pos).mpr hn_gt1
    have hgt0' : (0 : ℚ) < (1 : ℚ) / ((m + 2 : ℕ) : ℚ) := div_pos zero_lt_one hm_pos
    have hk_lt1 : k < 1 := by exact_mod_cast (by linarith : (k : ℚ) < 1)
    have hk_gt_neg1 : -1 < k := by exact_mod_cast (by linarith : (-1 : ℚ) < (k : ℚ))
    have hk0 : k = 0 := by omega
    rw [hk0, Int.cast_zero, eq_comm, sub_eq_zero] at hk
    have h_inv : (((m + 2 : ℕ) : ℚ))⁻¹ = (((n + 2 : ℕ) : ℚ))⁻¹ := by
      simpa [one_div] using hk
    have h_nat : m + 2 = n + 2 := by exact_mod_cast (inv_inj.mp h_inv)
    omega
  have hinfSel : Infinite (selmerModule locDual G) := by
    rw [hsel_top]
    exact Infinite.of_injective (fun u : D ↦ (⟨u, Submodule.mem_top⟩ : (⊤ : Submodule ℤ D)))
      fun u₁ u₂ h ↦ congrArg Subtype.val h
  have hne_bot : selmerModule locDual G ≠ ⊥ := by
    intro hbot
    rw [hbot] at hinfSel
    exact not_finite (⊥ : Submodule ℤ D)
  exact ⟨B, loc, locDual, F, G, eExp, horth, hrec, hdual, hsep, hstr, hexp0, hinfSel, hne_bot⟩

end ConcreteWitnessesAndSharpness

end NumberTheory.Selmer
