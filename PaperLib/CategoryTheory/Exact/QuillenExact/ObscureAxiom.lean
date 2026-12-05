module

public import TauCeti.CategoryTheory.Exact.Admissible
public import TauCeti.CategoryTheory.Exact.Bicartesian
public import TauCeti.CategoryTheory.Exact.Equivalence
public import TauCeti.CategoryTheory.Exact.ExtensionClosed
public import TauCeti.CategoryTheory.Exact.Karoubi
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.CategoryTheory.MorphismProperty.Retract

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Keller's Obscure Axiom, Retract Closure, and Weak Idempotent Completeness

Keller's derivation of Quillen's obscure axiom and its dual from axioms
$\mathrm{E0}$--$\mathrm{E2}^{\mathrm{op}}$, guarded arrow-retract closure of inflations/deflations,
unconditional retract closure of conflations, conflation reflection along `Idempotents.toKaroubi`,
weakly idempotent complete categories (`PaperLib.CategoryTheory.IsWeaklyIdempotentComplete`)
with their four-way self-dual characterization and cancellation laws, and strict separation
witnesses on `FGModuleCat ℚ` and `FGModuleCat (ℚ × ℚ)`.

## Main declarations

- `PaperLib.CategoryTheory.Exact.ExactStructure.conflation_of_isColimit_of_isInflation_comp`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.isInflation_of_hasCokernel_of_isInflation_comp`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.conflation_of_isLimit_of_isDeflation_comp`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.isDeflation_of_hasKernel_of_isDeflation_comp`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.isInflation_of_retractArrow_of_hasCokernel`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.isDeflation_of_retractArrow_of_hasKernel`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.conflation_of_retract`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.reflectsConflations_toKaroubi`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.toKaroubi_conflation_iff`: obscure axioms,
  retract closure, and Karoubi reflection.
- `PaperLib.CategoryTheory.IsWeaklyIdempotentComplete`,
  `PaperLib.CategoryTheory.tfae_isWeaklyIdempotentComplete`,
  `PaperLib.CategoryTheory.isWeaklyIdempotentComplete_op_iff`,
  `PaperLib.CategoryTheory.IsWeaklyIdempotentComplete.of_equivalence`,
  `PaperLib.CategoryTheory.isWeaklyIdempotentComplete_of_isIdempotentComplete`: weakly idempotent
  complete categories, self-dual TFAE, duality, equivalence transport, and idempotent-complete
  instance.
- `PaperLib.CategoryTheory.Exact.ExactStructure.isInflation_of_isSplitMono`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.isDeflation_of_isSplitEpi`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.isDeflation_of_comp`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.isInflation_of_comp`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.isAdmissible_of_comp_isSplitMono`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.isAdmissible_of_isSplitEpi_comp`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.isInflation_of_retractArrow`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.isDeflation_of_retractArrow`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.isAdmissible_of_retractArrow`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.exists_retractArrow_not_isAdmissible_freeFGProdObj`:
  cancellation and arrow-retract closure laws.
- `PaperLib.CategoryTheory.Exact.ExactStructure.notIsoOneDim`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.isExtensionClosed_notIsoOneDim`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.not_isWeaklyIdempotentComplete_notIsoOneDim`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.exists_splitMono_not_hasCokernel_notIsoOneDim`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.freeFGProdObj`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.isExtensionClosed_freeFGProdObj`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.instIsWeaklyIdempotentCompleteFreeFGProdObj`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.not_isIdempotentComplete_freeFGProdObj`: strict
  hierarchy witnesses.
-/

public section

universe v v' u u'

namespace PaperLib.CategoryTheory.Exact.ExactStructure

open TauCeti TauCeti.ExactStructure
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Idempotents

section ObscureAxiom

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Keller's derivation of Quillen's obscure axiom in conflation form: if `S.g` is a cokernel of
`S.f` in `C` and `S.f ≫ j` is an `E`-inflation for some `j`, then `S` is an `E`-conflation. -/
theorem conflation_of_isColimit_of_isInflation_comp (E : ExactStructure C) {S : ShortComplex C}
    (hS : IsColimit (CokernelCofork.ofπ S.g S.zero)) {Z : C} {j : S.X₂ ⟶ Z}
    (hj : E.IsInflation (S.f ≫ j)) : E.Conflation S := by
  obtain ⟨C₀, c, hc, hZ⟩ := (ConflationClass.isInflation_iff E.toConflationClass _).mp hj
  let T₀ := ShortComplex.mk (S.f ≫ j) c hc
  have : HasPushout (S.f ≫ j) S.f := E.hasPushouts_inflations.hasPushout S.f hj
  have sq : IsPushout T₀.f S.f (pushout.inl (S.f ≫ j) S.f) (pushout.inr (S.f ≫ j) S.f) :=
    IsPushout.of_hasPushout _ _
  set v := pushout.inl (S.f ≫ j) S.f; set u := pushout.inr (S.f ≫ j) S.f
  have hW := E.conflation_cobaseChange hZ sq; rw [cobaseChange_def] at hW
  set c' := cobaseChangeπ T₀ sq
  have hvc' : v ≫ c' = c := inl_cobaseChangeπ T₀ sq
  have huc' : u ≫ c' = 0 := inr_cobaseChangeπ T₀ sq
  let q := sq.desc 0 S.g (by simp [S.zero])
  have hvq : v ≫ q = 0 := sq.inl_desc _ _ _; have huq : u ≫ q = S.g := sq.inr_desc _ _ _
  let r := sq.desc (𝟙 Z) j (by simp [T₀])
  have hvr : v ≫ r = 𝟙 Z := sq.inl_desc _ _ _; have hur : u ≫ r = j := sq.inr_desc _ _ _
  have : Epi S.g := epi_of_isColimit_cofork hS
  have : Epi q := by
    have : Epi (u ≫ q) := by rwa [huq]
    exact epi_of_epi u q
  have hut : S.f ≫ (u ≫ (𝟙 _ - r ≫ v)) = 0 := by
    rw [← Category.assoc, ← sq.w, Category.assoc]; simp [reassoc_of% hvr]
  obtain ⟨s₀, hs'⟩ := CokernelCofork.IsColimit.desc' hS (u ≫ (𝟙 _ - r ≫ v)) hut
  let s : S.X₃ ⟶ pushout (S.f ≫ j) S.f := s₀
  have hs : q ≫ s = 𝟙 _ - r ≫ v := sq.hom_ext
    (by rw [← Category.assoc, hvq, zero_comp, Preadditive.comp_sub, Category.comp_id,
      reassoc_of% hvr, sub_self])
    (by rw [← Category.assoc, huq]; exact hs')
  have hsq_id : s ≫ q = 𝟙 S.X₃ := by
    rw [← cancel_epi q, ← Category.assoc, hs, Preadditive.sub_comp, Category.id_comp,
      Category.assoc, hvq, comp_zero, sub_zero, Category.comp_id]
  let splitW : (ShortComplex.mk v q hvq).Splitting :=
    { r := r, s := s, f_r := hvr, s_g := hsq_id, id := by rw [hs, add_sub_cancel] }
  let φ : pushout (S.f ≫ j) S.f ≅ Z ⊞ S.X₃ := splitW.isoBinaryBiproduct
  have huφ : u ≫ φ.hom = biprod.lift j S.g := by apply biprod.hom_ext <;> simp [φ, splitW, hur, huq]
  have hc'φ : φ.inv ≫ c' = biprod.desc c (s ≫ c') := by
    apply biprod.hom_ext' <;> simp [φ, splitW, hvc']
  have hzero_biprod : biprod.lift j S.g ≫ biprod.desc c (s ≫ c') = 0 := by
    rw [← huφ, ← hc'φ, Category.assoc, ← Category.assoc φ.hom, φ.hom_inv_id, Category.id_comp,
      huc']
  have hcomm : CommSq j S.g c (-(s ≫ c')) := ⟨by
    have hz : j ≫ c + S.g ≫ (s ≫ c') = 0 := by simpa using hzero_biprod
    rwa [Preadditive.comp_neg, eq_neg_iff_add_eq_zero]⟩
  have hBiprod' : E.Conflation hcomm.shortComplex' :=
    E.conflation_of_iso (S := ShortComplex.mk u c' (inr_cobaseChangeπ T₀ sq))
      (T := hcomm.shortComplex')
      (ShortComplex.isoMk (Iso.refl _) φ (Iso.refl _)
        (by dsimp [CommSq.shortComplex']; simpa using huφ.symm)
        (by dsimp [CommSq.shortComplex']; rw [← cancel_epi φ.inv]; simpa using hc'φ.symm)) hW
  have hpb := (E.conflation_shortComplex'_iff_isPullback hcomm (E.isDeflation_g hZ)).mp hBiprod'
  have hBase := E.conflation_baseChange hZ hpb; rw [baseChange_def] at hBase
  have hι : baseChangeι T₀ hpb = S.f := hpb.hom_ext (by simp [T₀]) (by simp [S.zero])
  exact E.conflation_of_iso
    (S := ShortComplex.mk (baseChangeι T₀ hpb) S.g (baseChangeι_snd T₀ hpb)) (T := S)
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [hι]) (by simp)) hBase

/-- Quillen's obscure axiom for inflations: if `i` admits a cokernel in `C` and `i ≫ j` is an
`E`-inflation, then `i` is an `E`-inflation. -/
theorem isInflation_of_hasCokernel_of_isInflation_comp (E : ExactStructure C) {X Y Z : C}
    {i : X ⟶ Y} {j : Y ⟶ Z} [HasCokernel i] (hj : E.IsInflation (i ≫ j)) : E.IsInflation i :=
  E.isInflation_f (conflation_of_isColimit_of_isInflation_comp E
    (S := ShortComplex.mk i (cokernel.π i) (cokernel.condition i)) (cokernelIsCokernel i) hj)

/-- Dual obscure axiom in conflation form: if `S.f` is a kernel of `S.g` in `C` and `q ≫ S.g` is
an `E`-deflation for some `q`, then `S` is an `E`-conflation. -/
theorem conflation_of_isLimit_of_isDeflation_comp (E : ExactStructure C) {S : ShortComplex C}
    (hS : IsLimit (KernelFork.ofι S.f S.zero)) {W : C} {q : W ⟶ S.X₂}
    (hq : E.IsDeflation (q ≫ S.g)) : E.Conflation S :=
  (E.op_conflation_op_iff S).mp (conflation_of_isColimit_of_isInflation_comp E.op
    (KernelFork.IsLimit.ofιOp S.f S.zero hS) ((E.op_isInflation_iff _).mpr hq))

/-- Dual obscure axiom for deflations: if `p` admits a kernel in `C` and `q ≫ p` is an
`E`-deflation, then `p` is an `E`-deflation. -/
theorem isDeflation_of_hasKernel_of_isDeflation_comp (E : ExactStructure C) {X Y Z : C}
    {q : X ⟶ Y} {p : Y ⟶ Z} [HasKernel p] (hp : E.IsDeflation (q ≫ p)) : E.IsDeflation p :=
  E.isDeflation_g (conflation_of_isLimit_of_isDeflation_comp E
    (S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)) (kernelIsKernel p) hp)

/-- An arrow retract `i` of an `E`-inflation `a` admitting a cokernel in `C` is an `E`-inflation. -/
theorem isInflation_of_retractArrow_of_hasCokernel (E : ExactStructure C) {X Y A B : C}
    {i : X ⟶ Y} {a : A ⟶ B} [HasCokernel i] (ha : E.IsInflation a) (hr : RetractArrow i a) :
    E.IsInflation i := by
  have : HasPushout a hr.r.left := E.hasPushouts_inflations.hasPushout hr.r.left ha
  have sq : IsPushout a hr.r.left (pushout.inl a hr.r.left) (pushout.inr a hr.r.left) :=
    IsPushout.of_hasPushout _ _
  have hu := E.isStableUnderCobaseChange_inflations.of_isPushout sq.flip ha
  have hcomp : i ≫ (hr.i.right ≫ pushout.inl a hr.r.left) = pushout.inr a hr.r.left := by
    rw [← Category.assoc, ← hr.i_w, Category.assoc, sq.w, ← Category.assoc,
      hr.retract_left, Category.id_comp]
  exact isInflation_of_hasCokernel_of_isInflation_comp E
    (j := hr.i.right ≫ pushout.inl a hr.r.left) (by rwa [hcomp])

/-- An arrow retract `p` of an `E`-deflation `d` admitting a kernel in `C` is an `E`-deflation. -/
theorem isDeflation_of_retractArrow_of_hasKernel (E : ExactStructure C) {Y Z B D : C}
    {p : Y ⟶ Z} {d : B ⟶ D} [HasKernel p] (hd : E.IsDeflation d) (hr : RetractArrow p d) :
    E.IsDeflation p := by
  have : HasCokernel p.op := HasColimit.mk
    ⟨_, KernelFork.IsLimit.ofιOp (kernel.ι p) (kernel.condition p) (kernelIsKernel p)⟩
  exact (E.op_isInflation_iff p.op).mp
    (isInflation_of_retractArrow_of_hasCokernel E.op ((E.op_isInflation_iff d.op).mpr hd) hr.op)

/-- Every retract in `ShortComplex C` of an `E`-conflation is an `E`-conflation. -/
theorem conflation_of_retract (E : ExactStructure C) {S T : ShortComplex C}
    (hT : E.Conflation T) (r : Retract S T) : E.Conflation S := by
  have hpair : IsKernelCokernelPair S := (E.isKernelCokernelPair T hT).of_retract r
  have : HasCokernel S.f := HasColimit.mk ⟨_, hpair.gIsCokernel⟩
  exact E.conflation_of_isKernelCokernelPair_of_isInflation hpair <|
    isInflation_of_retractArrow_of_hasCokernel E (E.isInflation_f hT) (r.map ShortComplex.fFunctor)

/-- The conflation class of any Quillen exact structure is stable under retracts. -/
instance instIsStableUnderRetractsConflation (E : ExactStructure C) :
    E.Conflation.IsStableUnderRetracts := ⟨fun r hT ↦ conflation_of_retract E hT r⟩

/-- The canonical embedding `toKaroubi C : C ⥤ Karoubi C` reflects conflations for every `E`. -/
theorem reflectsConflations_toKaroubi (E : ExactStructure C) :
    E.ReflectsConflations E.karoubi (toKaroubi C) where
  reflects_conflation {S} hS := by
    obtain ⟨T, hT, ⟨r⟩⟩ := (E.karoubi_conflation_iff _).mp hS
    let liftHom {A B : ShortComplex C} (φ : A.map (toKaroubi C) ⟶ B.map (toKaroubi C)) : A ⟶ B :=
      { τ₁ := (toKaroubi C).preimage φ.τ₁, τ₂ := (toKaroubi C).preimage φ.τ₂
        τ₃ := (toKaroubi C).preimage φ.τ₃
        comm₁₂ := (toKaroubi C).map_injective (by simpa using φ.comm₁₂)
        comm₂₃ := (toKaroubi C).map_injective (by simpa using φ.comm₂₃) }
    have hr1 : r.i.τ₁ ≫ r.r.τ₁ = 𝟙 _ := (r.map ShortComplex.π₁).retract
    have hr2 : r.i.τ₂ ≫ r.r.τ₂ = 𝟙 _ := (r.map ShortComplex.π₂).retract
    have hr3 : r.i.τ₃ ≫ r.r.τ₃ = 𝟙 _ := (r.map ShortComplex.π₃).retract
    refine conflation_of_retract E hT ⟨liftHom r.i, liftHom r.r, ?_⟩
    ext
    · exact (toKaroubi C).map_injective (by simp [liftHom, hr1])
    · exact (toKaroubi C).map_injective (by simp [liftHom, hr2])
    · exact (toKaroubi C).map_injective (by simp [liftHom, hr3])

/-- A short complex `S` in `C` maps to an `E.karoubi`-conflation under `toKaroubi C` if and only if
`S` is an `E`-conflation. -/
theorem toKaroubi_conflation_iff (E : ExactStructure C) (S : ShortComplex C) :
    E.karoubi.Conflation (S.map (toKaroubi C)) ↔ E.Conflation S :=
  conflation_map_iff E.isConflationExact_toKaroubi (reflectsConflations_toKaroubi E) S

end ObscureAxiom

end PaperLib.CategoryTheory.Exact.ExactStructure

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory _root_.CategoryTheory.Limits TauCeti

/-- A category with zero morphisms is *weakly idempotent complete* if every split monomorphism in
`C` admits a cokernel in `C`. -/
class IsWeaklyIdempotentComplete (C : Type u) [Category.{v} C] [HasZeroMorphisms C] : Prop where
  /-- Every split monomorphism admits a cokernel. -/
  hasCokernel_of_isSplitMono : ∀ {X Y : C} (i : X ⟶ Y) [IsSplitMono i], HasCokernel i

attribute [instance] IsWeaklyIdempotentComplete.hasCokernel_of_isSplitMono

/-- Definitional characterization of `IsWeaklyIdempotentComplete C`: every split monomorphism in
`C` admits a cokernel. -/
@[grind =]
theorem isWeaklyIdempotentComplete_iff (C : Type u) [Category.{v} C] [HasZeroMorphisms C] :
    IsWeaklyIdempotentComplete C ↔ ∀ {X Y : C} (i : X ⟶ Y) [IsSplitMono i], HasCokernel i :=
  ⟨fun h ↦ h.hasCokernel_of_isSplitMono, fun h ↦ ⟨h⟩⟩

/-- Transport weak idempotent completeness across an equivalence whose inverse preserves zero
morphisms. -/
theorem IsWeaklyIdempotentComplete.of_equivalence {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] [IsWeaklyIdempotentComplete C] {D : Type u'} [Category.{v'} D]
    [HasZeroMorphisms D] (e : C ≌ D) [e.inverse.PreservesZeroMorphisms] :
    IsWeaklyIdempotentComplete D where
  hasCokernel_of_isSplitMono i _ := by
    let hIso : parallelPair i 0 ⋙ e.inverse ≅ parallelPair (e.inverse.map i) 0 :=
      parallelPair.ext (Iso.refl _) (Iso.refl _) (by simp) (by simp)
    have : HasColimit (parallelPair i 0 ⋙ e.inverse) := hasColimit_of_iso hIso
    exact Adjunction.hasColimit_of_comp_equivalence (parallelPair i 0) e.inverse

/-- Every idempotent-complete preadditive category (hence every abelian category and every Karoubi
completion) is weakly idempotent complete. -/
instance (priority := 100) isWeaklyIdempotentComplete_of_isIdempotentComplete
    {C : Type u} [Category.{v} C] [Preadditive C] [IsIdempotentComplete C] :
    IsWeaklyIdempotentComplete C where
  hasCokernel_of_isSplitMono {X Y} i _ := by
    have hidem : (𝟙 Y - retraction i ≫ i) ≫ (𝟙 Y - retraction i ≫ i) = 𝟙 Y - retraction i ≫ i := by
      simp [Preadditive.comp_sub, Preadditive.sub_comp]
    obtain ⟨Z, s, p, hsp, hps⟩ := IsIdempotentComplete.idempotents_split Y _ hidem
    have : Mono s := ⟨fun a b hab ↦ by
      rw [← Category.comp_id a, ← hsp, ← Category.assoc, hab, Category.assoc, hsp,
        Category.comp_id]⟩
    have : Epi p := ⟨fun a b hab ↦ by
      rw [← Category.id_comp a, ← hsp, Category.assoc, hab, ← Category.assoc, hsp,
        Category.id_comp]⟩
    have hip : i ≫ p = 0 := by
      rw [← cancel_mono s, Category.assoc, hps, Preadditive.comp_sub, Category.comp_id,
        ← Category.assoc, IsSplitMono.id, Category.id_comp, sub_self, zero_comp]
    have hdesc : ∀ {T : C} (k : Y ⟶ T), i ≫ k = 0 → p ≫ (s ≫ k) = k := fun {T} k hk ↦ by
      rw [← Category.assoc, hps, Preadditive.sub_comp, Category.id_comp, Category.assoc, hk,
        comp_zero, sub_zero]
    exact HasColimit.mk ⟨_, CokernelCofork.IsColimit.ofπ p hip (fun k _ ↦ s ≫ k) hdesc
      (fun k hk m hm ↦ by rw [← cancel_epi p, hm, hdesc k hk])⟩

section Additive

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- A split monomorphism admitting a cokernel in an additive category is a split inflation. -/
theorem split_isInflation_of_hasCokernel_of_isSplitMono {X Y : C} (i : X ⟶ Y) [IsSplitMono i]
    [HasCokernel i] : (ExactStructure.split C).IsInflation i := by
  let p := cokernel.π i
  have hip : i ≫ p = 0 := cokernel.condition i
  have hr : (𝟙 Y - retraction i ≫ i) ≫ p = p := by
    rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hip, comp_zero, sub_zero]
  have hzero : i ≫ (𝟙 Y - retraction i ≫ i) = 0 := by simp
  let s : cokernel i ⟶ Y := cokernel.desc i (𝟙 Y - retraction i ≫ i) hzero
  have hps : p ≫ s = 𝟙 Y - retraction i ≫ i := cokernel.π_desc i _ hzero
  have hsp : s ≫ p = 𝟙 (cokernel i) := by
    rw [← cancel_epi p, ← Category.assoc, hps, hr, Category.comp_id]
  exact (ExactStructure.split C).isInflation_f (S := ShortComplex.mk i p hip)
    ((ExactStructure.split_conflation _).mpr
      ⟨{ r := retraction i, s := s, f_r := IsSplitMono.id i, s_g := hsp,
         id := by rw [hps, add_sub_cancel] }⟩)

/-- In a weakly idempotent complete additive category, every split monomorphism is a split
inflation. -/
theorem split_isInflation_of_isSplitMono [IsWeaklyIdempotentComplete C] {X Y : C} (i : X ⟶ Y)
    [IsSplitMono i] : (ExactStructure.split C).IsInflation i :=
  split_isInflation_of_hasCokernel_of_isSplitMono i

/-- In a weakly idempotent complete additive category, split inflations coincide with split
monomorphisms. -/
theorem split_isInflation_iff_isSplitMono [IsWeaklyIdempotentComplete C] {X Y : C} (i : X ⟶ Y) :
    (ExactStructure.split C).IsInflation i ↔ IsSplitMono i :=
  ⟨ExactStructure.isSplitMono_of_split_isInflation, fun _ ↦ split_isInflation_of_isSplitMono i⟩

private theorem split_isDeflation_of_forall_split_isInflation
    (h : ∀ {A B : C} (i : A ⟶ B) [IsSplitMono i], (ExactStructure.split C).IsInflation i)
    {Y Z : C} (p : Y ⟶ Z) [IsSplitEpi p] : (ExactStructure.split C).IsDeflation p := by
  have : IsSplitMono (section_ p) := ⟨⟨p, IsSplitEpi.id p⟩⟩
  obtain ⟨X, e, he⟩ := (ExactStructure.split_isInflation_iff (section_ p)).mp (h (section_ p))
  let g : X ⟶ Z := biprod.inr ≫ e.inv ≫ p
  have hep : e.inv ≫ p = biprod.desc (𝟙 Z) g := by
    apply biprod.hom_ext'
    · have hinl : biprod.inl ≫ e.inv = section_ p := by
        rw [← he, Category.assoc, e.hom_inv_id, Category.comp_id]
      rw [reassoc_of% hinl, IsSplitEpi.id, biprod.inl_desc]
    · simp [g]
  have hdesc := ExactStructure.split_isDeflation_biprod_desc_id_left g
  rw [← hep] at hdesc
  exact ((ExactStructure.split C).deflations.cancel_left_of_respectsIso e.inv p).mp hdesc

/-- In a weakly idempotent complete additive category, every split epimorphism is a split
deflation. -/
theorem split_isDeflation_of_isSplitEpi [IsWeaklyIdempotentComplete C] {Y Z : C} (p : Y ⟶ Z)
    [IsSplitEpi p] : (ExactStructure.split C).IsDeflation p :=
  split_isDeflation_of_forall_split_isInflation (fun i _ ↦ split_isInflation_of_isSplitMono i) p

/-- In a weakly idempotent complete additive category, split deflations coincide with split
epimorphisms. -/
theorem split_isDeflation_iff_isSplitEpi [IsWeaklyIdempotentComplete C] {Y Z : C} (p : Y ⟶ Z) :
    (ExactStructure.split C).IsDeflation p ↔ IsSplitEpi p :=
  ⟨ExactStructure.isSplitEpi_of_split_isDeflation, fun _ ↦ split_isDeflation_of_isSplitEpi p⟩

/-- In a weakly idempotent complete additive category, every split epimorphism admits a kernel. -/
instance hasKernel_of_isSplitEpi [IsWeaklyIdempotentComplete C] {Y Z : C} (p : Y ⟶ Z)
    [IsSplitEpi p] : HasKernel p := by
  obtain ⟨X, i, zero, hS⟩ := (ConflationClass.isDeflation_iff _ p).mp
    (split_isDeflation_of_isSplitEpi p)
  exact HasLimit.mk ⟨_, ((ExactStructure.split C).isKernelCokernelPair _ hS).fIsKernel⟩

variable (C) in
/-- Four-way self-dual characterization of weakly idempotent complete additive categories:
(1) `IsWeaklyIdempotentComplete C`; (2) every split monomorphism is a split inflation;
(3) every split epimorphism admits a kernel; (4) every split epimorphism is a split deflation. -/
theorem tfae_isWeaklyIdempotentComplete :
    List.TFAE
      [IsWeaklyIdempotentComplete C,
       ∀ ⦃X Y : C⦄ (i : X ⟶ Y) [IsSplitMono i], (ExactStructure.split C).IsInflation i,
       ∀ ⦃Y Z : C⦄ (p : Y ⟶ Z) [IsSplitEpi p], HasKernel p,
       ∀ ⦃Y Z : C⦄ (p : Y ⟶ Z) [IsSplitEpi p], (ExactStructure.split C).IsDeflation p] := by
  tfae_have 1 → 2 := fun _ _ _ i _ ↦ split_isInflation_of_isSplitMono i
  tfae_have 2 → 1 := fun h ↦ ⟨fun i _ ↦ by
    obtain ⟨Z, p, zero, hS⟩ := (ConflationClass.isInflation_iff _ i).mp (h i)
    exact HasColimit.mk ⟨_, ((ExactStructure.split C).isKernelCokernelPair _ hS).gIsCokernel⟩⟩
  tfae_have 2 → 4 := fun h _ _ p _ ↦
    split_isDeflation_of_forall_split_isInflation (fun i _ ↦ h i) p
  tfae_have 4 → 3 := fun h _ _ p _ ↦ by
    obtain ⟨X, i, zero, hS⟩ := (ConflationClass.isDeflation_iff _ p).mp (h p)
    exact HasLimit.mk ⟨_, ((ExactStructure.split C).isKernelCokernelPair _ hS).fIsKernel⟩
  tfae_have 3 → 4 := fun h Y Z p _ ↦ by
    have : HasKernel p := h p
    have : HasCokernel p.op := HasColimit.mk
      ⟨_, KernelFork.IsLimit.ofιOp (kernel.ι p) (kernel.condition p) (kernelIsKernel p)⟩
    exact (ExactStructure.split_isInflation_iff_isDeflation_unop p.op).mp
      (split_isInflation_of_hasCokernel_of_isSplitMono p.op)
  tfae_have 4 → 2 := fun h X Y i _ ↦ by
    have : IsSplitEpi (retraction i) := ⟨⟨i, IsSplitMono.id i⟩⟩
    obtain ⟨Z, e, he⟩ := (ExactStructure.split_isDeflation_iff (retraction i)).mp (h (retraction i))
    let g : X ⟶ Z := i ≫ e.hom ≫ biprod.fst
    have hei : i ≫ e.hom = biprod.lift g (𝟙 X) := by
      apply biprod.hom_ext
      · simp [g]
      · have hhom : e.hom ≫ biprod.snd = retraction i := by rw [← he, Iso.hom_inv_id_assoc]
        rw [Category.assoc, hhom, IsSplitMono.id, biprod.lift_snd]
    have hlift := ExactStructure.split_isInflation_biprod_lift_id_right g
    rw [← hei] at hlift
    exact ((ExactStructure.split C).inflations.cancel_right_of_respectsIso i e.hom).mp hlift
  tfae_finish

/-- Weak idempotent completeness of an additive category passes to `Cᵒᵖ`. -/
instance instIsWeaklyIdempotentCompleteOp [IsWeaklyIdempotentComplete C] :
    IsWeaklyIdempotentComplete Cᵒᵖ where
  hasCokernel_of_isSplitMono i _ := by
    have : IsSplitEpi i.unop := ⟨⟨(retraction i).unop, Quiver.Hom.op_inj (IsSplitMono.id i)⟩⟩
    exact HasColimit.mk ⟨_, KernelFork.IsLimit.ofιOp (kernel.ι i.unop) (kernel.condition i.unop)
      (kernelIsKernel i.unop)⟩

variable (C) in
/-- An additive category `C` is weakly idempotent complete if and only if `Cᵒᵖ` is. -/
theorem isWeaklyIdempotentComplete_op_iff :
    IsWeaklyIdempotentComplete Cᵒᵖ ↔ IsWeaklyIdempotentComplete C := by
  refine ⟨fun _ ↦ ⟨fun i _ ↦ ?_⟩, fun _ ↦ inferInstance⟩
  have : IsSplitEpi i.op := ⟨⟨(retraction i).op, Quiver.Hom.unop_inj (IsSplitMono.id i)⟩⟩
  exact HasColimit.mk ⟨_, KernelFork.IsLimit.ofιUnop (kernel.ι i.op) (kernel.condition i.op)
    (kernelIsKernel i.op)⟩

end Additive

end PaperLib.CategoryTheory

namespace PaperLib.CategoryTheory.Exact.ExactStructure

open TauCeti TauCeti.ExactStructure
open _root_.CategoryTheory _root_.CategoryTheory.Limits ZeroObject PaperLib.CategoryTheory

section Cancellation

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

section WeaklyIdempotentComplete

variable [IsWeaklyIdempotentComplete C] (E : ExactStructure C)

/-- In a weakly idempotent complete exact category, every split monomorphism is an `E`-inflation. -/
theorem isInflation_of_isSplitMono {X Y : C} (i : X ⟶ Y) [IsSplitMono i] : E.IsInflation i :=
  E.isInflation_of_split_isInflation (split_isInflation_of_isSplitMono i)

/-- In a weakly idempotent complete exact category, every split epimorphism is an `E`-deflation. -/
theorem isDeflation_of_isSplitEpi {Y Z : C} (p : Y ⟶ Z) [IsSplitEpi p] : E.IsDeflation p :=
  E.isDeflation_of_split_isDeflation (split_isDeflation_of_isSplitEpi p)

/-- Deflation cancellation: if `f ≫ g` is an `E`-deflation, then `g` is an `E`-deflation. -/
theorem isDeflation_of_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : E.IsDeflation (f ≫ g)) : E.IsDeflation g := by
  have : HasPullback (f ≫ g) g := E.hasPullbacks_deflations.hasPullback g h
  have sq : IsPullback (pullback.fst (f ≫ g) g) (pullback.snd (f ≫ g) g) (f ≫ g) g :=
    IsPullback.of_hasPullback _ _
  set π₁ := pullback.fst (f ≫ g) g; set π₂ := pullback.snd (f ≫ g) g
  let σ : X ⟶ pullback (f ≫ g) g := sq.lift (𝟙 X) f (by simp)
  have hσ₁ : σ ≫ π₁ = 𝟙 X := sq.lift_fst _ _ _
  have : IsSplitMono σ := ⟨⟨π₁, hσ₁⟩⟩
  let ρ_L := cokernel.π σ
  have hσρ : σ ≫ ρ_L = 0 := cokernel.condition σ
  have hzeroP : σ ≫ (𝟙 _ - π₁ ≫ σ) = 0 := by simp [reassoc_of% hσ₁]
  let ι_L : cokernel σ ⟶ pullback (f ≫ g) g := cokernel.desc σ (𝟙 _ - π₁ ≫ σ) hzeroP
  have hρ_ι : ρ_L ≫ ι_L = 𝟙 _ - π₁ ≫ σ := cokernel.π_desc σ _ hzeroP
  have hι_ρ : ι_L ≫ ρ_L = 𝟙 (cokernel σ) := by
    rw [← cancel_epi ρ_L, ← Category.assoc, hρ_ι, Preadditive.sub_comp, Category.id_comp,
      Category.assoc, hσρ, comp_zero, sub_zero, Category.comp_id]
  have hι_π₁ : ι_L ≫ π₁ = 0 := by
    rw [← cancel_epi ρ_L, ← Category.assoc, hρ_ι, Preadditive.sub_comp, Category.id_comp,
      Category.assoc, hσ₁, Category.comp_id, sub_self, comp_zero]
  have hzero_g : (ι_L ≫ π₂) ≫ g = 0 := by
    rw [Category.assoc, ← sq.w, ← Category.assoc, hι_π₁, zero_comp]
  have : Mono (ι_L ≫ π₂) := ⟨fun a b hab ↦ by
    have hsub : (a - b) ≫ (ι_L ≫ π₂) = 0 := by rw [Preadditive.sub_comp, hab, sub_self]
    have hι0 : (a - b) ≫ ι_L = 0 := sq.hom_ext
      (by rw [Category.assoc, hι_π₁, comp_zero, zero_comp])
      (by rw [← Category.assoc] at hsub; rw [hsub, zero_comp])
    exact sub_eq_zero.mp (by rw [← Category.comp_id (a - b), ← hι_ρ, ← Category.assoc, hι0,
      zero_comp])⟩
  have hfac : ∀ {T : C} (u : T ⟶ Y) (hu : u ≫ g = 0),
      (sq.lift 0 u (by rw [zero_comp, hu]) ≫ ρ_L) ≫ (ι_L ≫ π₂) = u := fun {T} u hu ↦ by
    let w := sq.lift 0 u (by rw [zero_comp, hu])
    have hw₁ : w ≫ π₁ = 0 := sq.lift_fst _ _ _; have hw₂ : w ≫ π₂ = u := sq.lift_snd _ _ _
    change (w ≫ ρ_L) ≫ (ι_L ≫ π₂) = u
    rw [Category.assoc, ← Category.assoc ρ_L, hρ_ι, Preadditive.sub_comp, Category.id_comp,
      Preadditive.comp_sub, ← Category.assoc w (π₁ ≫ σ), ← Category.assoc w π₁, hw₁, zero_comp,
      zero_comp, sub_zero, hw₂]
  have : HasKernel g := HasLimit.mk ⟨_, KernelFork.IsLimit.ofι (ι_L ≫ π₂) hzero_g
    (fun u hu ↦ sq.lift 0 u (by rw [zero_comp, hu]) ≫ ρ_L) hfac
    (fun u hu m hm ↦ by rw [← cancel_mono (ι_L ≫ π₂), hm, hfac u hu])⟩
  exact isDeflation_of_hasKernel_of_isDeflation_comp E h

/-- Inflation cancellation: if `f ≫ g` is an `E`-inflation, then `f` is an `E`-inflation. -/
theorem isInflation_of_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : E.IsInflation (f ≫ g)) : E.IsInflation f :=
  (E.op_isDeflation_iff f.op).mp (isDeflation_of_comp E.op ((E.op_isDeflation_iff _).mpr h))

/-- If `f ≫ p` is `E`-admissible and `p` is a split monomorphism, then `f` is `E`-admissible. -/
theorem isAdmissible_of_comp_isSplitMono {X Y Y' : C} {f : X ⟶ Y} {p : Y ⟶ Y'} [IsSplitMono p]
    (h : E.IsAdmissible (f ≫ p)) : E.IsAdmissible f := by
  obtain ⟨I, q₀, i₀, hq₀, hi₀, hfac⟩ := (E.isAdmissible_iff _).mp h
  have : Epi q₀ := hq₀.epi
  have hi₀_eq : (i₀ ≫ retraction p) ≫ p = i₀ := (cancel_epi q₀).mp <| by
    calc q₀ ≫ (i₀ ≫ retraction p) ≫ p = (q₀ ≫ i₀) ≫ retraction p ≫ p := by simp [Category.assoc]
      _ = f ≫ (p ≫ retraction p) ≫ p := by rw [hfac]; simp
      _ = q₀ ≫ i₀ := by rw [IsSplitMono.id, Category.id_comp, hfac]
  have hi := isInflation_of_comp E (g := p) (by rwa [hi₀_eq])
  have hf : q₀ ≫ (i₀ ≫ retraction p) = f := by
    rw [← Category.assoc, hfac, Category.assoc, IsSplitMono.id, Category.comp_id]
  exact hf ▸ isAdmissible_comp hq₀ hi

/-- If `s ≫ f` is `E`-admissible and `s` is a split epimorphism, then `f` is `E`-admissible. -/
theorem isAdmissible_of_isSplitEpi_comp {X' X Y : C} {s : X' ⟶ X} [IsSplitEpi s] {f : X ⟶ Y}
    (h : E.IsAdmissible (s ≫ f)) : E.IsAdmissible f := by
  obtain ⟨I, q₀, i₀, hq₀, hi₀, hfac⟩ := (E.isAdmissible_iff _).mp h
  have : Mono i₀ := hi₀.mono
  have hq₀_eq : s ≫ (section_ s ≫ q₀) = q₀ := (cancel_mono i₀).mp <| by
    calc (s ≫ section_ s ≫ q₀) ≫ i₀ = s ≫ section_ s ≫ (q₀ ≫ i₀) := by simp [Category.assoc]
      _ = s ≫ (section_ s ≫ s) ≫ f := by rw [hfac]; simp
      _ = q₀ ≫ i₀ := by rw [IsSplitEpi.id, Category.id_comp, hfac]
  have hq := isDeflation_of_comp E (f := s) (by rwa [hq₀_eq])
  have hf : (section_ s ≫ q₀) ≫ i₀ = f := by
    rw [Category.assoc, hfac, ← Category.assoc, IsSplitEpi.id, Category.id_comp]
  exact hf ▸ isAdmissible_comp hq hi₀

/-- Arrow retracts of inflations in a weakly idempotent complete exact category remain
inflations. -/
theorem isInflation_of_retractArrow {X Y A B : C} {i : X ⟶ Y} {a : A ⟶ B}
    (ha : E.IsInflation a) (hr : RetractArrow i a) : E.IsInflation i := by
  have : IsSplitMono hr.i.left := ⟨⟨hr.r.left, hr.retract_left⟩⟩
  have hia : E.IsInflation (i ≫ hr.i.right) := by
    rw [← hr.i_w]; exact E.isInflation_comp _ _ (isInflation_of_isSplitMono E hr.i.left) ha
  exact isInflation_of_comp E hia

/-- Arrow retracts of deflations in a weakly idempotent complete exact category remain
deflations. -/
theorem isDeflation_of_retractArrow {Y Z B D : C} {p : Y ⟶ Z} {d : B ⟶ D}
    (hd : E.IsDeflation d) (hr : RetractArrow p d) : E.IsDeflation p :=
  (E.op_isInflation_iff p.op).mp
    (isInflation_of_retractArrow E.op ((E.op_isInflation_iff d.op).mpr hd) hr.op)

/-- In a weakly idempotent complete exact category, inflations are stable under arrow retracts. -/
instance instIsStableUnderRetractsInflations : E.inflations.IsStableUnderRetracts :=
  ⟨fun hr ha ↦ isInflation_of_retractArrow E ha hr⟩

/-- In a weakly idempotent complete exact category, deflations are stable under arrow retracts. -/
instance instIsStableUnderRetractsDeflations : E.deflations.IsStableUnderRetracts :=
  ⟨fun hr hd ↦ isDeflation_of_retractArrow E hd hr⟩

end WeaklyIdempotentComplete

/-- Arrow retracts of admissible morphisms in an idempotent complete exact category remain
admissible. -/
theorem isAdmissible_of_retractArrow [IsIdempotentComplete C] (E : ExactStructure C) {X Y A B : C}
    {f : X ⟶ Y} {a : A ⟶ B} (ha : E.IsAdmissible a) (hr : RetractArrow f a) :
    E.IsAdmissible f := by
  obtain ⟨I, p, j, hp, hj, rfl⟩ := (E.isAdmissible_iff a).mp ha
  obtain ⟨Q, c, hjc, hS⟩ := (ConflationClass.isInflation_iff E.toConflationClass j).mp hj
  have hpair := E.isKernelCokernelPair _ hS
  have : Epi p := hp.epi; have : Mono j := hj.mono
  have hpj : p ≫ (j ≫ hr.r.right ≫ hr.i.right) = (hr.r.left ≫ hr.i.left ≫ p) ≫ j := by
    calc p ≫ (j ≫ hr.r.right ≫ hr.i.right)
        = ((p ≫ j) ≫ hr.r.right) ≫ hr.i.right := by simp [Category.assoc]
      _ = hr.r.left ≫ (f ≫ hr.i.right) := by rw [hr.r_w.symm, Category.assoc]
      _ = (hr.r.left ≫ hr.i.left ≫ p) ≫ j := by rw [hr.i_w.symm]; simp [Category.assoc]
  have hjc0 : (j ≫ hr.r.right ≫ hr.i.right) ≫ c = 0 := by
    rw [← cancel_epi p, ← Category.assoc, hpj, Category.assoc, hjc, comp_zero, comp_zero]
  let eI : I ⟶ I := hpair.lift _ hjc0
  have heI : eI ≫ j = j ≫ hr.r.right ≫ hr.i.right := hpair.lift_f _ hjc0
  have hidem : eI ≫ eI = eI := by
    rw [← cancel_mono j, Category.assoc, heI, ← Category.assoc eI, heI]
    simp [reassoc_of% hr.retract_right]
  obtain ⟨J, sJ, rJ, hsJrJ, hrJsJ⟩ := IsIdempotentComplete.idempotents_split I eI hidem
  have : IsSplitMono sJ := ⟨⟨rJ, hsJrJ⟩⟩; have : IsSplitEpi rJ := ⟨⟨sJ, hsJrJ⟩⟩
  have hfac_f : (hr.i.left ≫ p ≫ rJ) ≫ (sJ ≫ j ≫ hr.r.right) = f := by
    calc (hr.i.left ≫ p ≫ rJ) ≫ (sJ ≫ j ≫ hr.r.right)
        = hr.i.left ≫ p ≫ (rJ ≫ sJ) ≫ j ≫ hr.r.right := by simp [Category.assoc]
      _ = hr.i.left ≫ p ≫ (eI ≫ j) ≫ hr.r.right := by rw [hrJsJ, Category.assoc]
      _ = hr.i.left ≫ (p ≫ j) ≫ hr.r.right ≫ (hr.i.right ≫ hr.r.right) := by
            rw [heI]; simp [Category.assoc]
      _ = hr.i.left ≫ ((p ≫ j) ≫ hr.r.right) := by rw [hr.retract_right]; simp [Category.assoc]
      _ = (hr.i.left ≫ hr.r.left) ≫ f := by rw [hr.r_w.symm, Category.assoc]
      _ = f := by simp [hr.retract_left]
  have hmf_comp : (sJ ≫ j ≫ hr.r.right) ≫ hr.i.right = sJ ≫ j := by
    calc (sJ ≫ j ≫ hr.r.right) ≫ hr.i.right
        = sJ ≫ (j ≫ hr.r.right ≫ hr.i.right) := by simp [Category.assoc]
      _ = sJ ≫ eI ≫ j := by rw [← heI]
      _ = (sJ ≫ rJ) ≫ sJ ≫ j := by rw [← hrJsJ]; simp [Category.assoc]
      _ = sJ ≫ j := by rw [hsJrJ, Category.id_comp]
  have hmf := isInflation_of_comp E (g := hr.i.right)
    (by rw [hmf_comp]; exact E.isInflation_comp _ _ (isInflation_of_isSplitMono E sJ) hj)
  have hpeI : p ≫ eI = hr.r.left ≫ hr.i.left ≫ p := by
    rw [← cancel_mono j, Category.assoc, heI, hpj]
  have hqf_comp : hr.r.left ≫ (hr.i.left ≫ p ≫ rJ) = p ≫ rJ := by
    calc hr.r.left ≫ (hr.i.left ≫ p ≫ rJ)
        = (hr.r.left ≫ hr.i.left ≫ p) ≫ rJ := by simp [Category.assoc]
      _ = p ≫ eI ≫ rJ := by rw [← hpeI, Category.assoc]
      _ = p ≫ rJ ≫ (sJ ≫ rJ) := by rw [← hrJsJ]; simp [Category.assoc]
      _ = p ≫ rJ := by rw [hsJrJ, Category.comp_id]
  have hqf := isDeflation_of_comp E (f := hr.r.left)
    (by rw [hqf_comp]; exact E.isDeflation_comp _ _ hp (isDeflation_of_isSplitEpi E rJ))
  exact hfac_f ▸ isAdmissible_comp hqf hmf

/-- In an idempotent complete exact category, admissible morphisms are stable under arrow
retracts. -/
instance instIsStableUnderRetractsAdmissibles [IsIdempotentComplete C] (E : ExactStructure C) :
    E.admissibles.IsStableUnderRetracts :=
  ⟨fun hr ha ↦ isAdmissible_of_retractArrow E ha hr⟩

end Cancellation

section SeparationNotWIC

/-- The object property on `FGModuleCat.{0} ℚ` of objects not isomorphic to the 1-dimensional
space `ℚ`. -/
def notIsoOneDim : ObjectProperty (FGModuleCat.{0} ℚ) :=
  fun V ↦ ¬ Nonempty (V ≅ FGModuleCat.of ℚ ℚ)

/-- Definitional unfolding of `notIsoOneDim`. -/
theorem notIsoOneDim_def (V : FGModuleCat.{0} ℚ) :
    notIsoOneDim V ↔ ¬ Nonempty (V ≅ FGModuleCat.of ℚ ℚ) := Iff.rfl

/-- A finite-dimensional `ℚ`-vector space belongs to `notIsoOneDim` if and only if its
`ℚ`-dimension is different from `1`. -/
@[simp, grind =]
theorem notIsoOneDim_iff_finrank_ne_one (V : FGModuleCat.{0} ℚ) :
    notIsoOneDim V ↔ Module.finrank ℚ V ≠ 1 := by
  rw [notIsoOneDim_def, not_iff_not]
  refine ⟨fun ⟨e⟩ ↦ by simpa using (FGModuleCat.isoToLinearEquiv e).finrank_eq, fun h ↦ ?_⟩
  obtain ⟨e⟩ := (FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq
    (R := ℚ) (M := V) (M' := ℚ)).mpr (by simpa using h)
  exact ⟨⟨ObjectProperty.homMk (ModuleCat.ofHom e.toLinearMap),
    ObjectProperty.homMk (ModuleCat.ofHom e.symm.toLinearMap),
    FGModuleCat.hom_ext (LinearMap.ext fun x ↦ e.left_inv x),
    FGModuleCat.hom_ext (LinearMap.ext fun x ↦ e.right_inv x)⟩⟩

private theorem shortExact_finrank_add_rat {S : ShortComplex (FGModuleCat.{0} ℚ)}
    (hS : S.ShortExact) :
    Module.finrank ℚ S.X₂ = Module.finrank ℚ S.X₁ + Module.finrank ℚ S.X₃ := by
  have hSM : (S.map (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ))).ShortExact :=
    hS.map_of_exact _
  have hinj : Function.Injective S.f.hom.hom := (ModuleCat.mono_iff_injective S.f.hom).mp hSM.mono_f
  have hsurj : Function.Surjective S.g.hom.hom :=
    (ModuleCat.epi_iff_surjective S.g.hom).mp hSM.epi_g
  have hex : Function.Exact S.f.hom.hom S.g.hom.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSM.exact
  have hrk := LinearMap.finrank_range_add_finrank_ker S.g.hom.hom
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hex.linearMap_ker_eq,
    LinearMap.finrank_range_of_inj hinj, add_comm] at hrk
  exact hrk.symm

/-- `notIsoOneDim` contains a zero object. -/
instance instContainsZeroNotIsoOneDim : notIsoOneDim.ContainsZero where
  exists_zero := ⟨FGModuleCat.of ℚ PUnit,
    { unique_to _ := ⟨⟨0⟩, fun _ ↦ FGModuleCat.hom_ext (LinearMap.ext fun x ↦ by
        rw [Subsingleton.elim x 0, map_zero]; rfl)⟩
      unique_from _ := ⟨⟨0⟩, fun _ ↦
        FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩ },
    by
      rw [notIsoOneDim_iff_finrank_ne_one]
      have : Module.finrank ℚ (FGModuleCat.of ℚ PUnit) = 0 := Module.finrank_zero_of_subsingleton
      omega⟩

/-- Finite-dimensional `ℚ`-vector spaces of dimension `≠ 1` form an extension-closed subcategory
of `FGModuleCat.{0} ℚ`. -/
theorem isExtensionClosed_notIsoOneDim :
    (ExactStructure.abelian (FGModuleCat.{0} ℚ)).IsExtensionClosed notIsoOneDim where
  prop_X₂ {S} hS h₁ h₃ := by
    rw [notIsoOneDim_iff_finrank_ne_one] at h₁ h₃ ⊢
    rw [shortExact_finrank_add_rat ((abelian_conflation S).mp hS)]; omega

/-- `notIsoOneDim` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsNotIsoOneDim : notIsoOneDim.IsClosedUnderIsomorphisms :=
  isExtensionClosed_notIsoOneDim.isClosedUnderIsomorphisms

/-- `notIsoOneDim` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsNotIsoOneDim : notIsoOneDim.IsClosedUnderBinaryProducts :=
  isExtensionClosed_notIsoOneDim.isClosedUnderBinaryProducts

/-- `notIsoOneDim.FullSubcategory` is nontrivial (`ℚ²` and `ℚ³` have distinct dimensions). -/
instance instNontrivialNotIsoOneDimFullSubcategory : Nontrivial notIsoOneDim.FullSubcategory :=
  ⟨⟨⟨FGModuleCat.of ℚ (ℚ × ℚ), by simp⟩,
    ⟨FGModuleCat.of ℚ (ℚ × (ℚ × ℚ)), by simp⟩,
    fun h ↦ by
      have hdim : Module.finrank ℚ (ℚ × ℚ) = Module.finrank ℚ (ℚ × (ℚ × ℚ)) :=
        congrArg (fun X : notIsoOneDim.FullSubcategory ↦ Module.finrank ℚ X.obj) h
      simp at hdim⟩⟩

/-- Sharpness witness in `notIsoOneDim.FullSubcategory`: composable morphisms `i : U ⟶ V` and
`j : V ⟶ W` such that `i` is a split monomorphism and `i ≫ j` is a split inflation, yet `i` admits
no cokernel and is not an inflation of the induced exact structure. -/
theorem exists_splitMono_not_hasCokernel_notIsoOneDim :
    ∃ (U V W : notIsoOneDim.FullSubcategory) (i : U ⟶ V) (j : V ⟶ W),
      IsSplitMono i ∧
      (ExactStructure.split notIsoOneDim.FullSubcategory).IsInflation (i ≫ j) ∧
      ¬ HasCokernel i ∧
      ¬ ((ExactStructure.abelian (FGModuleCat.{0} ℚ)).fullSubcategory
          notIsoOneDim isExtensionClosed_notIsoOneDim).IsInflation i := by
  let v2 : notIsoOneDim.FullSubcategory := ⟨FGModuleCat.of ℚ (ℚ × ℚ), by simp⟩
  let v3 : notIsoOneDim.FullSubcategory := ⟨FGModuleCat.of ℚ ((ℚ × ℚ) × ℚ), by simp⟩
  let v4 : notIsoOneDim.FullSubcategory := ⟨FGModuleCat.of ℚ ((ℚ × ℚ) × (ℚ × ℚ)), by simp⟩
  let i23 : v2 ⟶ v3 := ObjectProperty.homMk (FGModuleCat.ofHom (LinearMap.inl ℚ (ℚ × ℚ) ℚ))
  let r32 : v3 ⟶ v2 := ObjectProperty.homMk (FGModuleCat.ofHom (LinearMap.fst ℚ (ℚ × ℚ) ℚ))
  let j34 : v3 ⟶ v4 :=
    ObjectProperty.homMk (FGModuleCat.ofHom (LinearMap.prodMap LinearMap.id (LinearMap.inl ℚ ℚ ℚ)))
  have hism : IsSplitMono i23 := ⟨⟨r32,
    ObjectProperty.hom_ext _ (FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))⟩⟩
  have hno_infl : ¬ ((ExactStructure.abelian (FGModuleCat.{0} ℚ)).fullSubcategory
      notIsoOneDim isExtensionClosed_notIsoOneDim).IsInflation i23 := fun hinfl ↦ by
    obtain ⟨Q, p, zero, hS⟩ := (ConflationClass.isInflation_iff _ _).mp hinfl
    have hS' := (fullSubcategory_conflation_iff isExtensionClosed_notIsoOneDim _).mp hS
    have hdim := shortExact_finrank_add_rat ((abelian_conflation _).mp hS')
    have h2 : Module.finrank ℚ v2.obj = 2 := by change Module.finrank ℚ (ℚ × ℚ) = 2; simp
    have h3 : Module.finrank ℚ v3.obj = 3 := by change Module.finrank ℚ ((ℚ × ℚ) × ℚ) = 3; simp
    change Module.finrank ℚ v3.obj = Module.finrank ℚ v2.obj + Module.finrank ℚ Q.obj at hdim
    have hQ := (notIsoOneDim_iff_finrank_ne_one Q.obj).mp Q.property; omega
  refine ⟨v2, v3, v4, i23, j34, hism, ?_, ?_, hno_infl⟩
  · let p : v4 ⟶ v2 := ObjectProperty.homMk (FGModuleCat.ofHom (LinearMap.snd ℚ (ℚ × ℚ) (ℚ × ℚ)))
    let r : v4 ⟶ v2 := ObjectProperty.homMk (FGModuleCat.ofHom (LinearMap.fst ℚ (ℚ × ℚ) (ℚ × ℚ)))
    let s : v2 ⟶ v4 := ObjectProperty.homMk (FGModuleCat.ofHom (LinearMap.inr ℚ (ℚ × ℚ) (ℚ × ℚ)))
    have hzero : (i23 ≫ j34) ≫ p = 0 :=
      ObjectProperty.hom_ext _ (FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))
    have hfr : (i23 ≫ j34) ≫ r = 𝟙 v2 :=
      ObjectProperty.hom_ext _ (FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))
    have hsg : s ≫ p = 𝟙 v2 :=
      ObjectProperty.hom_ext _ (FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))
    have hid : r ≫ (i23 ≫ j34) + p ≫ s = 𝟙 v4 :=
      ObjectProperty.hom_ext _ (FGModuleCat.hom_ext (LinearMap.ext fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦
        Prod.ext (Prod.ext (add_zero a) (add_zero b)) (Prod.ext (zero_add c) (zero_add d))))
    exact (ExactStructure.split notIsoOneDim.FullSubcategory).isInflation_f
      (S := ShortComplex.mk (i23 ≫ j34) p hzero) ((ExactStructure.split_conflation _).mpr
        ⟨{ r := r, s := s, f_r := hfr, s_g := hsg, id := hid }⟩)
  · intro _
    exact hno_infl (((ExactStructure.abelian (FGModuleCat.{0} ℚ)).fullSubcategory
      notIsoOneDim isExtensionClosed_notIsoOneDim).isInflation_of_split_isInflation
      (split_isInflation_of_hasCokernel_of_isSplitMono i23))

/-- `notIsoOneDim.FullSubcategory` is not weakly idempotent complete. -/
theorem not_isWeaklyIdempotentComplete_notIsoOneDim :
    ¬ IsWeaklyIdempotentComplete notIsoOneDim.FullSubcategory := by
  intro h
  obtain ⟨_, _, _, i, _, _, _, hncok, _⟩ := exists_splitMono_not_hasCokernel_notIsoOneDim
  exact hncok (h.hasCokernel_of_isSplitMono i)

end SeparationNotWIC

section SeparationWICNotIC

/-- Finitely generated free `(ℚ × ℚ)`-modules in `FGModuleCat.{0} (ℚ × ℚ)`, defined as objects
isomorphic to `Fin n → ℚ × ℚ` for some `n : ℕ`. -/
def freeFGProdObj : ObjectProperty (FGModuleCat.{0} (ℚ × ℚ)) :=
  fun M ↦ ∃ n : ℕ, Nonempty (M ≅ FGModuleCat.of (ℚ × ℚ) (Fin n → ℚ × ℚ))

/-- Definitional unfolding of `freeFGProdObj`. -/
theorem freeFGProdObj_def (M : FGModuleCat.{0} (ℚ × ℚ)) :
    freeFGProdObj M ↔ ∃ n : ℕ, Nonempty (M ≅ FGModuleCat.of (ℚ × ℚ) (Fin n → ℚ × ℚ)) := Iff.rfl

/-- A finitely generated `(ℚ × ℚ)`-module belongs to `freeFGProdObj` if and only if it is free. -/
@[simp, grind =]
theorem freeFGProdObj_iff_free (M : FGModuleCat.{0} (ℚ × ℚ)) :
    freeFGProdObj M ↔ Module.Free (ℚ × ℚ) M := by
  rw [freeFGProdObj_def]
  refine ⟨fun ⟨_, ⟨e⟩⟩ ↦ Module.Free.of_equiv (FGModuleCat.isoToLinearEquiv e).symm, fun _ ↦ ?_⟩
  let eLin : M ≃ₗ[ℚ × ℚ] (Fin (Fintype.card _) → ℚ × ℚ) :=
    (Module.Free.chooseBasis (ℚ × ℚ) M).equivFun.trans
      (LinearEquiv.piCongrLeft (ℚ × ℚ) (fun _ ↦ ℚ × ℚ) (Fintype.equivFin _))
  exact ⟨Fintype.card _, ⟨⟨ObjectProperty.homMk (ModuleCat.ofHom eLin.toLinearMap),
    ObjectProperty.homMk (ModuleCat.ofHom eLin.symm.toLinearMap),
    FGModuleCat.hom_ext (LinearMap.ext fun x ↦ eLin.left_inv x),
    FGModuleCat.hom_ext (LinearMap.ext fun x ↦ eLin.right_inv x)⟩⟩⟩

private theorem finite_restrictRat (M : FGModuleCat.{0} (ℚ × ℚ)) :
    Module.Finite ℚ ((ModuleCat.restrictScalars (algebraMap ℚ (ℚ × ℚ))).obj M.obj) := by
  let V := (ModuleCat.restrictScalars (algebraMap ℚ (ℚ × ℚ))).obj M.obj
  let instMod : Module (ℚ × ℚ) V := (inferInstance : Module (ℚ × ℚ) M.obj)
  have instTow : @IsScalarTower ℚ (ℚ × ℚ) V _ instMod.toSMul V.isModule.toSMul :=
    ⟨fun q r m ↦ by
      change (q • r) • m = (algebraMap ℚ (ℚ × ℚ) q) • (r • m); rw [Algebra.smul_def, mul_smul]⟩
  exact @Module.Finite.trans ℚ (ℚ × ℚ) V _ _ _ _ V.isModule instMod instTow inferInstance M.property

private noncomputable def restrictRatObj (M : FGModuleCat.{0} (ℚ × ℚ)) : FGModuleCat.{0} ℚ :=
  ⟨(ModuleCat.restrictScalars (algebraMap ℚ (ℚ × ℚ))).obj M.obj, finite_restrictRat M⟩

private noncomputable def projEnd (r : ℚ × ℚ) (M : FGModuleCat.{0} (ℚ × ℚ)) :
    restrictRatObj M →ₗ[ℚ] restrictRatObj M where
  toFun x := (show M.obj from r • (show M.obj from x))
  map_add' x y := smul_add r (show M.obj from x) (show M.obj from y)
  map_smul' q x := by
    change r • ((algebraMap ℚ (ℚ × ℚ) q) • (show M.obj from x)) =
      (algebraMap ℚ (ℚ × ℚ) q) • (r • (show M.obj from x))
    rw [← mul_smul, ← mul_smul, mul_comm]

private noncomputable def compSub (r : ℚ × ℚ) (M : FGModuleCat.{0} (ℚ × ℚ)) :
    Submodule ℚ (restrictRatObj M) := LinearMap.ker (projEnd (1 - r) M)

private noncomputable def compProj (r : ℚ × ℚ) (hr : r * r = r) (M : FGModuleCat.{0} (ℚ × ℚ)) :
    restrictRatObj M →ₗ[ℚ] compSub r M :=
  (projEnd r M).codRestrict (compSub r M) fun x ↦ by
    change ((1 - r) : ℚ × ℚ) • (r • (show M.obj from x)) = 0
    rw [← mul_smul, sub_mul, one_mul, hr, sub_self, zero_smul]

private theorem projEnd_of_mem_compSub {r : ℚ × ℚ} {M : FGModuleCat.{0} (ℚ × ℚ)}
    (u : compSub r M) : projEnd r M u.1 = u.1 := by
  have hu : ((1 - r) : ℚ × ℚ) • (show M.obj from u.1) = 0 := u.2
  rwa [sub_smul, one_smul, sub_eq_zero, eq_comm] at hu

private noncomputable def compMap (r : ℚ × ℚ) {M N : FGModuleCat.{0} (ℚ × ℚ)} (f : M ⟶ N) :
    compSub r M →ₗ[ℚ] compSub r N where
  toFun u := ⟨(show N.obj from f.hom.hom (show M.obj from u.1)), by
    have hu : (1 - r) • (show M.obj from u.1) = 0 := u.2
    change (1 - r) • f.hom.hom (show M.obj from u.1) = 0
    rw [← f.hom.hom.map_smul, hu, map_zero]⟩
  map_add' u v := Subtype.ext (f.hom.hom.map_add (show M.obj from u.1) (show M.obj from v.1))
  map_smul' q u := Subtype.ext (f.hom.hom.map_smul (algebraMap ℚ (ℚ × ℚ) q) (show M.obj from u.1))

private noncomputable def compIso (r : ℚ × ℚ) {M N : FGModuleCat.{0} (ℚ × ℚ)} (e : M ≅ N) :
    compSub r M ≃ₗ[ℚ] compSub r N :=
  LinearEquiv.ofLinearMap (compMap r e.hom) (compMap r e.inv)
    (LinearMap.ext fun u ↦ Subtype.ext <| by
      change (e.inv ≫ e.hom).hom.hom (show N.obj from u.1) = (show N.obj from u.1)
      rw [e.inv_hom_id]; rfl)
    (LinearMap.ext fun u ↦ Subtype.ext <| by
      change (e.hom ≫ e.inv).hom.hom (show M.obj from u.1) = (show M.obj from u.1)
      rw [e.hom_inv_id]; rfl)

private theorem shortExact_compSub_finrank (r : ℚ × ℚ) (hr : r * r = r)
    {S : ShortComplex (FGModuleCat.{0} (ℚ × ℚ))} (hS : S.ShortExact) :
    Module.finrank ℚ (compSub r S.X₂) =
      Module.finrank ℚ (compSub r S.X₁) + Module.finrank ℚ (compSub r S.X₃) := by
  have hSM : (S.map (forget₂ (FGModuleCat.{0} (ℚ × ℚ)) (ModuleCat.{0} (ℚ × ℚ)))).ShortExact :=
    hS.map_of_exact _
  have hinj : Function.Injective (compMap r S.f) := fun u v huv ↦
    Subtype.ext (((ModuleCat.mono_iff_injective S.f.hom).mp hSM.mono_f) (congrArg Subtype.val huv))
  have hsurj : Function.Surjective (compMap r S.g) := fun w ↦ by
    have hsurjG : Function.Surjective S.g.hom.hom :=
      (ModuleCat.epi_iff_surjective S.g.hom).mp hSM.epi_g
    obtain ⟨y, hy⟩ := hsurjG (show S.X₃.obj from w.1)
    refine ⟨compProj r hr S.X₂ (show restrictRatObj S.X₂ from y), Subtype.ext ?_⟩
    have hgy : (show restrictRatObj S.X₃ from S.g.hom.hom (r • y)) = projEnd r S.X₃ w.1 := by
      change S.g.hom.hom (r • y) = r • (show S.X₃.obj from w.1)
      rw [S.g.hom.hom.map_smul, hy]
    exact hgy.trans (projEnd_of_mem_compSub w)
  have hexS : Function.Exact S.f.hom.hom S.g.hom.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSM.exact
  have hker : LinearMap.ker (compMap r S.g) = LinearMap.range (compMap r S.f) := by
    ext y; simp only [LinearMap.mem_ker, LinearMap.mem_range]
    refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ Subtype.ext (by
      change (S.f ≫ S.g).hom.hom (show S.X₁.obj from x.1) = 0; rw [S.zero]; rfl)⟩
    obtain ⟨x, hx⟩ := (hexS (show S.X₂.obj from y.1)).mp (congrArg Subtype.val hy)
    refine ⟨compProj r hr S.X₁ (show restrictRatObj S.X₁ from x), Subtype.ext ?_⟩
    have hfx : (show restrictRatObj S.X₂ from S.f.hom.hom (r • x)) = projEnd r S.X₂ y.1 := by
      change S.f.hom.hom (r • x) = r • (show S.X₂.obj from y.1)
      rw [S.f.hom.hom.map_smul, hx]
    exact hfx.trans (projEnd_of_mem_compSub y)
  have hrk := LinearMap.finrank_range_add_finrank_ker (compMap r S.g)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker,
    LinearMap.finrank_range_of_inj hinj, add_comm] at hrk
  exact hrk.symm

private theorem idem_one_zero : ((1, 0) : ℚ × ℚ) * (1, 0) = (1, 0) := by ext <;> simp

private theorem idem_zero_one : ((0, 1) : ℚ × ℚ) * (0, 1) = (0, 1) := by ext <;> simp

private noncomputable def fstPiEquiv (n : ℕ) :
    compSub (1, 0) (FGModuleCat.of (ℚ × ℚ) (Fin n → ℚ × ℚ)) ≃ₗ[ℚ] (Fin n → ℚ) where
  toFun u i := ((show Fin n → ℚ × ℚ from u.1) i).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨(show restrictRatObj (FGModuleCat.of (ℚ × ℚ) (Fin n → ℚ × ℚ)) from
      fun i ↦ (v i, (0 : ℚ))), by
    change (1 - ((1, 0) : ℚ × ℚ)) • (fun i : Fin n ↦ (v i, (0 : ℚ))) = 0; ext i <;> simp⟩
  left_inv u := Subtype.ext <| funext fun i ↦ Prod.ext rfl <| by
    let f : Fin n → ℚ × ℚ := u.1
    have hu : (1 - ((1, 0) : ℚ × ℚ)) • f = 0 := u.2
    have hi : (((1 - ((1, 0) : ℚ × ℚ)) • f) i).2 = 0 := by rw [hu]; rfl
    exact (by simpa using hi : (f i).2 = 0).symm
  right_inv _ := rfl

private noncomputable def sndPiEquiv (n : ℕ) :
    compSub (0, 1) (FGModuleCat.of (ℚ × ℚ) (Fin n → ℚ × ℚ)) ≃ₗ[ℚ] (Fin n → ℚ) where
  toFun u i := ((show Fin n → ℚ × ℚ from u.1) i).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨(show restrictRatObj (FGModuleCat.of (ℚ × ℚ) (Fin n → ℚ × ℚ)) from
      fun i ↦ ((0 : ℚ), v i)), by
    change (1 - ((0, 1) : ℚ × ℚ)) • (fun i : Fin n ↦ ((0 : ℚ), v i)) = 0; ext i <;> simp⟩
  left_inv u := Subtype.ext <| funext fun i ↦ Prod.ext (by
    let f : Fin n → ℚ × ℚ := u.1
    have hu : (1 - ((0, 1) : ℚ × ℚ)) • f = 0 := u.2
    have hi : (((1 - ((0, 1) : ℚ × ℚ)) • f) i).1 = 0 := by rw [hu]; rfl
    exact (by simpa using hi : (f i).1 = 0).symm) rfl
  right_inv _ := rfl

private theorem freeFGProdObj_iff_finrank_eq (M : FGModuleCat.{0} (ℚ × ℚ)) :
    freeFGProdObj M ↔
      Module.finrank ℚ (compSub (1, 0) M) = Module.finrank ℚ (compSub (0, 1) M) := by
  refine ⟨fun ⟨n, ⟨e⟩⟩ ↦ by
    rw [(compIso (1, 0) e).finrank_eq, (compIso (0, 1) e).finrank_eq, (fstPiEquiv n).finrank_eq,
      (sndPiEquiv n).finrank_eq], fun h ↦ ?_⟩
  let n := Module.finrank ℚ (compSub (1, 0) M)
  obtain ⟨b₁⟩ := (FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq
    (R := ℚ) (M := compSub (1, 0) M) (M' := Fin n → ℚ)).mpr (by simp [n])
  obtain ⟨b₂⟩ := (FiniteDimensional.nonempty_linearEquiv_iff_finrank_eq
    (R := ℚ) (M := compSub (0, 1) M) (M' := Fin n → ℚ)).mpr (by simp [n, ← h])
  let ψ : (Fin n → ℚ × ℚ) →ₗ[ℚ × ℚ] M.obj :=
    { toFun := fun f ↦ (show M.obj from (b₁.symm (fun i ↦ (f i).1)).1) +
        (show M.obj from (b₂.symm (fun i ↦ (f i).2)).1)
      map_add' := fun f g ↦ by
        have h1 : (fun i ↦ ((f + g) i).1) = (fun i ↦ (f i).1) + (fun i ↦ (g i).1) := rfl
        have h2 : (fun i ↦ ((f + g) i).2) = (fun i ↦ (f i).2) + (fun i ↦ (g i).2) := rfl
        rw [h1, h2, map_add, map_add]; exact add_add_add_comm _ _ _ _
      map_smul' := fun ⟨q₁, q₂⟩ f ↦ by
        have hs1 : (fun i ↦ ((((q₁, q₂) : ℚ × ℚ) • f) i).1) = q₁ • (fun i ↦ (f i).1) := rfl
        have hs2 : (fun i ↦ ((((q₁, q₂) : ℚ × ℚ) • f) i).2) = q₂ • (fun i ↦ (f i).2) := rfl
        dsimp only [RingHom.id_apply]; rw [hs1, hs2, map_smul, map_smul]
        let v1 : M.obj := (b₁.symm (fun i ↦ (f i).1)).1
        let v2 : M.obj := (b₂.symm (fun i ↦ (f i).2)).1
        change (algebraMap ℚ (ℚ × ℚ) q₁) • v1 + (algebraMap ℚ (ℚ × ℚ) q₂) • v2 =
          ((q₁, q₂) : ℚ × ℚ) • (v1 + v2)
        rw [smul_add]; congr 1
        · have hu1 : v1 = ((1, 0) : ℚ × ℚ) • v1 := (projEnd_of_mem_compSub (b₁.symm _)).symm
          conv_rhs => rw [hu1]
          conv_lhs => rw [hu1]
          rw [← mul_smul, ← mul_smul]; congr 1; ext <;> simp
        · have hu2 : v2 = ((0, 1) : ℚ × ℚ) • v2 := (projEnd_of_mem_compSub (b₂.symm _)).symm
          conv_rhs => rw [hu2]
          conv_lhs => rw [hu2]
          rw [← mul_smul, ← mul_smul]; congr 1; ext <;> simp }
  have hinj : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf; rw [LinearMap.mem_ker] at hf
    let v1 : compSub (1, 0) M := b₁.symm (fun i ↦ (f i).1)
    let v2 : compSub (0, 1) M := b₂.symm (fun i ↦ (f i).2)
    have h0 : v1.1 + v2.1 = 0 := hf
    have hv1 : v1 = 0 := Subtype.ext <| by
      have h10 : projEnd (1, 0) M (v1.1 + v2.1) = 0 := by rw [h0, map_zero]
      rw [map_add] at h10
      have hv20 : projEnd (1 - (0, 1)) M v2.1 = 0 := v2.2
      have he1 : (1 : ℚ × ℚ) - (0, 1) = (1, 0) := by ext <;> simp
      rw [he1] at hv20; rwa [projEnd_of_mem_compSub, hv20, add_zero] at h10
    have hv2 : v2 = 0 := Subtype.ext <| by
      have h01 : projEnd (0, 1) M (v1.1 + v2.1) = 0 := by rw [h0, map_zero]
      rw [map_add] at h01
      have hv10 : projEnd (1 - (1, 0)) M v1.1 = 0 := v1.2
      have he2 : (1 : ℚ × ℚ) - (1, 0) = (0, 1) := by ext <;> simp
      rw [he2] at hv10; rwa [hv10, projEnd_of_mem_compSub, zero_add] at h01
    have hf1 : (fun i ↦ (f i).1) = 0 := by simpa [v1] using congrArg b₁ hv1
    have hf2 : (fun i ↦ (f i).2) = 0 := by simpa [v2] using congrArg b₂ hv2
    exact funext fun i ↦ Prod.ext (congrFun hf1 i) (congrFun hf2 i)
  have hsurj : Function.Surjective ψ := fun x ↦ by
    let u1 := compProj (1, 0) idem_one_zero M (show restrictRatObj M from x)
    let u2 := compProj (0, 1) idem_zero_one M (show restrictRatObj M from x)
    refine ⟨fun i ↦ (b₁ u1 i, b₂ u2 i), ?_⟩
    change (show M.obj from (b₁.symm (b₁ u1)).1) + (show M.obj from (b₂.symm (b₂ u2)).1) = x
    rw [b₁.symm_apply_apply, b₂.symm_apply_apply]
    change ((1, 0) : ℚ × ℚ) • x + ((0, 1) : ℚ × ℚ) • x = x
    have h1 : ((1, 0) : ℚ × ℚ) + (0, 1) = 1 := by ext <;> simp
    rw [← add_smul, h1, one_smul]
  let eLin := LinearEquiv.ofBijective ψ ⟨hinj, hsurj⟩
  exact ⟨n, ⟨⟨ObjectProperty.homMk (ModuleCat.ofHom eLin.symm.toLinearMap),
    ObjectProperty.homMk (ModuleCat.ofHom eLin.toLinearMap),
    FGModuleCat.hom_ext (LinearMap.ext fun x ↦ eLin.right_inv x),
    FGModuleCat.hom_ext (LinearMap.ext fun f ↦ eLin.left_inv f)⟩⟩⟩

/-- `freeFGProdObj` contains a zero object (`Fin 0 → ℚ × ℚ`). -/
instance instContainsZeroFreeFGProdObj : freeFGProdObj.ContainsZero where
  exists_zero := ⟨FGModuleCat.of (ℚ × ℚ) (Fin 0 → ℚ × ℚ),
    { unique_to _ := ⟨⟨0⟩, fun _ ↦ FGModuleCat.hom_ext (LinearMap.ext fun x ↦ by
        rw [Subsingleton.elim x 0, map_zero]; rfl)⟩
      unique_from _ := ⟨⟨0⟩, fun _ ↦
        FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩ },
    ⟨0, ⟨Iso.refl _⟩⟩⟩

/-- Finitely generated free `(ℚ × ℚ)`-modules form an extension-closed subcategory of
`FGModuleCat.{0} (ℚ × ℚ)`. -/
theorem isExtensionClosed_freeFGProdObj :
    (ExactStructure.abelian (FGModuleCat.{0} (ℚ × ℚ))).IsExtensionClosed freeFGProdObj where
  prop_X₂ {S} hS h₁ h₃ := by
    rw [freeFGProdObj_iff_finrank_eq] at h₁ h₃ ⊢
    have hSE := (abelian_conflation S).mp hS
    rw [shortExact_compSub_finrank (1, 0) idem_one_zero hSE,
      shortExact_compSub_finrank (0, 1) idem_zero_one hSE, h₁, h₃]

/-- `freeFGProdObj` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsFreeFGProdObj : freeFGProdObj.IsClosedUnderIsomorphisms :=
  isExtensionClosed_freeFGProdObj.isClosedUnderIsomorphisms

/-- `freeFGProdObj` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsFreeFGProdObj :
    freeFGProdObj.IsClosedUnderBinaryProducts :=
  isExtensionClosed_freeFGProdObj.isClosedUnderBinaryProducts

/-- The full subcategory of finitely generated free `(ℚ × ℚ)`-modules is weakly idempotent
complete. -/
instance instIsWeaklyIdempotentCompleteFreeFGProdObj :
    IsWeaklyIdempotentComplete freeFGProdObj.FullSubcategory where
  hasCokernel_of_isSplitMono {U V} i _ := by
    let fC : U.obj ⟶ V.obj := freeFGProdObj.ι.map i
    have : IsSplitMono fC := inferInstance
    let K : FGModuleCat.{0} (ℚ × ℚ) := cokernel fC
    have hSE : (ShortComplex.mk fC (cokernel.π fC) (cokernel.condition fC)).ShortExact :=
      (ExactStructure.abelian_conflation _).mp (ExactStructure.abelian_conflation_of_mono fC)
    have h1 := shortExact_compSub_finrank (1, 0) idem_one_zero hSE
    have h2 := shortExact_compSub_finrank (0, 1) idem_zero_one hSE
    have hU := (freeFGProdObj_iff_finrank_eq U.obj).mp U.property
    have hV := (freeFGProdObj_iff_finrank_eq V.obj).mp V.property
    change Module.finrank ℚ (compSub (1, 0) V.obj) =
      Module.finrank ℚ (compSub (1, 0) U.obj) + Module.finrank ℚ (compSub (1, 0) K) at h1
    change Module.finrank ℚ (compSub (0, 1) V.obj) =
      Module.finrank ℚ (compSub (0, 1) U.obj) + Module.finrank ℚ (compSub (0, 1) K) at h2
    let Ksub : freeFGProdObj.FullSubcategory := ⟨K, (freeFGProdObj_iff_finrank_eq K).mpr (by omega)⟩
    let πsub : V ⟶ Ksub := ObjectProperty.homMk (cokernel.π fC)
    have hcond : i ≫ πsub = 0 := ObjectProperty.hom_ext _ (cokernel.condition fC)
    have : Epi πsub := ⟨fun a b hab ↦ ObjectProperty.hom_ext _
      ((cancel_epi (cokernel.π fC)).mp (congrArg InducedCategory.Hom.hom hab))⟩
    have hdesc : ∀ {T : freeFGProdObj.FullSubcategory} (k : V ⟶ T) (hk : i ≫ k = 0),
        πsub ≫ ObjectProperty.homMk (cokernel.desc fC k.hom
          (by simpa [fC] using congrArg InducedCategory.Hom.hom hk)) = k :=
      fun _ _ ↦ ObjectProperty.hom_ext _ (cokernel.π_desc _ _ _)
    exact HasColimit.mk ⟨_, CokernelCofork.IsColimit.ofπ πsub hcond
      (fun k hk ↦ ObjectProperty.homMk (cokernel.desc fC k.hom
        (by simpa [fC] using congrArg InducedCategory.Hom.hom hk)))
      hdesc (fun k hk m hm ↦ by rw [← cancel_epi πsub, hm, hdesc k hk])⟩

private def freeRankOneProd : freeFGProdObj.FullSubcategory :=
  ⟨FGModuleCat.of (ℚ × ℚ) (Fin 1 → ℚ × ℚ), ⟨1, ⟨Iso.refl _⟩⟩⟩

private def lsmulRankOne (r : ℚ × ℚ) : freeRankOneProd ⟶ freeRankOneProd :=
  ObjectProperty.homMk (FGModuleCat.ofHom (LinearMap.lsmul (ℚ × ℚ) (Fin 1 → ℚ × ℚ) r))

private theorem lsmulRankOne_comp (r s : ℚ × ℚ) :
    lsmulRankOne r ≫ lsmulRankOne s = lsmulRankOne (s * r) :=
  ObjectProperty.hom_ext _ (FGModuleCat.hom_ext (LinearMap.ext fun f ↦ (mul_smul s r f).symm))

private theorem lsmulRankOne_zero : lsmulRankOne 0 = 0 :=
  ObjectProperty.hom_ext _ (FGModuleCat.hom_ext (LinearMap.ext fun _ ↦ zero_smul _ _))

private theorem not_factor_fstIdemRankOne (I : freeFGProdObj.FullSubcategory)
    (q : freeRankOneProd ⟶ I) (m : I ⟶ freeRankOneProd)
    (hsurj : Function.Surjective q.hom.hom.hom) (hinj : Function.Injective m.hom.hom.hom)
    (hqm : q ≫ m = lsmulRankOne (1, 0)) : False := by
  have hqm' : q.hom ≫ m.hom = (lsmulRankOne (1, 0)).hom := congrArg InducedCategory.Hom.hom hqm
  have h01 : ((1, 0) : ℚ × ℚ) * (0, 1) = 0 := by ext <;> simp
  have hI2_zero : ∀ u : compSub (0, 1) I.obj, u = 0 := fun u ↦ by
    obtain ⟨x, hx⟩ := hsurj (show I.obj.obj from u.1)
    have hu_mem : ((0, 1) : ℚ × ℚ) • (show I.obj.obj from u.1) = (show I.obj.obj from u.1) :=
      projEnd_of_mem_compSub u
    have hmu : m.hom.hom.hom (show I.obj.obj from u.1) = 0 := by
      rw [← hu_mem, ← hx, ← q.hom.hom.hom.map_smul]
      change (q.hom ≫ m.hom).hom.hom (((0, 1) : ℚ × ℚ) • x) = 0; rw [hqm']
      change ((1, 0) : ℚ × ℚ) • (((0, 1) : ℚ × ℚ) • x) = 0; rw [← mul_smul, h01, zero_smul]
    exact Subtype.ext (hinj (hmu.trans m.hom.hom.hom.map_zero.symm))
  have : Subsingleton (compSub (0, 1) I.obj) := ⟨fun a b ↦ (hI2_zero a).trans (hI2_zero b).symm⟩
  have hdim2 : Module.finrank ℚ (compSub (0, 1) I.obj) = 0 := Module.finrank_zero_of_subsingleton
  let e0 : freeRankOneProd.obj.obj := (show Fin 1 → ℚ × ℚ from fun _ ↦ (1, 0))
  have he0_mem : (show restrictRatObj I.obj from q.hom.hom.hom e0) ∈ compSub (1, 0) I.obj := by
    change (1 - ((1, 0) : ℚ × ℚ)) • q.hom.hom.hom e0 = 0; rw [← q.hom.hom.hom.map_smul]
    have h0 : (1 - ((1, 0) : ℚ × ℚ)) • e0 = 0 := by
      change (1 - ((1, 0) : ℚ × ℚ)) • (fun _ : Fin 1 ↦ ((1 : ℚ), (0 : ℚ))) = (0 : Fin 1 → ℚ × ℚ)
      ext _ <;> simp
    rw [h0, map_zero]
  have he0_ne : (⟨(show restrictRatObj I.obj from q.hom.hom.hom e0), he0_mem⟩ :
      compSub (1, 0) I.obj) ≠ 0 := fun hz ↦ by
    have hqz : q.hom.hom.hom e0 = 0 := congrArg Subtype.val hz
    have hmq : (q.hom ≫ m.hom).hom.hom e0 = 0 := by
      change m.hom.hom.hom (q.hom.hom.hom e0) = 0; rw [hqz, map_zero]
    rw [hqm'] at hmq
    have h10 : (((1, 0) : ℚ × ℚ) • (fun _ : Fin 1 ↦ ((1 : ℚ), (0 : ℚ)))) 0 = (0 : ℚ × ℚ) :=
      congrFun hmq 0
    exact (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa using congrArg Prod.fst h10)
  have : Nontrivial (compSub (1, 0) I.obj) := ⟨⟨_, 0, he0_ne⟩⟩
  have hdim1 : 0 < Module.finrank ℚ (compSub (1, 0) I.obj) := Module.finrank_pos
  have hIfree := (freeFGProdObj_iff_finrank_eq I.obj).mp I.property; omega

/-- The weakly idempotent complete exact category `freeFGProdObj.FullSubcategory` is not
idempotent complete: the idempotent `(x, y) ↦ (x, 0)` on `ℚ × ℚ` does not split in it. -/
theorem not_isIdempotentComplete_freeFGProdObj :
    ¬ IsIdempotentComplete freeFGProdObj.FullSubcategory := by
  intro hIC
  have hp : lsmulRankOne (1, 0) ≫ lsmulRankOne (1, 0) = lsmulRankOne (1, 0) := by
    rw [lsmulRankOne_comp, idem_one_zero]
  obtain ⟨Y, s, q, hsq, hqs⟩ := hIC.idempotents_split freeRankOneProd (lsmulRankOne (1, 0)) hp
  have hsq' : s.hom ≫ q.hom = 𝟙 Y.obj := congrArg InducedCategory.Hom.hom hsq
  have hsurj : Function.Surjective q.hom.hom.hom := fun y ↦
    ⟨s.hom.hom.hom y, by change (s.hom ≫ q.hom).hom.hom y = y; rw [hsq']; rfl⟩
  have hinj : Function.Injective s.hom.hom.hom := fun y₁ y₂ hy ↦ by
    have h1 : (s.hom ≫ q.hom).hom.hom y₁ = (s.hom ≫ q.hom).hom.hom y₂ :=
      congrArg q.hom.hom.hom hy
    rw [hsq'] at h1; exact h1
  exact not_factor_fstIdemRankOne Y q s hsurj hinj hqs

/-- Sharpness of `[IsIdempotentComplete C]` in `isAdmissible_of_retractArrow`: in the weakly
idempotent complete exact category `freeFGProdObj.FullSubcategory`, there is an arrow retract `f`
of an admissible morphism `a` such that `f` is not admissible. -/
theorem exists_retractArrow_not_isAdmissible_freeFGProdObj :
    let E := (ExactStructure.abelian (FGModuleCat.{0} (ℚ × ℚ))).fullSubcategory
      freeFGProdObj isExtensionClosed_freeFGProdObj
    ∃ (X Y A B : freeFGProdObj.FullSubcategory) (f : X ⟶ Y) (a : A ⟶ B),
      E.IsAdmissible a ∧ Nonempty (RetractArrow f a) ∧ ¬ E.IsAdmissible f := by
  intro E
  let A : freeFGProdObj.FullSubcategory := freeRankOneProd ⊞ freeRankOneProd
  let p : A ⟶ freeRankOneProd := biprod.desc (lsmulRankOne (1, 0)) (lsmulRankOne (0, 1))
  let j : freeRankOneProd ⟶ A := biprod.lift (lsmulRankOne (1, 0)) (lsmulRankOne (0, 1))
  have hff : lsmulRankOne (1, 0) ≫ lsmulRankOne (1, 0) = lsmulRankOne (1, 0) := by
    rw [lsmulRankOne_comp, idem_one_zero]
  have hss : lsmulRankOne (0, 1) ≫ lsmulRankOne (0, 1) = lsmulRankOne (0, 1) := by
    rw [lsmulRankOne_comp, idem_zero_one]
  have hfs : lsmulRankOne (1, 0) ≫ lsmulRankOne (0, 1) = 0 := by
    rw [lsmulRankOne_comp]; have h0 : ((0, 1) : ℚ × ℚ) * (1, 0) = 0 := by ext <;> simp
    rw [h0, lsmulRankOne_zero]
  have hsf : lsmulRankOne (0, 1) ≫ lsmulRankOne (1, 0) = 0 := by
    rw [lsmulRankOne_comp]; have h0 : ((1, 0) : ℚ × ℚ) * (0, 1) = 0 := by ext <;> simp
    rw [h0, lsmulRankOne_zero]
  have hjp : j ≫ p = 𝟙 freeRankOneProd := by
    simp only [j, p, biprod.lift_desc, hff, hss]
    refine ObjectProperty.hom_ext _ (FGModuleCat.hom_ext (LinearMap.ext fun f ↦ ?_))
    change ((1, 0) : ℚ × ℚ) • f + ((0, 1) : ℚ × ℚ) • f = f
    have h1 : ((1, 0) : ℚ × ℚ) + (0, 1) = 1 := by ext <;> simp
    rw [← add_smul, h1, one_smul]
  have : IsSplitEpi p := ⟨⟨j, hjp⟩⟩; have : IsSplitMono j := ⟨⟨p, hjp⟩⟩
  have ha : E.IsAdmissible (p ≫ j) :=
    isAdmissible_comp (isDeflation_of_isSplitEpi E p) (isInflation_of_isSplitMono E j)
  have hinl_pj : biprod.inl ≫ (p ≫ j) = lsmulRankOne (1, 0) ≫ biprod.inl := by
    apply biprod.hom_ext <;> simp [p, j, hff, hfs]
  have hpj_fst : (p ≫ j) ≫ biprod.fst = biprod.fst ≫ lsmulRankOne (1, 0) := by
    apply biprod.hom_ext' <;> simp [p, j, hff, hsf]
  let rArr : RetractArrow (lsmulRankOne (1, 0)) (p ≫ j) :=
    { i := Arrow.homMk biprod.inl biprod.inl hinl_pj
      r := Arrow.homMk biprod.fst biprod.fst hpj_fst.symm
      retract := by ext <;> simp }
  refine ⟨freeRankOneProd, freeRankOneProd, A, A, lsmulRankOne (1, 0), p ≫ j, ha, ⟨rArr⟩, ?_⟩
  intro hf
  obtain ⟨I, q, m, hq, hm, hqm⟩ := (E.isAdmissible_iff _).mp hf
  have hqEpi : Epi q.hom := (abelian_isDeflation_iff _).mp
    ((isConflationExact_ι isExtensionClosed_freeFGProdObj).map_isDeflation hq)
  have hmMono : Mono m.hom := (abelian_isInflation_iff _).mp
    ((isConflationExact_ι isExtensionClosed_freeFGProdObj).map_isInflation hm)
  have hqEpiM : Epi ((forget₂ (FGModuleCat.{0} (ℚ × ℚ)) (ModuleCat.{0} (ℚ × ℚ))).map q.hom) :=
    inferInstance
  have hmMonoM : Mono ((forget₂ (FGModuleCat.{0} (ℚ × ℚ)) (ModuleCat.{0} (ℚ × ℚ))).map m.hom) :=
    inferInstance
  exact not_factor_fstIdemRankOne I q m
    ((ModuleCat.epi_iff_surjective _).mp hqEpiM)
    ((ModuleCat.mono_iff_injective _).mp hmMonoM) hqm

end SeparationWICNotIC

end PaperLib.CategoryTheory.Exact.ExactStructure
