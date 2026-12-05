module

public import PaperLib.CategoryTheory.Exact.QuillenExact.ObscureAxiom

import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Intrinsic Diagram Calculus in Quillen Exact Categories

Intrinsic `3 × 3` (nine), four/five, and snake lemmas in Quillen exact categories `(C, E)` —
induced kernel/cokernel maps, universal snake connecting morphism in any exact category,
conflation-glued exactness and admissibility under `[IsWeaklyIdempotentComplete C]`, and
`[Nontrivial]` witnesses (including sharpness in `notIsoOneDim.FullSubcategory`).

## Main declarations

- `PaperLib.CategoryTheory.Exact.ExactStructure.conflation_row₃_of_nine`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.conflation_row₁_of_nine`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.conflation_row₂_of_nine`: intrinsic `3 × 3`
  (nine) lemma.
- `PaperLib.CategoryTheory.Exact.ExactStructure.mono_of_four_lemma`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.epi_of_four_lemma`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.isIso_of_five_lemma`: four and five lemmas for
  conflation-glued chains.
- `PaperLib.CategoryTheory.Exact.ExactStructure.snakeKerMap₁`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.snakeKerMap₂`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.snakeCokerMap₁`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.snakeCokerMap₂`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.snakeConnecting`: induced kernel/cokernel maps and
  universal snake connecting morphism
  (`PaperLib.CategoryTheory.Exact.ExactStructure.comp_snakeConnecting_of_diagram`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.eq_snakeConnecting_of_spec`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.snakeConnecting_naturality`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.isIso_snakeConnecting_of_isIso₂`).
- `PaperLib.CategoryTheory.Exact.ExactStructure.exists_conflation_snakeConnecting`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.isAdmissible_snakeConnecting`: conflation-glued
  exactness and admissibility under `[IsWeaklyIdempotentComplete C]`.
- `[Nontrivial]` witnesses:
`PaperLib.CategoryTheory.Exact.ExactStructure.exists_snakeConnecting_not_isAdmissible_notIsoOneDim`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.exists_snakeConnecting_isAdmissible_ne_zero`
  (with `PaperLib.CategoryTheory.Exact.ExactStructure.instNontrivialNotIsoOneDimFullSubcategory`
  from `ObscureAxiom`).
-/

public section
universe v u

open CategoryTheory CategoryTheory.Limits ZeroObject TauCeti TauCeti.ExactStructure
open PaperLib.CategoryTheory (IsWeaklyIdempotentComplete)

namespace PaperLib.CategoryTheory.Exact.ExactStructure

section NineLemma
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (E : ExactStructure C) {R₁ R₂ R₃ : ShortComplex C} {α : R₁ ⟶ R₂} {β : R₂ ⟶ R₃}
  {h₁ : α.τ₁ ≫ β.τ₁ = 0} {h₂ : α.τ₂ ≫ β.τ₂ = 0} {h₃ : α.τ₃ ≫ β.τ₃ = 0}
  (hc₁ : E.Conflation (ShortComplex.mk α.τ₁ β.τ₁ h₁))
  (hc₂ : E.Conflation (ShortComplex.mk α.τ₂ β.τ₂ h₂))
  (hc₃ : E.Conflation (ShortComplex.mk α.τ₃ β.τ₃ h₃))
include hc₁ hc₂ hc₃

/-- Quotient row conflation (`3 × 3` / nine lemma, part 1): if all three columns and the first
two rows `R₁, R₂` of a commutative `3 × 3` grid are `E`-conflations, so is `R₃`. -/
theorem conflation_row₃_of_nine (hr₁ : E.Conflation R₁) (hr₂ : E.Conflation R₂) :
    E.Conflation R₃ := by
  obtain ⟨Q, c, a, b, hc, hb, hQ₁, hQ₂, hfc, hcb⟩ := E.exists_conflation_comp hc₁ hr₂
  obtain ⟨Q', c', a', b', hc', hb', hQ'₁, hQ'₂, huc', hc'b'⟩ := E.exists_conflation_comp hr₁ hc₂
  have hQ'₁_eq : E.Conflation (ShortComplex.mk (α.τ₁ ≫ R₂.f) c' (by rwa [α.comm₁₂])) := by
    convert hQ'₁ using 2; exact α.comm₁₂
  have hpQ₁ := E.isKernelCokernelPair _ hQ₁; have hpQ'₁ := E.isKernelCokernelPair _ hQ'₁_eq
  let e : Q' ≅ Q := IsColimit.coconePointUniqueUpToIso hpQ'₁.gIsCokernel hpQ₁.gIsCokernel
  have hec : c' ≫ e.hom = c := IsColimit.comp_coconePointUniqueUpToIso_hom
    hpQ'₁.gIsCokernel hpQ₁.gIsCokernel WalkingParallelPair.one
  let α' : R₁.X₃ ⟶ Q := a' ≫ e.hom; let β' : Q ⟶ R₃.X₂ := e.inv ≫ b'
  have hα'β' : α' ≫ β' = 0 := by simp [α', β', hb']
  have hQ₂' : E.Conflation (ShortComplex.mk α' β' hα'β') := E.conflation_of_iso
    (S := ShortComplex.mk a' b' hb')
    (ShortComplex.isoMk (Iso.refl _) e (Iso.refl _) (by simp [α']) (by simp [β'])) hQ'₂
  have hcβ' : c ≫ β' = β.τ₂ := by rw [← hec, Category.assoc]; simp [β', hc'b']
  have hg₁α' : R₁.g ≫ α' = α.τ₂ ≫ c := by rw [← hec, ← Category.assoc, ← huc', Category.assoc]
  have : Epi β.τ₁ := (E.isKernelCokernelPair _ hc₁).epi_g
  have : Epi R₁.g := (E.isKernelCokernelPair _ hr₁).epi_g; have : Epi c := hpQ₁.epi_g
  have haβ' : a ≫ β' = R₃.f := (cancel_epi β.τ₁).mp
    (by rw [← Category.assoc, ← hfc, Category.assoc, hcβ', β.comm₁₂])
  have hα'b : α' ≫ b = α.τ₃ := (cancel_epi R₁.g).mp
    (by rw [← Category.assoc, hg₁α', Category.assoc, hcb, α.comm₂₃])
  have hβ'g₃ : β' ≫ R₃.g = b ≫ β.τ₃ := (cancel_epi c).mp
    (by rw [← Category.assoc, hcβ', ← Category.assoc, hcb, β.comm₂₃])
  have hpb : IsPullback b β' β.τ₃ R₃.g := E.isPullback_of_conflation_of_isIso₁
    ({ τ₁ := 𝟙 R₁.X₃, τ₂ := b, τ₃ := R₃.g, comm₁₂ := by simpa using hα'b.symm
       comm₂₃ := hβ'g₃.symm } : ShortComplex.mk α' β' hα'β' ⟶ ShortComplex.mk α.τ₃ β.τ₃ h₃) hQ₂' hc₃
  have hpQ₂ := E.isKernelCokernelPair _ hQ₂; have : Mono a := hpQ₂.mono_f
  have : Mono R₃.f := ⟨fun x y hxy ↦ sub_eq_zero.mp <| (cancel_mono a).mp <| by
    simpa using (hpb.hom_ext
      (by simpa using (by rw [Category.assoc, hb, comp_zero] : ((x - y) ≫ a) ≫ b = 0))
      (by simpa using (by rw [Category.assoc, haβ', Preadditive.sub_comp, hxy, sub_self] :
        ((x - y) ≫ a) ≫ β' = 0)))⟩
  have hfac : ∀ {T : C} (t : T ⟶ R₃.X₂) (ht : t ≫ R₃.g = 0), ∃ s : T ⟶ R₃.X₁, s ≫ R₃.f = t :=
    fun t ht ↦ ⟨hpQ₂.lift (hpb.lift 0 t (by rw [zero_comp, ht])) (hpb.lift_fst _ _ _),
      by rw [← haβ', ← Category.assoc, hpQ₂.lift_f, hpb.lift_snd]⟩
  exact conflation_of_isLimit_of_isDeflation_comp E
    (KernelFork.IsLimit.ofι' _ _ fun t ht ↦ ⟨(hfac t ht).choose, (hfac t ht).choose_spec⟩)
    (q := β') (hβ'g₃ ▸ E.isDeflation_comp _ _ (E.isDeflation_g hQ₂) (E.isDeflation_g hc₃))

/-- Subobject row conflation (`3 × 3` / nine lemma, part 2): if all three columns and the last
two rows `R₂, R₃` of a commutative `3 × 3` grid are `E`-conflations, so is `R₁`. -/
theorem conflation_row₁_of_nine (hr₂ : E.Conflation R₂) (hr₃ : E.Conflation R₃) :
    E.Conflation R₁ := (E.op_conflation_op_iff R₁).mp <|
  conflation_row₃_of_nine E.op (α := ShortComplex.opMap β) (β := ShortComplex.opMap α)
    (h₁ := by change β.τ₃.op ≫ α.τ₃.op = 0; rw [← op_comp, h₃, op_zero])
    (h₂ := by change β.τ₂.op ≫ α.τ₂.op = 0; rw [← op_comp, h₂, op_zero])
    (h₃ := by change β.τ₁.op ≫ α.τ₁.op = 0; rw [← op_comp, h₁, op_zero])
    ((E.op_conflation_op_iff _).mpr hc₃) ((E.op_conflation_op_iff _).mpr hc₂)
    ((E.op_conflation_op_iff _).mpr hc₁) ((E.op_conflation_op_iff _).mpr hr₃)
    ((E.op_conflation_op_iff _).mpr hr₂)

/-- Middle row conflation (`3 × 3` / nine lemma, part 3): if all three columns and the outer
rows `R₁, R₃` of a commutative `3 × 3` grid are `E`-conflations, so is `R₂`. -/
theorem conflation_row₂_of_nine (hr₁ : E.Conflation R₁) (hr₃ : E.Conflation R₃) :
    E.Conflation R₂ := by
  have : HasPushout α.τ₁ R₁.f := E.hasPushouts_inflations.hasPushout R₁.f (E.isInflation_f hc₁)
  have sq := IsPushout.of_hasPushout α.τ₁ R₁.f
  set a := pushout.inl α.τ₁ R₁.f; set b := pushout.inr α.τ₁ R₁.f
  have hC₁' := E.conflation_cobaseChange hc₁ sq; rw [cobaseChange_def] at hC₁'
  set v₁' := cobaseChangeπ (ShortComplex.mk α.τ₁ β.τ₁ h₁) sq
  have hav₁' : a ≫ v₁' = β.τ₁ := inl_cobaseChangeπ (ShortComplex.mk α.τ₁ β.τ₁ h₁) sq
  have hbv₁' : b ≫ v₁' = 0 := inr_cobaseChangeπ (ShortComplex.mk α.τ₁ β.τ₁ h₁) sq
  have hR₁' := E.conflation_cobaseChange hr₁ sq.flip; rw [cobaseChange_def] at hR₁'
  set g₁' := cobaseChangeπ R₁ sq.flip; have hbg₁' : b ≫ g₁' = R₁.g := inl_cobaseChangeπ R₁ sq.flip
  let m : pushout α.τ₁ R₁.f ⟶ R₂.X₂ := sq.desc R₂.f α.τ₂ α.comm₁₂
  have ham : a ≫ m = R₂.f := sq.inl_desc _ _ _; have hbm : b ≫ m = α.τ₂ := sq.inr_desc _ _ _
  have hmv₂ : m ≫ β.τ₂ = v₁' ≫ R₃.f := sq.hom_ext
    (by rw [← Category.assoc, ham, ← β.comm₁₂, ← Category.assoc, hav₁'])
    (by rw [← Category.assoc, hbm, h₂, ← Category.assoc, hbv₁', zero_comp])
  have hpb : IsPullback m v₁' β.τ₂ R₃.f := E.isPullback_of_conflation_of_isIso₁
    ({ τ₁ := 𝟙 R₁.X₂, τ₂ := m, τ₃ := R₃.f, comm₁₂ := by simpa using hbm.symm
       comm₂₃ := hmv₂ } : ShortComplex.mk b v₁' hbv₁' ⟶ ShortComplex.mk α.τ₂ β.τ₂ h₂) hC₁' hc₂
  have hmzero : m ≫ (β.τ₂ ≫ R₃.g) = 0 := by
    rw [← Category.assoc, hmv₂, Category.assoc, R₃.zero, comp_zero]
  have hPm : E.Conflation (ShortComplex.mk m (β.τ₂ ≫ R₃.g) hmzero) :=
    E.conflation_comp_of_isPullback hr₃ hc₂ hpb
  have hpR₁' := E.isKernelCokernelPair _ hR₁'; have := (E.isKernelCokernelPair _ hr₁).epi_g
  let u₃' : R₁.X₃ ⟶ R₂.X₃ := hpR₁'.desc (m ≫ R₂.g) (by rw [← Category.assoc, ham, R₂.zero])
  have hg₁'u₃' : g₁' ≫ u₃' = m ≫ R₂.g := hpR₁'.g_desc _ _
  have hu : u₃' = α.τ₃ := (cancel_epi R₁.g).mp
    (by rw [← hbg₁', Category.assoc, hg₁'u₃', ← Category.assoc, hbm, α.comm₂₃, hbg₁'])
  have hcomm₁₂ : g₁' ≫ α.τ₃ = m ≫ R₂.g := hu ▸ hg₁'u₃'
  have hpo : IsPushout m g₁' R₂.g α.τ₃ := E.isPushout_of_conflation_of_isIso₃
    ({ τ₁ := g₁', τ₂ := R₂.g, τ₃ := 𝟙 R₃.X₃, comm₁₂ := hcomm₁₂
       comm₂₃ := by dsimp; rw [Category.comp_id, ← β.comm₂₃] } :
      ShortComplex.mk m (β.τ₂ ≫ R₃.g) hmzero ⟶ ShortComplex.mk α.τ₃ β.τ₃ h₃) hPm hc₃
  exact E.conflation_of_iso (S := ShortComplex.mk (a ≫ m) R₂.g _)
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp [ham]) (by simp))
    (E.conflation_comp_of_isPushout hR₁' hPm hpo)
end NineLemma

section FiveLemma
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

private lemma exists_cycle_desc (E : ExactStructure C) {A₁ A₂ A₃ B₁ B₂ B₃ Z₁ Z₂ Z'₁ Z'₂ : C}
    {d₁ : A₁ ⟶ A₂} {d₂ : A₂ ⟶ A₃} {d'₁ : B₁ ⟶ B₂} {d'₂ : B₂ ⟶ B₃}
    {α₁ : A₁ ⟶ B₁} {α₂ : A₂ ⟶ B₂} {α₃ : A₃ ⟶ B₃}
    (hcomm₁ : d₁ ≫ α₂ = α₁ ≫ d'₁) (hcomm₂ : d₂ ≫ α₃ = α₂ ≫ d'₂)
    {p₁ : A₁ ⟶ Z₁} {i₁ : Z₁ ⟶ A₂} {p₂ : A₂ ⟶ Z₂} {i₂ : Z₂ ⟶ A₃} {hz₁ : i₁ ≫ p₂ = 0}
    (hp₁ : Epi p₁) (hc₁ : E.Conflation (ShortComplex.mk i₁ p₂ hz₁)) (hd₁ : p₁ ≫ i₁ = d₁)
    (hd₂ : p₂ ≫ i₂ = d₂) {p'₁ : B₁ ⟶ Z'₁} {i'₁ : Z'₁ ⟶ B₂} {p'₂ : B₂ ⟶ Z'₂} {i'₂ : Z'₂ ⟶ B₃}
    (hz'₁ : i'₁ ≫ p'₂ = 0) (hd'₁ : p'₁ ≫ i'₁ = d'₁) (hd'₂ : p'₂ ≫ i'₂ = d'₂) :
    ∃ γ₂ : Z₂ ⟶ Z'₂, p₂ ≫ γ₂ = α₂ ≫ p'₂ ∧ γ₂ ≫ i'₂ = i₂ ≫ α₃ := by
  have hpc₁ := E.isKernelCokernelPair _ hc₁; have : Epi p₂ := hpc₁.epi_g
  have hz : i₁ ≫ (α₂ ≫ p'₂) = 0 := (cancel_epi p₁).mp <| by
    rw [← Category.assoc, hd₁, comp_zero, ← Category.assoc, hcomm₁, ← hd'₁]
    simp only [Category.assoc, hz'₁, comp_zero]
  let γ₂ : Z₂ ⟶ Z'₂ := hpc₁.desc (α₂ ≫ p'₂) hz; have hp : p₂ ≫ γ₂ = α₂ ≫ p'₂ := hpc₁.g_desc _ _
  exact ⟨γ₂, hp, (cancel_epi p₂).mp
    (by rw [← Category.assoc, hp, Category.assoc, hd'₂, ← hcomm₂, ← hd₂, Category.assoc])⟩

section FiveTermChain
variable (E : ExactStructure C) {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : C}
  {d₁ : A₁ ⟶ A₂} {d₂ : A₂ ⟶ A₃} {d₃ : A₃ ⟶ A₄} {d₄ : A₄ ⟶ A₅}
  {d'₁ : B₁ ⟶ B₂} {d'₂ : B₂ ⟶ B₃} {d'₃ : B₃ ⟶ B₄} {d'₄ : B₄ ⟶ B₅}
  {α₁ : A₁ ⟶ B₁} {α₂ : A₂ ⟶ B₂} {α₃ : A₃ ⟶ B₃} {α₄ : A₄ ⟶ B₄} {α₅ : A₅ ⟶ B₅}
  (hcomm₁ : d₁ ≫ α₂ = α₁ ≫ d'₁) (hcomm₂ : d₂ ≫ α₃ = α₂ ≫ d'₂)
  (hcomm₃ : d₃ ≫ α₄ = α₃ ≫ d'₃) (hcomm₄ : d₄ ≫ α₅ = α₄ ≫ d'₄) {Z₁ Z₂ Z₃ Z₄ : C}
  {p₁ : A₁ ⟶ Z₁} {i₁ : Z₁ ⟶ A₂} {p₂ : A₂ ⟶ Z₂} {i₂ : Z₂ ⟶ A₃}
  {p₃ : A₃ ⟶ Z₃} {i₃ : Z₃ ⟶ A₄} {p₄ : A₄ ⟶ Z₄} {i₄ : Z₄ ⟶ A₅}
  {hz₁ : i₁ ≫ p₂ = 0} {hz₂ : i₂ ≫ p₃ = 0} {hz₃ : i₃ ≫ p₄ = 0}
  (hp₁ : E.IsDeflation p₁) (hc₁ : E.Conflation (ShortComplex.mk i₁ p₂ hz₁))
  (hc₂ : E.Conflation (ShortComplex.mk i₂ p₃ hz₂))
  (hc₃ : E.Conflation (ShortComplex.mk i₃ p₄ hz₃)) (hi₄ : E.IsInflation i₄)
  (hd₁ : p₁ ≫ i₁ = d₁) (hd₂ : p₂ ≫ i₂ = d₂) (hd₃ : p₃ ≫ i₃ = d₃) (hd₄ : p₄ ≫ i₄ = d₄)
  {Z'₁ Z'₂ Z'₃ Z'₄ : C} {p'₁ : B₁ ⟶ Z'₁} {i'₁ : Z'₁ ⟶ B₂} {p'₂ : B₂ ⟶ Z'₂} {i'₂ : Z'₂ ⟶ B₃}
  {p'₃ : B₃ ⟶ Z'₃} {i'₃ : Z'₃ ⟶ B₄} {p'₄ : B₄ ⟶ Z'₄} {i'₄ : Z'₄ ⟶ B₅}
  {hz'₁ : i'₁ ≫ p'₂ = 0} {hz'₂ : i'₂ ≫ p'₃ = 0} {hz'₃ : i'₃ ≫ p'₄ = 0}
  (hp'₁ : E.IsDeflation p'₁) (hc'₁ : E.Conflation (ShortComplex.mk i'₁ p'₂ hz'₁))
  (hc'₂ : E.Conflation (ShortComplex.mk i'₂ p'₃ hz'₂))
  (hc'₃ : E.Conflation (ShortComplex.mk i'₃ p'₄ hz'₃)) (hi'₄ : E.IsInflation i'₄)
  (hd'₁ : p'₁ ≫ i'₁ = d'₁) (hd'₂ : p'₂ ≫ i'₂ = d'₂) (hd'₃ : p'₃ ≫ i'₃ = d'₃)
  (hd'₄ : p'₄ ≫ i'₄ = d'₄)
include hcomm₁ hcomm₂ hcomm₃ hcomm₄ hp₁ hc₁ hc₂ hc₃ hi₄ hd₁ hd₂ hd₃ hd₄
  hp'₁ hc'₁ hc'₂ hc'₃ hi'₄ hd'₁ hd'₂ hd'₃ hd'₄

/-- Monomorphism four lemma for conflation-glued five-term chains in an exact category `(C, E)`:
if `α₁` is an `E`-deflation and `α₂, α₄` are monomorphisms, then `α₃` is a monomorphism. -/
theorem mono_of_four_lemma (hα₁ : E.IsDeflation α₁) [Mono α₂] [Mono α₄] : Mono α₃ := by
  have : Epi p₁ := hp₁.epi; have hpc₁ := E.isKernelCokernelPair _ hc₁
  have hpc₂ := E.isKernelCokernelPair _ hc₂; have hpc₃ := E.isKernelCokernelPair _ hc₃
  have hpc'₁ := E.isKernelCokernelPair _ hc'₁; have hpc'₂ := E.isKernelCokernelPair _ hc'₂
  have hpc'₃ := E.isKernelCokernelPair _ hc'₃; have : Epi p₄ := hpc₃.epi_g
  have : Mono i₃ := hpc₃.mono_f; have : Mono i₄ := hi₄.mono; have : Mono i'₂ := hpc'₂.mono_f
  have : Mono i'₃ := hpc'₃.mono_f; have : Mono i'₄ := hi'₄.mono
  obtain ⟨γ₂, hp₂γ₂, hi₂γ₂⟩ :=
    exists_cycle_desc E hcomm₁ hcomm₂ hp₁.epi hc₁ hd₁ hd₂ hz'₁ hd'₁ hd'₂
  obtain ⟨γ₃, hp₃γ₃, hi₃γ₃⟩ :=
    exists_cycle_desc E hcomm₂ hcomm₃ hpc₁.epi_g hc₂ hd₂ hd₃ hz'₂ hd'₂ hd'₃
  obtain ⟨γ₄, _, _⟩ :=
    exists_cycle_desc E hcomm₃ hcomm₄ hpc₂.epi_g hc₃ hd₃ hd₄ hz'₃ hd'₃ hd'₄
  have hmono_γ₃ : Mono γ₃ := ⟨fun x y hxy ↦ (cancel_mono i₃).mp <| (cancel_mono α₄).mp <| by
    rw [Category.assoc, Category.assoc, ← hi₃γ₃, ← Category.assoc, hxy, Category.assoc]⟩
  have hmono_γ₂ : Mono γ₂ := ⟨fun x y hxy ↦ by
    set u := x - y; have hu : u ≫ γ₂ = 0 := by rw [Preadditive.sub_comp, hxy, sub_self]
    have : HasPullback p₂ u := E.hasPullbacks_deflations.hasPullback u (E.isDeflation_g hc₁)
    have sq₁ := IsPullback.of_hasPullback p₂ u
    set a₂ := pullback.fst p₂ u; set q₁ := pullback.snd p₂ u
    have hq₁ : E.IsDeflation q₁ :=
      E.isStableUnderBaseChange_deflations.of_isPullback sq₁ (E.isDeflation_g hc₁)
    have : Epi q₁ := hq₁.epi; have ha₂p'₂ : (a₂ ≫ α₂) ≫ p'₂ = 0 := by
      rw [Category.assoc, ← hp₂γ₂, ← Category.assoc, sq₁.w, Category.assoc, hu, comp_zero]
    let z'₁ : pullback p₂ u ⟶ Z'₁ := hpc'₁.lift (a₂ ≫ α₂) ha₂p'₂
    have hdef₁ : E.IsDeflation (α₁ ≫ p'₁) := E.isDeflation_comp _ _ hα₁ hp'₁
    have : HasPullback (α₁ ≫ p'₁) z'₁ := E.hasPullbacks_deflations.hasPullback z'₁ hdef₁
    have sq₂ := IsPullback.of_hasPullback (α₁ ≫ p'₁) z'₁
    set a₁ := pullback.fst (α₁ ≫ p'₁) z'₁; set q₂ := pullback.snd (α₁ ≫ p'₁) z'₁
    have hq₂ : E.IsDeflation q₂ := E.isStableUnderBaseChange_deflations.of_isPullback sq₂ hdef₁
    have : Epi q₂ := hq₂.epi; have hqa : q₂ ≫ a₂ = a₁ ≫ d₁ := (cancel_mono α₂).mp <| by
      rw [Category.assoc, ← hpc'₁.lift_f (a₂ ≫ α₂) ha₂p'₂, ← Category.assoc, ← sq₂.w,
        Category.assoc, Category.assoc, hd'₁, ← hcomm₁, ← Category.assoc]
    have hqu0 : (q₂ ≫ q₁) ≫ u = 0 := by
      rw [Category.assoc, ← sq₁.w, ← Category.assoc, hqa, ← hd₁,
        Category.assoc, Category.assoc, hz₁, comp_zero, comp_zero]
    exact sub_eq_zero.mp ((cancel_epi q₁).mp ((cancel_epi q₂).mp
      (by rw [comp_zero, comp_zero, ← Category.assoc]; exact hqu0)))⟩
  refine ⟨fun x y hxy ↦ ?_⟩; set h := x - y
  have hh : h ≫ α₃ = 0 := by rw [Preadditive.sub_comp, hxy, sub_self]
  have hp₃0 : h ≫ p₃ = 0 := (cancel_mono γ₃).mp
    (by rw [zero_comp, Category.assoc, hp₃γ₃, ← Category.assoc, hh, zero_comp])
  let k := hpc₂.lift h hp₃0; have hk : k ≫ i₂ = h := hpc₂.lift_f h hp₃0
  have hk0 : k = 0 := (cancel_mono γ₂).mp <| by
    simpa using (cancel_mono i'₂).mp (by rw [zero_comp, Category.assoc, hi₂γ₂,
      ← Category.assoc, hk, hh])
  exact sub_eq_zero.mp (by rw [← hk, hk0, zero_comp] : h = 0)

/-- Epimorphism four lemma for conflation-glued five-term chains in an exact category `(C, E)`:
if `α₅` is an `E`-inflation and `α₂, α₄` are epimorphisms, then `α₃` is an epimorphism. -/
theorem epi_of_four_lemma (hα₅ : E.IsInflation α₅) [Epi α₂] [Epi α₄] : Epi α₃ := by
  have : Mono α₃.op := mono_of_four_lemma E.op
    (d₁ := d'₄.op) (d₂ := d'₃.op) (d₃ := d'₂.op) (d₄ := d'₁.op)
    (d'₁ := d₄.op) (d'₂ := d₃.op) (d'₃ := d₂.op) (d'₄ := d₁.op)
    (α₁ := α₅.op) (α₂ := α₄.op) (α₃ := α₃.op) (α₄ := α₂.op) (α₅ := α₁.op)
    (by rw [← op_comp, ← op_comp, hcomm₄]) (by rw [← op_comp, ← op_comp, hcomm₃])
    (by rw [← op_comp, ← op_comp, hcomm₂]) (by rw [← op_comp, ← op_comp, hcomm₁])
    (p₁ := i'₄.op) (i₁ := p'₄.op) (p₂ := i'₃.op) (i₂ := p'₃.op)
    (p₃ := i'₂.op) (i₃ := p'₂.op) (p₄ := i'₁.op) (i₄ := p'₁.op)
    (hz₁ := by rw [← op_comp, hz'₃, op_zero]) (hz₂ := by rw [← op_comp, hz'₂, op_zero])
    (hz₃ := by rw [← op_comp, hz'₁, op_zero])
    ((E.op_isDeflation_iff _).mpr hi'₄) ((E.op_conflation_op_iff _).mpr hc'₃)
    ((E.op_conflation_op_iff _).mpr hc'₂) ((E.op_conflation_op_iff _).mpr hc'₁)
    ((E.op_isInflation_iff _).mpr hp'₁) (by rw [← op_comp, hd'₄]) (by rw [← op_comp, hd'₃])
    (by rw [← op_comp, hd'₂]) (by rw [← op_comp, hd'₁])
    (p'₁ := i₄.op) (i'₁ := p₄.op) (p'₂ := i₃.op) (i'₂ := p₃.op)
    (p'₃ := i₂.op) (i'₃ := p₂.op) (p'₄ := i₁.op) (i'₄ := p₁.op)
    (hz'₁ := by rw [← op_comp, hz₃, op_zero]) (hz'₂ := by rw [← op_comp, hz₂, op_zero])
    (hz'₃ := by rw [← op_comp, hz₁, op_zero])
    ((E.op_isDeflation_iff _).mpr hi₄) ((E.op_conflation_op_iff _).mpr hc₃)
    ((E.op_conflation_op_iff _).mpr hc₂) ((E.op_conflation_op_iff _).mpr hc₁)
    ((E.op_isInflation_iff _).mpr hp₁) (by rw [← op_comp, hd₄]) (by rw [← op_comp, hd₃])
    (by rw [← op_comp, hd₂]) (by rw [← op_comp, hd₁]) ((E.op_isDeflation_iff _).mpr hα₅)
  exact ⟨fun x y hxy ↦
    Quiver.Hom.op_inj ((cancel_mono α₃.op).mp (by rw [← op_comp, ← op_comp, hxy]))⟩

/-- Intrinsic five lemma for conflation-glued five-term chains in an exact category `(C, E)`:
if `α₁` is an epimorphism, `α₅` is a monomorphism, and `α₂, α₄` are isomorphisms, then `α₃` is
an isomorphism. -/
theorem isIso_of_five_lemma [Epi α₁] [Mono α₅] [IsIso α₂] [IsIso α₄] : IsIso α₃ := by
  have : Epi p'₁ := hp'₁.epi; have : Mono i₄ := hi₄.mono; have : Mono i'₄ := hi'₄.mono
  have hpc₁ := E.isKernelCokernelPair _ hc₁; have hpc₂ := E.isKernelCokernelPair _ hc₂
  have hpc₃ := E.isKernelCokernelPair _ hc₃; have hpc'₁ := E.isKernelCokernelPair _ hc'₁
  have hpc'₃ := E.isKernelCokernelPair _ hc'₃; have : Epi p₂ := hpc₁.epi_g
  have : Epi p'₂ := hpc'₁.epi_g; have : Mono i₃ := hpc₃.mono_f; have : Mono i'₃ := hpc'₃.mono_f
  obtain ⟨γ₂, hp₂γ₂, hi₂γ₂⟩ :=
    exists_cycle_desc E hcomm₁ hcomm₂ hp₁.epi hc₁ hd₁ hd₂ hz'₁ hd'₁ hd'₂
  obtain ⟨γ₃, hp₃γ₃, hi₃γ₃⟩ :=
    exists_cycle_desc E hcomm₂ hcomm₃ hpc₁.epi_g hc₂ hd₂ hd₃ hz'₂ hd'₂ hd'₃
  obtain ⟨γ₄, _, _⟩ :=
    exists_cycle_desc E hcomm₃ hcomm₄ hpc₂.epi_g hc₃ hd₃ hd₄ hz'₃ hd'₃ hd'₄
  have hz_δ₂ : i'₁ ≫ (inv α₂ ≫ p₂) = 0 := (cancel_epi p'₁).mp <| (cancel_epi α₁).mp <| by
    have hα₁d'₁ : α₁ ≫ d'₁ ≫ inv α₂ = d₁ := by
      rw [← Category.assoc, ← hcomm₁, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [comp_zero, comp_zero, ← Category.assoc p'₁, hd'₁, ← Category.assoc d'₁,
      ← Category.assoc α₁, hα₁d'₁, ← hd₁, Category.assoc, hz₁, comp_zero]
  let δ₂ : Z'₂ ⟶ Z₂ := hpc'₁.desc (inv α₂ ≫ p₂) hz_δ₂
  have hp'₂δ₂ : p'₂ ≫ δ₂ = inv α₂ ≫ p₂ := hpc'₁.g_desc _ _; have hiso_γ₂ : IsIso γ₂ := ⟨⟨δ₂,
    (cancel_epi p₂).mp (by rw [← Category.assoc, hp₂γ₂, Category.assoc, hp'₂δ₂,
      IsIso.hom_inv_id_assoc, Category.comp_id]),
    (cancel_epi p'₂).mp (by rw [← Category.assoc, hp'₂δ₂, Category.assoc, hp₂γ₂,
      IsIso.inv_hom_id_assoc, Category.comp_id])⟩⟩
  have hz_δ₃ : (i'₃ ≫ inv α₄) ≫ p₄ = 0 := (cancel_mono i₄).mp <| (cancel_mono α₅).mp <| by
    calc (((i'₃ ≫ inv α₄) ≫ p₄) ≫ i₄) ≫ α₅
        = i'₃ ≫ inv α₄ ≫ (p₄ ≫ i₄) ≫ α₅ := by simp [Category.assoc]
      _ = i'₃ ≫ d'₄ := by rw [hd₄, hcomm₄, IsIso.inv_hom_id_assoc]
      _ = (i'₃ ≫ p'₄) ≫ i'₄ := by rw [← hd'₄, Category.assoc]
      _ = (0 ≫ i₄) ≫ α₅ := by rw [hz'₃, zero_comp, zero_comp, zero_comp]
  let δ₃ : Z'₃ ⟶ Z₃ := hpc₃.lift (i'₃ ≫ inv α₄) hz_δ₃
  have hδ₃i₃ : δ₃ ≫ i₃ = i'₃ ≫ inv α₄ := hpc₃.lift_f _ _; have hiso_γ₃ : IsIso γ₃ := ⟨⟨δ₃,
    (cancel_mono i₃).mp (by rw [Category.assoc, hδ₃i₃, ← Category.assoc, hi₃γ₃,
      Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]),
    (cancel_mono i'₃).mp (by rw [Category.assoc, hi₃γ₃, ← Category.assoc, hδ₃i₃,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp])⟩⟩
  exact E.isIso₂_of_conflation_of_isIso₁₃
    ({ τ₁ := γ₂, τ₂ := α₃, τ₃ := γ₃, comm₁₂ := hi₂γ₂, comm₂₃ := hp₃γ₃.symm } :
      ShortComplex.mk i₂ p₃ hz₂ ⟶ ShortComplex.mk i'₂ p'₃ hz'₂) hc₂ hc'₂
end FiveTermChain
end FiveLemma

section SnakeKernelCokernelHelper
variable {C : Type u} [Category.{v} C] [Preadditive C]

private lemma isIso₁_of_isKernelCokernelPair {S T : ShortComplex C} (φ : S ⟶ T)
    (hS : IsKernelCokernelPair S) (hT : IsKernelCokernelPair T) [IsIso φ.τ₂] [IsIso φ.τ₃] :
    IsIso φ.τ₁ := by
  have : Mono S.f := hS.mono_f; have : Mono T.f := hT.mono_f
  have hz : (T.f ≫ inv φ.τ₂) ≫ S.g = 0 := by
    have hg : inv φ.τ₂ ≫ S.g = T.g ≫ inv φ.τ₃ := by
      rw [← cancel_epi φ.τ₂, IsIso.hom_inv_id_assoc, ← cancel_mono φ.τ₃,
        Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, φ.comm₂₃]
    rw [Category.assoc, hg, ← Category.assoc, T.zero, zero_comp]
  let ψ : T.X₁ ⟶ S.X₁ := hS.lift (T.f ≫ inv φ.τ₂) hz; have hψf := hS.lift_f (T.f ≫ inv φ.τ₂) hz
  exact ⟨⟨ψ, (cancel_mono S.f).mp (by rw [Category.assoc, hψf, ← Category.assoc, φ.comm₁₂,
    Category.assoc, IsIso.hom_inv_id, Category.comp_id, Category.id_comp]),
    (cancel_mono T.f).mp (by rw [Category.assoc, φ.comm₁₂, ← Category.assoc, hψf, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, Category.id_comp])⟩⟩

private lemma isIso₃_of_isKernelCokernelPair {S T : ShortComplex C} (φ : S ⟶ T)
    (hS : IsKernelCokernelPair S) (hT : IsKernelCokernelPair T) [IsIso φ.τ₁] [IsIso φ.τ₂] :
    IsIso φ.τ₃ := by
  have : IsIso (ShortComplex.opMap φ).τ₂ := inferInstanceAs (IsIso φ.τ₂.op)
  have : IsIso (ShortComplex.opMap φ).τ₃ := inferInstanceAs (IsIso φ.τ₁.op)
  have hiso : IsIso (ShortComplex.opMap φ).τ₁ :=
    isIso₁_of_isKernelCokernelPair (ShortComplex.opMap φ) hT.op hS.op
  change IsIso φ.τ₃.op at hiso; exact isIso_of_op φ.τ₃

private lemma pullback_lift_zero {A B : ShortComplex C} (φ : A ⟶ B) {K₃ I₃ : C}
    {κ₃ : K₃ ⟶ A.X₃} {p₃ : A.X₃ ⟶ I₃} {m₃ : I₃ ⟶ B.X₃} (hzK₃ : κ₃ ≫ p₃ = 0)
    (hu₃ : p₃ ≫ m₃ = φ.τ₃) {P : C} {κ' : P ⟶ A.X₂} {q : P ⟶ K₃} (hw : κ' ≫ A.g = q ≫ κ₃) :
    (κ' ≫ φ.τ₂) ≫ B.g = 0 := by
  rw [Category.assoc, φ.comm₂₃, ← Category.assoc, hw, ← hu₃,
    Category.assoc, ← Category.assoc κ₃, hzK₃, zero_comp, comp_zero]
end SnakeKernelCokernelHelper

section SnakeLemma
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

private lemma ker_factor_zero (E : ExactStructure C) {X₁ X₂ Y₁ Y₂ I₁ I₂ C₂ K₁ : C}
    {f : X₁ ⟶ X₂} {u₁ : X₁ ⟶ Y₁} {u₂ : X₂ ⟶ Y₂} {g : Y₁ ⟶ Y₂} (hcomm : f ≫ u₂ = u₁ ≫ g)
    {κ₁ : K₁ ⟶ X₁} {p₁ : X₁ ⟶ I₁} {m₁ : I₁ ⟶ Y₁} {p₂ : X₂ ⟶ I₂} {m₂ : I₂ ⟶ Y₂} {π₂ : Y₂ ⟶ C₂}
    (hzK₁ : κ₁ ≫ p₁ = 0) {hzC₂ : m₂ ≫ π₂ = 0} (hcC₂ : E.Conflation (ShortComplex.mk m₂ π₂ hzC₂))
    (hu₁ : p₁ ≫ m₁ = u₁) (hu₂ : p₂ ≫ m₂ = u₂) : (κ₁ ≫ f) ≫ p₂ = 0 := by
  have : Mono m₂ := (E.isKernelCokernelPair _ hcC₂).mono_f
  exact (cancel_mono m₂).mp (by rw [zero_comp, Category.assoc, Category.assoc, hu₂, hcomm,
    ← hu₁, ← Category.assoc, ← Category.assoc, hzK₁, zero_comp, zero_comp])

private lemma coker_factor_zero (E : ExactStructure C) {X₁ X₂ Y₁ Y₂ K₁ I₁ I₂ C₂ : C}
    {f : X₁ ⟶ X₂} {u₁ : X₁ ⟶ Y₁} {u₂ : X₂ ⟶ Y₂} {g : Y₁ ⟶ Y₂} (hcomm : f ≫ u₂ = u₁ ≫ g)
    {κ₁ : K₁ ⟶ X₁} {p₁ : X₁ ⟶ I₁} {m₁ : I₁ ⟶ Y₁} {p₂ : X₂ ⟶ I₂} {m₂ : I₂ ⟶ Y₂} {π₂ : Y₂ ⟶ C₂}
    {hzK₁ : κ₁ ≫ p₁ = 0} (hzC₂ : m₂ ≫ π₂ = 0) (hcK₁ : E.Conflation (ShortComplex.mk κ₁ p₁ hzK₁))
    (hu₁ : p₁ ≫ m₁ = u₁) (hu₂ : p₂ ≫ m₂ = u₂) : m₁ ≫ (g ≫ π₂) = 0 := by
  have : Epi p₁ := (E.isKernelCokernelPair _ hcK₁).epi_g
  exact (cancel_epi p₁).mp (by rw [comp_zero, ← Category.assoc, ← Category.assoc, hu₁, ← hcomm,
    ← hu₂, Category.assoc, Category.assoc, hzC₂, comp_zero, comp_zero])

section KerMap₁
variable (E : ExactStructure C) {A B : ShortComplex C} (φ : A ⟶ B) {K₁ I₁ K₂ I₂ C₂ : C}
  {κ₁ : K₁ ⟶ A.X₁} {p₁ : A.X₁ ⟶ I₁} {m₁ : I₁ ⟶ B.X₁} {κ₂ : K₂ ⟶ A.X₂} {p₂ : A.X₂ ⟶ I₂}
  {m₂ : I₂ ⟶ B.X₂} {π₂ : B.X₂ ⟶ C₂} (hzK₁ : κ₁ ≫ p₁ = 0) {hzK₂ : κ₂ ≫ p₂ = 0} {hzC₂ : m₂ ≫ π₂ = 0}
  (hcK₂ : E.Conflation (ShortComplex.mk κ₂ p₂ hzK₂))
  (hcC₂ : E.Conflation (ShortComplex.mk m₂ π₂ hzC₂))
  (hu₁ : p₁ ≫ m₁ = φ.τ₁) (hu₂ : p₂ ≫ m₂ = φ.τ₂)
include hzK₁ hcK₂ hcC₂ hu₁ hu₂
/-- The induced morphism `f_K : K₁ ⟶ K₂` on kernels in a snake presentation of `φ : A ⟶ B`. -/
noncomputable def snakeKerMap₁ : K₁ ⟶ K₂ :=
  (E.isKernelCokernelPair _ hcK₂).lift (κ₁ ≫ A.f)
    (ker_factor_zero E φ.comm₁₂.symm hzK₁ hcC₂ hu₁ hu₂)

/-- Explicit kernel-lift formula for `snakeKerMap₁`. -/
theorem snakeKerMap₁_def (h : (κ₁ ≫ A.f) ≫ p₂ = 0) : snakeKerMap₁ E φ hzK₁ hcK₂ hcC₂ hu₁ hu₂ =
    (E.isKernelCokernelPair _ hcK₂).lift (κ₁ ≫ A.f) h := by rfl

/-- Composing `snakeKerMap₁` with `κ₂` equals `κ₁ ≫ A.f`. -/
@[reassoc (attr := simp)]
theorem snakeKerMap₁_comp : snakeKerMap₁ E φ hzK₁ hcK₂ hcC₂ hu₁ hu₂ ≫ κ₂ = κ₁ ≫ A.f :=
  (E.isKernelCokernelPair _ hcK₂).lift_f _ _

/-- Uniqueness of `snakeKerMap₁` as the morphism `K₁ ⟶ K₂` intertwining `κ₁, κ₂` with `A.f`. -/
theorem eq_snakeKerMap₁ (l : K₁ ⟶ K₂) (hl : l ≫ κ₂ = κ₁ ≫ A.f) :
    l = snakeKerMap₁ E φ hzK₁ hcK₂ hcC₂ hu₁ hu₂ :=
  (E.isKernelCokernelPair _ hcK₂).eq_lift _ _ l hl

/-- When `A` and `(κ₁, p₁)` are `E`-conflations, `snakeKerMap₁` is a monomorphism. -/
theorem mono_snakeKerMap₁ (hA : E.Conflation A)
    (hcK₁ : E.Conflation (ShortComplex.mk κ₁ p₁ hzK₁)) :
    Mono (snakeKerMap₁ E φ hzK₁ hcK₂ hcC₂ hu₁ hu₂) := by
  have : Mono κ₁ := (E.isKernelCokernelPair _ hcK₁).mono_f
  have : Mono A.f := (E.isKernelCokernelPair A hA).mono_f
  have : Mono (snakeKerMap₁ E φ hzK₁ hcK₂ hcC₂ hu₁ hu₂ ≫ κ₂) := by
    rw [snakeKerMap₁_comp]; exact mono_comp _ _
  exact mono_of_mono _ κ₂
end KerMap₁

section KerMap₂
variable (E : ExactStructure C) {A B : ShortComplex C} (φ : A ⟶ B) {K₂ I₂ K₃ I₃ C₃ : C}
  {κ₂ : K₂ ⟶ A.X₂} {p₂ : A.X₂ ⟶ I₂} {m₂ : I₂ ⟶ B.X₂} {κ₃ : K₃ ⟶ A.X₃} {p₃ : A.X₃ ⟶ I₃}
  {m₃ : I₃ ⟶ B.X₃} {π₃ : B.X₃ ⟶ C₃} (hzK₂ : κ₂ ≫ p₂ = 0) {hzK₃ : κ₃ ≫ p₃ = 0} {hzC₃ : m₃ ≫ π₃ = 0}
  (hcK₃ : E.Conflation (ShortComplex.mk κ₃ p₃ hzK₃))
  (hcC₃ : E.Conflation (ShortComplex.mk m₃ π₃ hzC₃))
  (hu₂ : p₂ ≫ m₂ = φ.τ₂) (hu₃ : p₃ ≫ m₃ = φ.τ₃)
include hzK₂ hcK₃ hcC₃ hu₂ hu₃
/-- The induced morphism `g_K : K₂ ⟶ K₃` on kernels in a snake presentation of `φ : A ⟶ B`. -/
noncomputable def snakeKerMap₂ : K₂ ⟶ K₃ :=
  (E.isKernelCokernelPair _ hcK₃).lift (κ₂ ≫ A.g)
    (ker_factor_zero E φ.comm₂₃.symm hzK₂ hcC₃ hu₂ hu₃)

/-- Explicit kernel-lift formula for `snakeKerMap₂`. -/
theorem snakeKerMap₂_def (h : (κ₂ ≫ A.g) ≫ p₃ = 0) : snakeKerMap₂ E φ hzK₂ hcK₃ hcC₃ hu₂ hu₃ =
    (E.isKernelCokernelPair _ hcK₃).lift (κ₂ ≫ A.g) h := by rfl

/-- Composing `snakeKerMap₂` with `κ₃` equals `κ₂ ≫ A.g`. -/
@[reassoc (attr := simp)]
theorem snakeKerMap₂_comp : snakeKerMap₂ E φ hzK₂ hcK₃ hcC₃ hu₂ hu₃ ≫ κ₃ = κ₂ ≫ A.g :=
  (E.isKernelCokernelPair _ hcK₃).lift_f _ _

/-- Uniqueness of `snakeKerMap₂` as the morphism `K₂ ⟶ K₃` intertwining `κ₂, κ₃` with `A.g`. -/
theorem eq_snakeKerMap₂ (l : K₂ ⟶ K₃) (hl : l ≫ κ₃ = κ₂ ≫ A.g) :
    l = snakeKerMap₂ E φ hzK₂ hcK₃ hcC₃ hu₂ hu₃ :=
  (E.isKernelCokernelPair _ hcK₃).eq_lift _ _ l hl
end KerMap₂

section CokerMap₁
variable (E : ExactStructure C) {A B : ShortComplex C} (φ : A ⟶ B) {K₁ I₁ C₁ I₂ C₂ : C}
  {κ₁ : K₁ ⟶ A.X₁} {p₁ : A.X₁ ⟶ I₁} {m₁ : I₁ ⟶ B.X₁} {π₁ : B.X₁ ⟶ C₁} {p₂ : A.X₂ ⟶ I₂}
  {m₂ : I₂ ⟶ B.X₂} {π₂ : B.X₂ ⟶ C₂} {hzK₁ : κ₁ ≫ p₁ = 0} {hzC₁ : m₁ ≫ π₁ = 0} (hzC₂ : m₂ ≫ π₂ = 0)
  (hcK₁ : E.Conflation (ShortComplex.mk κ₁ p₁ hzK₁))
  (hcC₁ : E.Conflation (ShortComplex.mk m₁ π₁ hzC₁))
  (hu₁ : p₁ ≫ m₁ = φ.τ₁) (hu₂ : p₂ ≫ m₂ = φ.τ₂)
include hzC₂ hcK₁ hcC₁ hu₁ hu₂
/-- The induced morphism `f_C : C₁ ⟶ C₂` on cokernels in a snake presentation of `φ : A ⟶ B`. -/
noncomputable def snakeCokerMap₁ : C₁ ⟶ C₂ :=
  (E.isKernelCokernelPair _ hcC₁).desc (B.f ≫ π₂)
    (coker_factor_zero E φ.comm₁₂.symm hzC₂ hcK₁ hu₁ hu₂)

/-- Explicit cokernel-descend formula for `snakeCokerMap₁`. -/
theorem snakeCokerMap₁_def (h : m₁ ≫ (B.f ≫ π₂) = 0) :
    snakeCokerMap₁ E φ hzC₂ hcK₁ hcC₁ hu₁ hu₂ =
    (E.isKernelCokernelPair _ hcC₁).desc (B.f ≫ π₂) h := by rfl

/-- Precomposing `snakeCokerMap₁` with `π₁` equals `B.f ≫ π₂`. -/
@[reassoc (attr := simp)]
theorem comp_snakeCokerMap₁ : π₁ ≫ snakeCokerMap₁ E φ hzC₂ hcK₁ hcC₁ hu₁ hu₂ = B.f ≫ π₂ :=
  (E.isKernelCokernelPair _ hcC₁).g_desc _ _

/-- Uniqueness of `snakeCokerMap₁` as the morphism `C₁ ⟶ C₂` intertwining `π₁, π₂` with `B.f`. -/
theorem eq_snakeCokerMap₁ (l : C₁ ⟶ C₂) (hl : π₁ ≫ l = B.f ≫ π₂) :
    l = snakeCokerMap₁ E φ hzC₂ hcK₁ hcC₁ hu₁ hu₂ :=
  (E.isKernelCokernelPair _ hcC₁).eq_desc _ _ l hl
end CokerMap₁

section CokerMap₂
variable (E : ExactStructure C) {A B : ShortComplex C} (φ : A ⟶ B) {K₂ I₂ C₂ I₃ C₃ : C}
  {κ₂ : K₂ ⟶ A.X₂} {p₂ : A.X₂ ⟶ I₂} {m₂ : I₂ ⟶ B.X₂} {π₂ : B.X₂ ⟶ C₂} {p₃ : A.X₃ ⟶ I₃}
  {m₃ : I₃ ⟶ B.X₃} {π₃ : B.X₃ ⟶ C₃} {hzK₂ : κ₂ ≫ p₂ = 0} {hzC₂ : m₂ ≫ π₂ = 0} (hzC₃ : m₃ ≫ π₃ = 0)
  (hcK₂ : E.Conflation (ShortComplex.mk κ₂ p₂ hzK₂))
  (hcC₂ : E.Conflation (ShortComplex.mk m₂ π₂ hzC₂))
  (hu₂ : p₂ ≫ m₂ = φ.τ₂) (hu₃ : p₃ ≫ m₃ = φ.τ₃)
include hzC₃ hcK₂ hcC₂ hu₂ hu₃
/-- The induced morphism `g_C : C₂ ⟶ C₃` on cokernels in a snake presentation of `φ : A ⟶ B`. -/
noncomputable def snakeCokerMap₂ : C₂ ⟶ C₃ :=
  (E.isKernelCokernelPair _ hcC₂).desc (B.g ≫ π₃)
    (coker_factor_zero E φ.comm₂₃.symm hzC₃ hcK₂ hu₂ hu₃)

/-- Explicit cokernel-descend formula for `snakeCokerMap₂`. -/
theorem snakeCokerMap₂_def (h : m₂ ≫ (B.g ≫ π₃) = 0) :
    snakeCokerMap₂ E φ hzC₃ hcK₂ hcC₂ hu₂ hu₃ =
    (E.isKernelCokernelPair _ hcC₂).desc (B.g ≫ π₃) h := by rfl

/-- Precomposing `snakeCokerMap₂` with `π₂` equals `B.g ≫ π₃`. -/
@[reassoc (attr := simp)]
theorem comp_snakeCokerMap₂ : π₂ ≫ snakeCokerMap₂ E φ hzC₃ hcK₂ hcC₂ hu₂ hu₃ = B.g ≫ π₃ :=
  (E.isKernelCokernelPair _ hcC₂).g_desc _ _

/-- Uniqueness of `snakeCokerMap₂` as the morphism `C₂ ⟶ C₃` intertwining `π₂, π₃` with `B.g`. -/
theorem eq_snakeCokerMap₂ (l : C₂ ⟶ C₃) (hl : π₂ ≫ l = B.g ≫ π₃) :
    l = snakeCokerMap₂ E φ hzC₃ hcK₂ hcC₂ hu₂ hu₃ :=
  (E.isKernelCokernelPair _ hcC₂).eq_desc _ _ l hl

/-- When `B` and `(m₃, π₃)` are `E`-conflations, `snakeCokerMap₂` is an epimorphism. -/
theorem epi_snakeCokerMap₂ (hB : E.Conflation B)
    (hcC₃ : E.Conflation (ShortComplex.mk m₃ π₃ hzC₃)) :
    Epi (snakeCokerMap₂ E φ hzC₃ hcK₂ hcC₂ hu₂ hu₃) := by
  have : Epi B.g := (E.isKernelCokernelPair B hB).epi_g
  have : Epi π₃ := (E.isKernelCokernelPair _ hcC₃).epi_g
  have : Epi (π₂ ≫ snakeCokerMap₂ E φ hzC₃ hcK₂ hcC₂ hu₂ hu₃) := by
    rw [comp_snakeCokerMap₂]; exact epi_comp _ _
  exact epi_of_epi π₂ _
end CokerMap₂

section ZeroComp
variable (E : ExactStructure C) {A B : ShortComplex C} (φ : A ⟶ B)
  {K₁ I₁ C₁ K₂ I₂ C₂ K₃ I₃ C₃ : C} {κ₁ : K₁ ⟶ A.X₁} {p₁ : A.X₁ ⟶ I₁} {m₁ : I₁ ⟶ B.X₁}
  {π₁ : B.X₁ ⟶ C₁} {κ₂ : K₂ ⟶ A.X₂} {p₂ : A.X₂ ⟶ I₂} {m₂ : I₂ ⟶ B.X₂} {π₂ : B.X₂ ⟶ C₂}
  {κ₃ : K₃ ⟶ A.X₃} {p₃ : A.X₃ ⟶ I₃} {m₃ : I₃ ⟶ B.X₃} {π₃ : B.X₃ ⟶ C₃}
  {hzK₂ : κ₂ ≫ p₂ = 0} {hzC₂ : m₂ ≫ π₂ = 0} {hzK₃ : κ₃ ≫ p₃ = 0} {hzC₃ : m₃ ≫ π₃ = 0}
/-- The induced kernel maps satisfy `f_K ≫ g_K = 0`. -/
@[reassoc (attr := simp)]
theorem snakeKerMap_comp_zero (hzK₁ : κ₁ ≫ p₁ = 0)
    (hcK₂ : E.Conflation (ShortComplex.mk κ₂ p₂ hzK₂))
    (hcC₂ : E.Conflation (ShortComplex.mk m₂ π₂ hzC₂))
    (hcK₃ : E.Conflation (ShortComplex.mk κ₃ p₃ hzK₃))
    (hcC₃ : E.Conflation (ShortComplex.mk m₃ π₃ hzC₃))
    (hu₁ : p₁ ≫ m₁ = φ.τ₁) (hu₂ : p₂ ≫ m₂ = φ.τ₂) (hu₃ : p₃ ≫ m₃ = φ.τ₃) :
    snakeKerMap₁ E φ hzK₁ hcK₂ hcC₂ hu₁ hu₂ ≫ snakeKerMap₂ E φ hzK₂ hcK₃ hcC₃ hu₂ hu₃ = 0 := by
  have : Mono κ₃ := (E.isKernelCokernelPair _ hcK₃).mono_f
  exact (cancel_mono κ₃).mp (by rw [zero_comp, Category.assoc, snakeKerMap₂_comp,
    snakeKerMap₁_comp_assoc, A.zero, comp_zero])

/-- The induced cokernel maps satisfy `f_C ≫ g_C = 0`. -/
@[reassoc (attr := simp)]
theorem snakeCokerMap_comp_zero {hzK₁ : κ₁ ≫ p₁ = 0} {hzC₁ : m₁ ≫ π₁ = 0}
    (hzC₃ : m₃ ≫ π₃ = 0) (hcK₁ : E.Conflation (ShortComplex.mk κ₁ p₁ hzK₁))
    (hcC₁ : E.Conflation (ShortComplex.mk m₁ π₁ hzC₁))
    (hcK₂ : E.Conflation (ShortComplex.mk κ₂ p₂ hzK₂))
    (hcC₂ : E.Conflation (ShortComplex.mk m₂ π₂ hzC₂))
    (hu₁ : p₁ ≫ m₁ = φ.τ₁) (hu₂ : p₂ ≫ m₂ = φ.τ₂) (hu₃ : p₃ ≫ m₃ = φ.τ₃) :
    snakeCokerMap₁ E φ hzC₂ hcK₁ hcC₁ hu₁ hu₂ ≫ snakeCokerMap₂ E φ hzC₃ hcK₂ hcC₂ hu₂ hu₃ =
      0 := by
  have : Epi π₁ := (E.isKernelCokernelPair _ hcC₁).epi_g
  exact (cancel_epi π₁).mp (by rw [comp_zero, comp_snakeCokerMap₁_assoc, comp_snakeCokerMap₂,
    ← Category.assoc, B.zero, zero_comp])
end ZeroComp

private lemma exists_snake_pullback_test (E : ExactStructure C) {A B : ShortComplex C} (φ : A ⟶ B)
    (hA : E.Conflation A) (hB : E.Conflation B) {K₃ I₃ : C} {κ₃ : K₃ ⟶ A.X₃} {p₃ : A.X₃ ⟶ I₃}
    {m₃ : I₃ ⟶ B.X₃} (hzK₃ : κ₃ ≫ p₃ = 0) (hu₃ : p₃ ≫ m₃ = φ.τ₃) :
    ∃ (P : C) (q : P ⟶ K₃) (a₂ : P ⟶ A.X₂) (b : P ⟶ B.X₁),
      Epi q ∧ a₂ ≫ A.g = q ≫ κ₃ ∧ a₂ ≫ φ.τ₂ = b ≫ B.f := by
  have : HasPullback A.g κ₃ := E.hasPullbacks_deflations.hasPullback κ₃ (E.isDeflation_g hA)
  let sq := IsPullback.of_hasPullback A.g κ₃; have hBpair := E.isKernelCokernelPair B hB
  have hdef : E.IsDeflation (pullback.snd A.g κ₃) :=
    E.isStableUnderBaseChange_deflations.of_isPullback sq (E.isDeflation_g hA)
  let b := hBpair.lift (pullback.fst A.g κ₃ ≫ φ.τ₂) (pullback_lift_zero φ hzK₃ hu₃ sq.w)
  exact ⟨pullback A.g κ₃, pullback.snd A.g κ₃, pullback.fst A.g κ₃, b,
    hdef.epi, sq.w, (hBpair.lift_f _ _).symm⟩

section Connecting
variable (E : ExactStructure C) {A B : ShortComplex C} (φ : A ⟶ B)
  (hA : E.Conflation A) (hB : E.Conflation B)
  {I₁ C₁ K₃ I₃ : C} {p₁ : A.X₁ ⟶ I₁} {m₁ : I₁ ⟶ B.X₁} {π₁ : B.X₁ ⟶ C₁}
  {hzC₁ : m₁ ≫ π₁ = 0} (hcC₁ : E.Conflation (ShortComplex.mk m₁ π₁ hzC₁))
  {κ₃ : K₃ ⟶ A.X₃} {p₃ : A.X₃ ⟶ I₃} {m₃ : I₃ ⟶ B.X₃}
  {hzK₃ : κ₃ ≫ p₃ = 0} (hcK₃ : E.Conflation (ShortComplex.mk κ₃ p₃ hzK₃))
  (hu₁ : p₁ ≫ m₁ = φ.τ₁) (hu₃ : p₃ ≫ m₃ = φ.τ₃)
include hA hB hcC₁ hcK₃ hu₁ hu₃
/-- The intrinsic snake connecting morphism `δ : K₃ ⟶ C₁` associated to a morphism `φ : A ⟶ B`
of `E`-conflations with conflation factorizations at the first and third columns, constructed
in an arbitrary Quillen exact category without weak idempotent completeness. -/
noncomputable def snakeConnecting : K₃ ⟶ C₁ :=
  have : HasPullback A.g κ₃ := E.hasPullbacks_deflations.hasPullback κ₃ (E.isDeflation_g hA)
  let sq := IsPullback.of_hasPullback A.g κ₃; have hBpair := E.isKernelCokernelPair B hB
  let b := hBpair.lift (pullback.fst A.g κ₃ ≫ φ.τ₂) <| by
    have : Mono κ₃ := (E.isKernelCokernelPair _ hcK₃).mono_f
    exact pullback_lift_zero φ hzK₃ hu₃ sq.w
  have hbase : E.Conflation (ShortComplex.mk (baseChangeι A sq) (pullback.snd A.g κ₃)
      (baseChangeι_snd A sq)) := baseChange_def A sq ▸ E.conflation_baseChange hA sq
  (E.isKernelCokernelPair _ hbase).desc (b ≫ π₁) <| by
    have : Epi π₁ := (E.isKernelCokernelPair _ hcC₁).epi_g; have : Mono B.f := hBpair.mono_f
    have hlb : baseChangeι A sq ≫ b = φ.τ₁ := (cancel_mono B.f).mp
      (by rw [Category.assoc, hBpair.lift_f, ← Category.assoc, baseChangeι_fst, φ.comm₁₂])
    change baseChangeι A sq ≫ (b ≫ π₁) = 0
    rw [← Category.assoc, hlb, ← hu₁, Category.assoc, hzC₁, comp_zero]

/-- Explicit pullback/base-change formula for `snakeConnecting`. -/
theorem snakeConnecting_def
    (hp : HasPullback A.g κ₃ := E.hasPullbacks_deflations.hasPullback κ₃ (E.isDeflation_g hA))
    (hbz : (pullback.fst A.g κ₃ ≫ φ.τ₂) ≫ B.g = 0)
    (hbase : E.Conflation (ShortComplex.mk (baseChangeι A (IsPullback.of_hasPullback A.g κ₃))
      (pullback.snd A.g κ₃) (baseChangeι_snd A (IsPullback.of_hasPullback A.g κ₃))))
    (hdesc : baseChangeι A (IsPullback.of_hasPullback A.g κ₃) ≫
      ((E.isKernelCokernelPair B hB).lift (pullback.fst A.g κ₃ ≫ φ.τ₂) hbz ≫ π₁) = 0) :
    snakeConnecting E φ hA hB hcC₁ hcK₃ hu₁ hu₃ = (E.isKernelCokernelPair _ hbase).desc
      ((E.isKernelCokernelPair B hB).lift (pullback.fst A.g κ₃ ≫ φ.τ₂) hbz ≫ π₁) hdesc := by
  have : Subsingleton (HasPullback A.g κ₃) := inferInstance
  cases Subsingleton.elim hp (E.hasPullbacks_deflations.hasPullback κ₃ (E.isDeflation_g hA)); rfl

/-- Universal diagram-chase property of `snakeConnecting`: for any test object `T` and morphisms
`t : T ⟶ K₃`, `a₂ : T ⟶ A.X₂`, `b₁ : T ⟶ B.X₁` with `a₂ ≫ A.g = t ≫ κ₃` and
`a₂ ≫ φ.τ₂ = b₁ ≫ B.f`, one has `t ≫ snakeConnecting ... = b₁ ≫ π₁`. -/
theorem comp_snakeConnecting_of_diagram {T : C} (t : T ⟶ K₃) (a₂ : T ⟶ A.X₂) (b₁ : T ⟶ B.X₁)
    (ht : a₂ ≫ A.g = t ≫ κ₃) (hb₁ : a₂ ≫ φ.τ₂ = b₁ ≫ B.f) :
    t ≫ snakeConnecting E φ hA hB hcC₁ hcK₃ hu₁ hu₃ = b₁ ≫ π₁ := by
  have : HasPullback A.g κ₃ := E.hasPullbacks_deflations.hasPullback κ₃ (E.isDeflation_g hA)
  let sq := IsPullback.of_hasPullback A.g κ₃; have hBpair := E.isKernelCokernelPair B hB
  have : Mono B.f := hBpair.mono_f
  let b := hBpair.lift (pullback.fst A.g κ₃ ≫ φ.τ₂) (pullback_lift_zero φ hzK₃ hu₃ sq.w)
  have hwb : sq.lift a₂ t ht ≫ b = b₁ := (cancel_mono B.f).mp
    (by rw [Category.assoc, hBpair.lift_f, ← Category.assoc, sq.lift_fst, hb₁])
  have hbase : E.Conflation (ShortComplex.mk (baseChangeι A sq) (pullback.snd A.g κ₃)
      (baseChangeι_snd A sq)) := baseChange_def A sq ▸ E.conflation_baseChange hA sq
  have hδ : pullback.snd A.g κ₃ ≫ snakeConnecting E φ hA hB hcC₁ hcK₃ hu₁ hu₃ = b ≫ π₁ :=
    (E.isKernelCokernelPair _ hbase).g_desc _ _
  rw [← sq.lift_snd a₂ t ht, Category.assoc, hδ, ← Category.assoc, hwb]

/-- Uniqueness of `snakeConnecting`: any morphism `δ' : K₃ ⟶ C₁` satisfying the universal
diagram-chase specification equals `snakeConnecting`. -/
theorem eq_snakeConnecting_of_spec (δ' : K₃ ⟶ C₁)
    (hspec : ∀ {T : C} (t : T ⟶ K₃) (a₂ : T ⟶ A.X₂) (b₁ : T ⟶ B.X₁),
      a₂ ≫ A.g = t ≫ κ₃ → a₂ ≫ φ.τ₂ = b₁ ≫ B.f → t ≫ δ' = b₁ ≫ π₁) :
    δ' = snakeConnecting E φ hA hB hcC₁ hcK₃ hu₁ hu₃ := by
  have : Mono κ₃ := (E.isKernelCokernelPair _ hcK₃).mono_f
  obtain ⟨_, q, a₂, b, _, hq, hb⟩ := exists_snake_pullback_test E φ hA hB hzK₃ hu₃
  exact (cancel_epi q).mp (by rw [hspec q a₂ b hq hb,
    comp_snakeConnecting_of_diagram E φ hA hB hcC₁ hcK₃ hu₁ hu₃ q a₂ b hq hb])
end Connecting

section ConnectingZeroComp
variable (E : ExactStructure C) {A B : ShortComplex C} (φ : A ⟶ B)
  (hA : E.Conflation A) (hB : E.Conflation B)
  {K₁ I₁ C₁ K₂ I₂ C₂ K₃ I₃ C₃ : C} {κ₁ : K₁ ⟶ A.X₁} {p₁ : A.X₁ ⟶ I₁} {m₁ : I₁ ⟶ B.X₁}
  {π₁ : B.X₁ ⟶ C₁} {κ₂ : K₂ ⟶ A.X₂} {p₂ : A.X₂ ⟶ I₂} {m₂ : I₂ ⟶ B.X₂} {π₂ : B.X₂ ⟶ C₂}
  {κ₃ : K₃ ⟶ A.X₃} {p₃ : A.X₃ ⟶ I₃} {m₃ : I₃ ⟶ B.X₃} {π₃ : B.X₃ ⟶ C₃}
  {hzK₁ : κ₁ ≫ p₁ = 0} {hzC₁ : m₁ ≫ π₁ = 0} {hzK₃ : κ₃ ≫ p₃ = 0} {hzC₃ : m₃ ≫ π₃ = 0}
include hA hB
/-- The composite `g_K ≫ δ : K₂ ⟶ C₁` vanishes. -/
@[reassoc (attr := simp)]
theorem snakeKerMap₂_snakeConnecting (hcC₁ : E.Conflation (ShortComplex.mk m₁ π₁ hzC₁))
    (hzK₂ : κ₂ ≫ p₂ = 0)
    (hcK₃ : E.Conflation (ShortComplex.mk κ₃ p₃ hzK₃))
    (hcC₃ : E.Conflation (ShortComplex.mk m₃ π₃ hzC₃))
    (hu₁ : p₁ ≫ m₁ = φ.τ₁) (hu₂ : p₂ ≫ m₂ = φ.τ₂) (hu₃ : p₃ ≫ m₃ = φ.τ₃) :
    snakeKerMap₂ E φ hzK₂ hcK₃ hcC₃ hu₂ hu₃ ≫
      snakeConnecting E φ hA hB hcC₁ hcK₃ hu₁ hu₃ = 0 := by
  have hb : κ₂ ≫ φ.τ₂ = (0 : K₂ ⟶ B.X₁) ≫ B.f := by
    rw [zero_comp, ← hu₂, ← Category.assoc, hzK₂, zero_comp]
  rw [comp_snakeConnecting_of_diagram E φ hA hB hcC₁ hcK₃ hu₁ hu₃
    (snakeKerMap₂ E φ hzK₂ hcK₃ hcC₃ hu₂ hu₃) κ₂ 0 (snakeKerMap₂_comp _ _ _ _ _ _ _).symm hb,
    zero_comp]

/-- The composite `δ ≫ f_C : K₃ ⟶ C₂` vanishes. -/
@[reassoc (attr := simp)]
theorem snakeConnecting_snakeCokerMap₁ (hcK₁ : E.Conflation (ShortComplex.mk κ₁ p₁ hzK₁))
    (hcC₁ : E.Conflation (ShortComplex.mk m₁ π₁ hzC₁))
    (hzC₂ : m₂ ≫ π₂ = 0)
    (hcK₃ : E.Conflation (ShortComplex.mk κ₃ p₃ hzK₃))
    (hu₁ : p₁ ≫ m₁ = φ.τ₁) (hu₂ : p₂ ≫ m₂ = φ.τ₂) (hu₃ : p₃ ≫ m₃ = φ.τ₃) :
    snakeConnecting E φ hA hB hcC₁ hcK₃ hu₁ hu₃ ≫
      snakeCokerMap₁ E φ hzC₂ hcK₁ hcC₁ hu₁ hu₂ = 0 := by
  obtain ⟨_, q, a₂, b, _, hq, hb⟩ := exists_snake_pullback_test E φ hA hB hzK₃ hu₃
  exact (cancel_epi q).mp (by rw [comp_zero, ← Category.assoc,
    comp_snakeConnecting_of_diagram E φ hA hB hcC₁ hcK₃ hu₁ hu₃ q a₂ b hq hb,
    Category.assoc, comp_snakeCokerMap₁, ← Category.assoc, ← hb, ← hu₂,
    Category.assoc, Category.assoc, hzC₂, comp_zero, comp_zero])
end ConnectingZeroComp

/-- Naturality of `snakeConnecting` with respect to compatible morphisms of snake presentations. -/
theorem snakeConnecting_naturality (E : ExactStructure C) {A B A' B' : ShortComplex C}
    (φ : A ⟶ B) (φ' : A' ⟶ B') (hA : E.Conflation A) (hB : E.Conflation B)
    (hA' : E.Conflation A') (hB' : E.Conflation B') (α : A ⟶ A') (β : B ⟶ B')
    (hcomm₂ : α.τ₂ ≫ φ'.τ₂ = φ.τ₂ ≫ β.τ₂) {I₁ C₁ K₃ I₃ : C}
    {p₁ : A.X₁ ⟶ I₁} {m₁ : I₁ ⟶ B.X₁} {π₁ : B.X₁ ⟶ C₁} {hzC₁ : m₁ ≫ π₁ = 0}
    (hcC₁ : E.Conflation (ShortComplex.mk m₁ π₁ hzC₁)) {κ₃ : K₃ ⟶ A.X₃} {p₃ : A.X₃ ⟶ I₃}
    {m₃ : I₃ ⟶ B.X₃} {hzK₃ : κ₃ ≫ p₃ = 0} (hcK₃ : E.Conflation (ShortComplex.mk κ₃ p₃ hzK₃))
    (hu₁ : p₁ ≫ m₁ = φ.τ₁) (hu₃ : p₃ ≫ m₃ = φ.τ₃) {I'₁ C'₁ K'₃ I'₃ : C}
    {p'₁ : A'.X₁ ⟶ I'₁} {m'₁ : I'₁ ⟶ B'.X₁} {π'₁ : B'.X₁ ⟶ C'₁} {hzC'₁ : m'₁ ≫ π'₁ = 0}
    (hcC'₁ : E.Conflation (ShortComplex.mk m'₁ π'₁ hzC'₁)) {κ'₃ : K'₃ ⟶ A'.X₃} {p'₃ : A'.X₃ ⟶ I'₃}
    {m'₃ : I'₃ ⟶ B'.X₃} {hzK'₃ : κ'₃ ≫ p'₃ = 0}
    (hcK'₃ : E.Conflation (ShortComplex.mk κ'₃ p'₃ hzK'₃)) (hu'₁ : p'₁ ≫ m'₁ = φ'.τ₁)
    (hu'₃ : p'₃ ≫ m'₃ = φ'.τ₃) (γ_K₃ : K₃ ⟶ K'₃) (γ_C₁ : C₁ ⟶ C'₁)
    (hγK₃ : γ_K₃ ≫ κ'₃ = κ₃ ≫ α.τ₃) (hγC₁ : π₁ ≫ γ_C₁ = β.τ₁ ≫ π'₁) :
    γ_K₃ ≫ snakeConnecting E φ' hA' hB' hcC'₁ hcK'₃ hu'₁ hu'₃ =
      snakeConnecting E φ hA hB hcC₁ hcK₃ hu₁ hu₃ ≫ γ_C₁ := by
  obtain ⟨_, q, a₂, b, _, hq, hb⟩ := exists_snake_pullback_test E φ hA hB hzK₃ hu₃
  have ht' : (a₂ ≫ α.τ₂) ≫ A'.g = (q ≫ γ_K₃) ≫ κ'₃ := by
    rw [Category.assoc, α.comm₂₃, ← Category.assoc, hq, Category.assoc, ← hγK₃, Category.assoc]
  have hb' : (a₂ ≫ α.τ₂) ≫ φ'.τ₂ = (b ≫ β.τ₁) ≫ B'.f := by
    rw [Category.assoc, hcomm₂, ← Category.assoc, hb, Category.assoc, ← β.comm₁₂, Category.assoc]
  exact (cancel_epi q).mp (by rw [← Category.assoc,
    comp_snakeConnecting_of_diagram E φ' hA' hB' hcC'₁ hcK'₃ hu'₁ hu'₃ _ _ _ ht' hb',
    ← Category.assoc, comp_snakeConnecting_of_diagram E φ hA hB hcC₁ hcK₃ hu₁ hu₃ q a₂ b hq hb,
    Category.assoc, Category.assoc, hγC₁])

/-- In any Quillen exact category (without assuming weak idempotent completeness), when `φ.τ₁` is
an `E`-inflation with cokernel `C₁`, `φ.τ₃` is an `E`-deflation with kernel `K₃`, and `φ.τ₂` is
an isomorphism, the snake connecting morphism `δ : K₃ ⟶ C₁` is an isomorphism. -/
theorem isIso_snakeConnecting_of_isIso₂ (E : ExactStructure C) {A B : ShortComplex C} (φ : A ⟶ B)
    (hA : E.Conflation A) (hB : E.Conflation B) {C₁ K₃ : C} {π₁ : B.X₁ ⟶ C₁} {hzC₁ : φ.τ₁ ≫ π₁ = 0}
    (hcC₁ : E.Conflation (ShortComplex.mk φ.τ₁ π₁ hzC₁)) {κ₃ : K₃ ⟶ A.X₃} {hzK₃ : κ₃ ≫ φ.τ₃ = 0}
    (hcK₃ : E.Conflation (ShortComplex.mk κ₃ φ.τ₃ hzK₃)) [IsIso φ.τ₂] :
    IsIso (snakeConnecting E φ hA hB hcC₁ hcK₃
      (Category.id_comp φ.τ₁) (Category.comp_id φ.τ₃)) := by
  have : HasPullback A.g κ₃ := E.hasPullbacks_deflations.hasPullback κ₃ (E.isDeflation_g hA)
  let sq := IsPullback.of_hasPullback A.g κ₃
  set κ' := pullback.fst A.g κ₃; set q := pullback.snd A.g κ₃; set ℓ := baseChangeι A sq
  have hBpair := E.isKernelCokernelPair B hB; have : Mono B.f := hBpair.mono_f
  let b := hBpair.lift (κ' ≫ φ.τ₂) (pullback_lift_zero φ hzK₃ (Category.comp_id φ.τ₃) sq.w)
  have hbf : b ≫ B.f = κ' ≫ φ.τ₂ := hBpair.lift_f _ _; have hℓb : ℓ ≫ b = φ.τ₁ :=
    (cancel_mono B.f).mp (by rw [Category.assoc, hbf, ← Category.assoc, baseChangeι_fst, φ.comm₁₂])
  have hbase : E.Conflation (ShortComplex.mk ℓ q (baseChangeι_snd A sq)) :=
    baseChange_def A sq ▸ E.conflation_baseChange hA sq
  have hP_conf : E.Conflation (ShortComplex.mk κ' (A.g ≫ φ.τ₃)
      (by rw [← Category.assoc, sq.w, Category.assoc, hzK₃, comp_zero])) :=
    E.conflation_comp_of_isPullback hcK₃ hA sq
  have hiso_b : IsIso b := isIso₁_of_isKernelCokernelPair
    ({ τ₁ := b, τ₂ := φ.τ₂, τ₃ := 𝟙 B.X₃, comm₁₂ := hbf
       comm₂₃ := by dsimp; rw [Category.comp_id, φ.comm₂₃] } :
      ShortComplex.mk κ' (A.g ≫ φ.τ₃) _ ⟶ B) (E.isKernelCokernelPair _ hP_conf) hBpair
  set δ := snakeConnecting E φ hA hB hcC₁ hcK₃ (Category.id_comp φ.τ₁) (Category.comp_id φ.τ₃)
  have hqδ : q ≫ δ = b ≫ π₁ := comp_snakeConnecting_of_diagram E φ hA hB hcC₁ hcK₃
    (Category.id_comp φ.τ₁) (Category.comp_id φ.τ₃) q κ' b sq.w hbf.symm
  exact isIso₃_of_isKernelCokernelPair
    ({ τ₁ := 𝟙 A.X₁, τ₂ := b, τ₃ := δ, comm₁₂ := by dsimp; rw [Category.id_comp, hℓb]
       comm₂₃ := hqδ.symm } :
      ShortComplex.mk ℓ q (baseChangeι_snd A sq) ⟶ ShortComplex.mk φ.τ₁ π₁ hzC₁)
    (E.isKernelCokernelPair _ hbase) (E.isKernelCokernelPair _ hcC₁)

section WICSnakeSequence
variable [IsWeaklyIdempotentComplete C] (E : ExactStructure C) {A B : ShortComplex C} (φ : A ⟶ B)
  (hA : E.Conflation A) (hB : E.Conflation B) {C₁ K₂ I₂ C₂ K₃ : C}
  {π₁ : B.X₁ ⟶ C₁} {hzC₁ : φ.τ₁ ≫ π₁ = 0} (hcC₁ : E.Conflation (ShortComplex.mk φ.τ₁ π₁ hzC₁))
  {κ₂ : K₂ ⟶ A.X₂} {p₂ : A.X₂ ⟶ I₂} {m₂ : I₂ ⟶ B.X₂} {π₂ : B.X₂ ⟶ C₂}
  {hzK₂ : κ₂ ≫ p₂ = 0} {hzC₂ : m₂ ≫ π₂ = 0} (hcK₂ : E.Conflation (ShortComplex.mk κ₂ p₂ hzK₂))
  (hcC₂ : E.Conflation (ShortComplex.mk m₂ π₂ hzC₂)) (hu₂ : p₂ ≫ m₂ = φ.τ₂)
  {κ₃ : K₃ ⟶ A.X₃} {hzK₃ : κ₃ ≫ φ.τ₃ = 0} (hcK₃ : E.Conflation (ShortComplex.mk κ₃ φ.τ₃ hzK₃))
include hA hB hcC₁ hcK₂ hcC₂ hu₂ hcK₃
/-- Conflation-glued exactness of the snake sequence in a weakly idempotent complete exact category
`(C, E)`: when `φ.τ₁` is an `E`-inflation presented by `A.X₁ ⟶ B.X₁ ⟶ C₁`, `φ.τ₃` is an
`E`-deflation presented by `K₃ ⟶ A.X₃ ⟶ B.X₃`, and `φ.τ₂` factors via `E`-conflations
`K₂ ⟶ A.X₂ ⟶ I₂` and `I₂ ⟶ B.X₂ ⟶ C₂`, there exist an object `V` and `E`-conflations
`K₂ ⟶ K₃ ⟶ V` and `V ⟶ C₁ ⟶ C₂` gluing to `δ : K₃ ⟶ C₁`. -/
theorem exists_conflation_snakeConnecting :
    let hcK₁ := E.conflation_zero_id A.X₁; let hcC₃ := E.conflation_id_zero B.X₃
    let g_K := snakeKerMap₂ E φ hzK₂ hcK₃ hcC₃ hu₂ (Category.comp_id φ.τ₃)
    let f_C := snakeCokerMap₁ E φ hzC₂ hcK₁ hcC₁ (Category.id_comp φ.τ₁) hu₂
    let δ := snakeConnecting E φ hA hB hcC₁ hcK₃ (Category.id_comp φ.τ₁) (Category.comp_id φ.τ₃)
    ∃ (V : C) (q_δ : K₃ ⟶ V) (j_δ : V ⟶ C₁) (hq : g_K ≫ q_δ = 0) (hj : j_δ ≫ f_C = 0),
      E.Conflation (ShortComplex.mk g_K q_δ hq) ∧
      E.Conflation (ShortComplex.mk j_δ f_C hj) ∧ q_δ ≫ j_δ = δ := by
  intro hcK₁ hcC₃ g_K f_C δ
  have : HasPullback A.g κ₃ := E.hasPullbacks_deflations.hasPullback κ₃ (E.isDeflation_g hA)
  let sq := IsPullback.of_hasPullback A.g κ₃
  set κ' := pullback.fst A.g κ₃; set q := pullback.snd A.g κ₃; set ℓ := baseChangeι A sq
  have hℓκ' : ℓ ≫ κ' = A.f := baseChangeι_fst A sq; have hℓq : ℓ ≫ q = 0 := baseChangeι_snd A sq
  have hbase : E.Conflation (ShortComplex.mk ℓ q hℓq) :=
    baseChange_def A sq ▸ E.conflation_baseChange hA sq
  have hpbase := E.isKernelCokernelPair _ hbase; have : Epi q := hpbase.epi_g
  have hBpair := E.isKernelCokernelPair B hB; have : Mono B.f := hBpair.mono_f
  let b := hBpair.lift (κ' ≫ φ.τ₂) (pullback_lift_zero φ hzK₃ (Category.comp_id φ.τ₃) sq.w)
  have hbf₂ : b ≫ B.f = κ' ≫ φ.τ₂ := hBpair.lift_f _ _; have hℓb : ℓ ≫ b = φ.τ₁ :=
    (cancel_mono B.f).mp (by rw [Category.assoc, hbf₂, ← Category.assoc, hℓκ', φ.comm₁₂])
  have hqδ : q ≫ δ = b ≫ π₁ := comp_snakeConnecting_of_diagram E φ hA hB hcC₁ hcK₃
    (Category.id_comp φ.τ₁) (Category.comp_id φ.τ₃) q κ' b sq.w hbf₂.symm
  have hP_conf : E.Conflation (ShortComplex.mk κ' (A.g ≫ φ.τ₃)
      (by rw [← Category.assoc, sq.w, Category.assoc, hzK₃, comp_zero])) :=
    E.conflation_comp_of_isPullback hcK₃ hA sq
  have hp₂m₂g₂ : p₂ ≫ (m₂ ≫ B.g) = A.g ≫ φ.τ₃ := by rw [← Category.assoc, hu₂, φ.comm₂₃]
  obtain ⟨W, i_W, hi_W, hW_conf⟩ := (ConflationClass.isDeflation_iff _ (m₂ ≫ B.g)).mp <|
    isDeflation_of_comp E (f := p₂) (by rw [hp₂m₂g₂]; exact E.isDeflation_g hP_conf)
  have hpW := E.isKernelCokernelPair _ hW_conf; have : Mono i_W := hpW.mono_f
  have hg_K_spec := snakeKerMap₂_comp E φ hzK₂ hcK₃ hcC₃ hu₂ (Category.comp_id φ.τ₃)
  let hatκ₂ := sq.lift κ₂ g_K hg_K_spec.symm; have hκ₂_fst := sq.lift_fst κ₂ g_K hg_K_spec.symm
  have hκ₂_snd := sq.lift_snd κ₂ g_K hg_K_spec.symm
  let barp₂ : pullback A.g κ₃ ⟶ W := hpW.lift (κ' ≫ p₂)
    (by rw [Category.assoc, hp₂m₂g₂, ← Category.assoc, sq.w, Category.assoc, hzK₃, comp_zero])
  have hp₂_iW : barp₂ ≫ i_W = κ' ≫ p₂ := hpW.lift_f _ _
  have hκ₂_p₂ : hatκ₂ ≫ barp₂ = 0 := (cancel_mono i_W).mp
    (by rw [zero_comp, Category.assoc, hp₂_iW, ← Category.assoc, hκ₂_fst, hzK₂])
  have hKPW : E.Conflation (ShortComplex.mk hatκ₂ barp₂ hκ₂_p₂) := conflation_row₁_of_nine E
    (α := ({ τ₁ := 𝟙 K₂, τ₂ := κ', τ₃ := i_W
             comm₁₂ := by dsimp; rw [Category.id_comp, hκ₂_fst.symm], comm₂₃ := hp₂_iW.symm } :
        ShortComplex.mk hatκ₂ barp₂ hκ₂_p₂ ⟶ ShortComplex.mk κ₂ p₂ hzK₂))
    (β := ({ τ₁ := 0, τ₂ := A.g ≫ φ.τ₃, τ₃ := m₂ ≫ B.g
             comm₁₂ := by dsimp; rw [zero_comp, ← Category.assoc, ← hg_K_spec,
               Category.assoc, hzK₃, comp_zero]
             comm₂₃ := by dsimp; rw [Category.comp_id, hp₂m₂g₂.symm] } :
        ShortComplex.mk κ₂ p₂ hzK₂ ⟶ ShortComplex.mk (0 : (0 : C) ⟶ B.X₃) (𝟙 B.X₃) zero_comp))
    (h₁ := comp_zero) (h₂ := by dsimp; rw [← Category.assoc, sq.w, Category.assoc, hzK₃, comp_zero])
    (h₃ := hi_W) (E.conflation_id_zero K₂) hP_conf hW_conf hcK₂ (E.conflation_zero_id B.X₃)
  let j_W : W ⟶ B.X₁ := hBpair.lift (i_W ≫ m₂) (by rw [Category.assoc]; exact hi_W)
  have hj_W_f₂ : j_W ≫ B.f = i_W ≫ m₂ := hBpair.lift_f _ _
  have hp₂_jW : barp₂ ≫ j_W = b := (cancel_mono B.f).mp
    (by rw [Category.assoc, hj_W_f₂, ← Category.assoc, hp₂_iW, Category.assoc, hu₂, hbf₂])
  have hℓp₂_jW : (ℓ ≫ barp₂) ≫ j_W = φ.τ₁ := by rw [Category.assoc, hp₂_jW, hℓb]
  obtain ⟨V, π_W, hπ_W, hAWV⟩ := (ConflationClass.isInflation_iff _ (ℓ ≫ barp₂)).mp <|
    isInflation_of_comp E (g := j_W) (by rw [hℓp₂_jW]; exact E.isInflation_f hcC₁)
  let q_δ : K₃ ⟶ V := hpbase.desc (barp₂ ≫ π_W) (by rw [← Category.assoc]; exact hπ_W)
  have hq_qδ : q ≫ q_δ = barp₂ ≫ π_W := hpbase.g_desc _ _; have hgK_qδ : g_K ≫ q_δ = 0 := by
    rw [← hκ₂_snd, Category.assoc, hq_qδ, ← Category.assoc, hκ₂_p₂, zero_comp]
  have hKKV : E.Conflation (ShortComplex.mk g_K q_δ hgK_qδ) := conflation_row₃_of_nine E
    (α := ({ τ₁ := 0, τ₂ := ℓ, τ₃ := ℓ ≫ barp₂, comm₁₂ := by simp
             comm₂₃ := by dsimp; rw [Category.id_comp] } :
        ShortComplex.mk (0 : (0 : C) ⟶ A.X₁) (𝟙 A.X₁) zero_comp ⟶
          ShortComplex.mk hatκ₂ barp₂ hκ₂_p₂))
    (β := ({ τ₁ := 𝟙 K₂, τ₂ := q, τ₃ := π_W, comm₁₂ := by dsimp; rw [Category.id_comp, hκ₂_snd]
             comm₂₃ := hq_qδ } :
        ShortComplex.mk hatκ₂ barp₂ hκ₂_p₂ ⟶ ShortComplex.mk g_K q_δ hgK_qδ))
    (h₁ := zero_comp) (h₂ := hℓq) (h₃ := hπ_W)
    (E.conflation_zero_id K₂) hbase hAWV (E.conflation_zero_id A.X₁) hKPW
  have hjW_Bfπ₂ : j_W ≫ (B.f ≫ π₂) = 0 := by
    rw [← Category.assoc, hj_W_f₂, Category.assoc, hzC₂, comp_zero]
  have hWBC : E.Conflation (ShortComplex.mk j_W (B.f ≫ π₂) hjW_Bfπ₂) := conflation_row₁_of_nine E
    (α := ({ τ₁ := i_W, τ₂ := B.f, τ₃ := 𝟙 C₂, comm₁₂ := hj_W_f₂.symm
             comm₂₃ := by dsimp; rw [Category.comp_id] } :
        ShortComplex.mk j_W (B.f ≫ π₂) hjW_Bfπ₂ ⟶ ShortComplex.mk m₂ π₂ hzC₂))
    (β := ({ τ₁ := m₂ ≫ B.g, τ₂ := B.g, τ₃ := 0, comm₁₂ := by dsimp; rw [Category.comp_id]
             comm₂₃ := by simp } :
        ShortComplex.mk m₂ π₂ hzC₂ ⟶ ShortComplex.mk (𝟙 B.X₃) (0 : B.X₃ ⟶ (0 : C)) comp_zero))
    (h₁ := hi_W) (h₂ := B.zero) (h₃ := comp_zero)
    hW_conf hB (E.conflation_id_zero C₂) hcC₂ (E.conflation_id_zero B.X₃)
  obtain ⟨C₁', c₁, j_δ', f_C', hc₁, hjf', hNoe₁, hNoe₂, hjWc₁, hc₁f'⟩ :=
    E.exists_conflation_comp hAWV hWBC
  have hAWB_eq : E.Conflation (ShortComplex.mk φ.τ₁ c₁ (by rwa [← hℓp₂_jW])) := by
    convert hNoe₁ using 2; exact hℓp₂_jW.symm
  have hpC₁ := E.isKernelCokernelPair _ hcC₁; have hpC₁' := E.isKernelCokernelPair _ hAWB_eq
  let eC : C₁' ≅ C₁ := IsColimit.coconePointUniqueUpToIso hpC₁'.gIsCokernel hpC₁.gIsCokernel
  have heC : c₁ ≫ eC.hom = π₁ := IsColimit.comp_coconePointUniqueUpToIso_hom
    hpC₁'.gIsCokernel hpC₁.gIsCokernel WalkingParallelPair.one
  let j_δ : V ⟶ C₁ := j_δ' ≫ eC.hom; have : Epi π₁ := hpC₁.epi_g
  have heC_fC : eC.inv ≫ f_C' = f_C := (cancel_epi π₁).mp (by rw [← heC, Category.assoc,
    eC.hom_inv_id_assoc, hc₁f', heC, comp_snakeCokerMap₁ E φ hzC₂ hcK₁ hcC₁ _ hu₂])
  have hjδ_fC : j_δ ≫ f_C = 0 := by rw [← heC_fC]; simp [j_δ, hjf']
  have heC_hom_fC : eC.hom ≫ f_C = f_C' := by rw [← heC_fC, eC.hom_inv_id_assoc]
  have hVCC : E.Conflation (ShortComplex.mk j_δ f_C hjδ_fC) := E.conflation_of_iso
    (S := ShortComplex.mk j_δ' f_C' hjf')
    (ShortComplex.isoMk (Iso.refl _) eC (Iso.refl _) (by simp [j_δ])
      (by dsimp; rw [Category.comp_id, heC_hom_fC])) hNoe₂
  have hfac_δ : q_δ ≫ j_δ = δ := (cancel_epi q).mp <| by
    calc q ≫ q_δ ≫ j_δ = barp₂ ≫ (π_W ≫ j_δ') ≫ eC.hom := by
          rw [← Category.assoc, hq_qδ]; simp [j_δ, Category.assoc]
      _ = (barp₂ ≫ j_W) ≫ (c₁ ≫ eC.hom) := by rw [← hjWc₁]; simp [Category.assoc]
      _ = q ≫ δ := by rw [hp₂_jW, heC, hqδ]
  exact ⟨V, q_δ, j_δ, hgK_qδ, hjδ_fC, hKKV, hVCC, hfac_δ⟩

/-- In a weakly idempotent complete exact category `(C, E)`, under the hypotheses of the snake
lemma (`φ.τ₁` an `E`-inflation, `φ.τ₃` an `E`-deflation, and `φ.τ₂` factored via `E`-conflations),
the connecting morphism `snakeConnecting` is `E`-admissible. -/
theorem isAdmissible_snakeConnecting : E.IsAdmissible
    (snakeConnecting E φ hA hB hcC₁ hcK₃ (Category.id_comp φ.τ₁) (Category.comp_id φ.τ₃)) := by
  obtain ⟨_, q_δ, j_δ, _, _, hKKV, hVCC, hfac⟩ :=
    exists_conflation_snakeConnecting E φ hA hB hcC₁ hcK₂ hcC₂ hu₂ hcK₃
  exact hfac ▸ isAdmissible_comp (E.isDeflation_g hKKV) (E.isInflation_f hVCC)
end WICSnakeSequence
end SnakeLemma

section SnakeWitnesses
private def q2Obj : notIsoOneDim.FullSubcategory := ⟨FGModuleCat.of ℚ (ℚ × ℚ), by simp⟩

private def q3Obj : notIsoOneDim.FullSubcategory := ⟨FGModuleCat.of ℚ (ℚ × (ℚ × ℚ)), by simp⟩

private def q5Obj : notIsoOneDim.FullSubcategory :=
  ⟨FGModuleCat.of ℚ ((ℚ × (ℚ × ℚ)) × (ℚ × ℚ)), by simp⟩

private def fstProjQ3 : q3Obj ⟶ q3Obj := ObjectProperty.homMk
  (FGModuleCat.ofHom ((LinearMap.inl ℚ ℚ (ℚ × ℚ)).comp (LinearMap.fst ℚ ℚ (ℚ × ℚ))))

private theorem not_isAdmissible_fstProjQ3 :
    ¬ ((ExactStructure.abelian (FGModuleCat.{0} ℚ)).fullSubcategory
        notIsoOneDim isExtensionClosed_notIsoOneDim).IsAdmissible fstProjQ3 := by
  intro hadm
  obtain ⟨I, p, j, hp, hj, hpj⟩ := (((ExactStructure.abelian (FGModuleCat.{0} ℚ)).fullSubcategory
    notIsoOneDim isExtensionClosed_notIsoOneDim).isAdmissible_iff _).mp hadm
  have hpEpi : Epi p.hom := (abelian_isDeflation_iff _).mp
    ((isConflationExact_ι isExtensionClosed_notIsoOneDim).map_isDeflation hp)
  have hjMono : Mono j.hom := (abelian_isInflation_iff _).mp
    ((isConflationExact_ι isExtensionClosed_notIsoOneDim).map_isInflation hj)
  have hsurj : Function.Surjective p.hom.hom.hom := (ModuleCat.epi_iff_surjective _).mp
    (inferInstanceAs (Epi ((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).map p.hom)))
  have hinj : Function.Injective j.hom.hom.hom := (ModuleCat.mono_iff_injective _).mp
    (inferInstanceAs (Mono ((forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).map j.hom)))
  have hpj' : p.hom ≫ j.hom = fstProjQ3.hom := congrArg InducedCategory.Hom.hom hpj
  let ι₁ : FGModuleCat.of ℚ ℚ ⟶ q3Obj.obj := FGModuleCat.ofHom (LinearMap.inl ℚ ℚ (ℚ × ℚ))
  let ρ₁ : q3Obj.obj ⟶ FGModuleCat.of ℚ ℚ := FGModuleCat.ofHom (LinearMap.fst ℚ ℚ (ℚ × ℚ))
  have hfac : ρ₁ ≫ ι₁ = fstProjQ3.hom := rfl
  have hsurj_ρ : Function.Surjective ρ₁.hom.hom := fun q ↦ ⟨(q, (0, 0)), rfl⟩
  have hinj_ι : Function.Injective ι₁.hom.hom := fun a b hab ↦ congrArg Prod.fst hab
  have hrange : LinearMap.range j.hom.hom.hom = LinearMap.range ι₁.hom.hom := by
    ext y; simp only [LinearMap.mem_range]; refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := hsurj z; exact ⟨ρ₁.hom.hom x, by
        rw [← hz]; change (ρ₁ ≫ ι₁).hom.hom x = (p.hom ≫ j.hom).hom.hom x; rw [hfac, hpj']⟩
    · obtain ⟨x, rfl⟩ := hsurj_ρ q; exact ⟨p.hom.hom.hom x, by
        rw [← hq]; change (p.hom ≫ j.hom).hom.hom x = (ρ₁ ≫ ι₁).hom.hom x; rw [hpj', hfac]⟩
  have hdim_j := (LinearMap.finrank_range_of_inj hinj).symm
  have hdim_ι : Module.finrank ℚ (LinearMap.range ι₁.hom.hom) = 1 := by
    rw [LinearMap.finrank_range_of_inj hinj_ι]; exact Module.finrank_self ℚ
  exact ((notIsoOneDim_iff_finrank_ne_one I.obj).mp I.property) (by rw [hdim_j, hrange, hdim_ι])

/-- Sharpness of weak idempotent completeness in the snake lemma: in the `[Nontrivial]` exact
category `notIsoOneDim.FullSubcategory` (finite-dimensional `ℚ`-vector spaces of dimension `≠ 1`),
there is a morphism `φ : A ⟶ B` of conflations from `(0 ⟶ ℚ⁵ ⟶ ℚ⁵)` to `(ℚ³ ⟶ ℚ⁵ ⟶ ℚ²)` such
that `φ.τ₁` is an inflation, `φ.τ₃` is a deflation, and `φ.τ₂` factors through `I₂ = ℚ³` via
conflations with `K₂ = ℚ²` and `C₂ = ℚ²`, yet the non-zero connecting morphism
`δ : ℚ³ ⟶ ℚ³` (`(x₁, x₂, x₃) ↦ (x₁, 0, 0)`) is not admissible. -/
theorem exists_snakeConnecting_not_isAdmissible_notIsoOneDim :
    let E := (ExactStructure.abelian (FGModuleCat.{0} ℚ)).fullSubcategory
      notIsoOneDim isExtensionClosed_notIsoOneDim
    ∃ (A B : ShortComplex notIsoOneDim.FullSubcategory) (φ : A ⟶ B)
      (hA : E.Conflation A) (hB : E.Conflation B) (C₁ K₂ I₂ C₂ K₃ : notIsoOneDim.FullSubcategory)
      (π₁ : B.X₁ ⟶ C₁) (hzC₁ : φ.τ₁ ≫ π₁ = 0) (hcC₁ : E.Conflation (ShortComplex.mk φ.τ₁ π₁ hzC₁))
      (κ₂ : K₂ ⟶ A.X₂) (p₂ : A.X₂ ⟶ I₂) (m₂ : I₂ ⟶ B.X₂) (π₂ : B.X₂ ⟶ C₂)
      (hzK₂ : κ₂ ≫ p₂ = 0) (hzC₂ : m₂ ≫ π₂ = 0) (κ₃ : K₃ ⟶ A.X₃) (hzK₃ : κ₃ ≫ φ.τ₃ = 0)
      (hcK₃ : E.Conflation (ShortComplex.mk κ₃ φ.τ₃ hzK₃)),
      E.Conflation (ShortComplex.mk κ₂ p₂ hzK₂) ∧ E.Conflation (ShortComplex.mk m₂ π₂ hzC₂) ∧
      p₂ ≫ m₂ = φ.τ₂ ∧
      snakeConnecting E φ hA hB hcC₁ hcK₃ (Category.id_comp φ.τ₁) (Category.comp_id φ.τ₃) ≠ 0 ∧
      ¬ E.IsAdmissible
        (snakeConnecting E φ hA hB hcC₁ hcK₃ (Category.id_comp φ.τ₁) (Category.comp_id φ.τ₃)) := by
  intro E
  let hom_rfl {X Y : notIsoOneDim.FullSubcategory} {f g : X ⟶ Y}
      (h : ∀ x, f.hom.hom.hom x = g.hom.hom.hom x) : f = g :=
    ObjectProperty.hom_ext _ (FGModuleCat.hom_ext (LinearMap.ext h))
  let splitConf {X Y Z : notIsoOneDim.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z) (r : Y ⟶ X)
      (s : Z ⟶ Y) (hz : f ≫ g = 0) (hfr : f ≫ r = 𝟙 X) (hsg : s ≫ g = 𝟙 Z)
      (hid : ∀ x, (r ≫ f + g ≫ s).hom.hom.hom x = x) : E.Conflation (ShortComplex.mk f g hz) :=
    E.conflation_of_splitting { r := r, s := s, f_r := hfr, s_g := hsg, id := hom_rfl hid }
  let mkHom {X Y : notIsoOneDim.FullSubcategory} (f : X.obj.obj →ₗ[ℚ] Y.obj.obj) : X ⟶ Y :=
    ObjectProperty.homMk (FGModuleCat.ofHom f)
  let inl5 : q3Obj ⟶ q5Obj := mkHom (LinearMap.inl ℚ (ℚ × (ℚ × ℚ)) (ℚ × ℚ))
  let fst5 : q5Obj ⟶ q3Obj := mkHom (LinearMap.fst ℚ (ℚ × (ℚ × ℚ)) (ℚ × ℚ))
  let inr5 : q2Obj ⟶ q5Obj := mkHom (LinearMap.inr ℚ (ℚ × (ℚ × ℚ)) (ℚ × ℚ))
  let snd5 : q5Obj ⟶ q2Obj := mkHom (LinearMap.snd ℚ (ℚ × (ℚ × ℚ)) (ℚ × ℚ))
  have hz32 : inl5 ≫ snd5 = 0 := hom_rfl fun _ ↦ rfl
  have hB := splitConf inl5 snd5 fst5 inr5 hz32 (hom_rfl fun _ ↦ rfl) (hom_rfl fun _ ↦ rfl)
    fun ⟨⟨a, b, c⟩, ⟨d, e⟩⟩ ↦ Prod.ext (Prod.ext (add_zero a)
      (Prod.ext (add_zero b) (add_zero c))) (Prod.ext (zero_add d) (zero_add e))
  let A := ShortComplex.mk (0 : (0 : notIsoOneDim.FullSubcategory) ⟶ q5Obj) (𝟙 q5Obj) zero_comp
  have hA : E.Conflation A := E.conflation_zero_id q5Obj
  let κ₂ : q2Obj ⟶ q5Obj :=
    mkHom ((LinearMap.inl ℚ (ℚ × (ℚ × ℚ)) (ℚ × ℚ)).comp (LinearMap.inr ℚ ℚ (ℚ × ℚ)))
  let r_K₂ : q5Obj ⟶ q2Obj :=
    mkHom ((LinearMap.snd ℚ ℚ (ℚ × ℚ)).comp (LinearMap.fst ℚ (ℚ × (ℚ × ℚ)) (ℚ × ℚ)))
  let p₂ : q5Obj ⟶ q3Obj := mkHom (((LinearMap.fst ℚ ℚ (ℚ × ℚ)).comp
    (LinearMap.fst ℚ (ℚ × (ℚ × ℚ)) (ℚ × ℚ))).prod (LinearMap.snd ℚ (ℚ × (ℚ × ℚ)) (ℚ × ℚ)))
  let s_p₂ : q3Obj ⟶ q5Obj := mkHom (((LinearMap.inl ℚ ℚ (ℚ × ℚ)).comp
    (LinearMap.fst ℚ ℚ (ℚ × ℚ))).prod (LinearMap.snd ℚ ℚ (ℚ × ℚ)))
  have hzK₂ : κ₂ ≫ p₂ = 0 := hom_rfl fun _ ↦ rfl
  have hcK₂ := splitConf κ₂ p₂ r_K₂ s_p₂ hzK₂ (hom_rfl fun _ ↦ rfl) (hom_rfl fun _ ↦ rfl)
    fun ⟨⟨a, b, c⟩, ⟨d, e⟩⟩ ↦ Prod.ext (Prod.ext (zero_add a)
      (Prod.ext (add_zero b) (add_zero c))) (Prod.ext (zero_add d) (zero_add e))
  have hzC₂ : s_p₂ ≫ r_K₂ = 0 := hom_rfl fun _ ↦ rfl
  have hcC₂ := splitConf s_p₂ r_K₂ p₂ κ₂ hzC₂ (hom_rfl fun _ ↦ rfl) (hom_rfl fun _ ↦ rfl)
    fun ⟨⟨a, b, c⟩, ⟨d, e⟩⟩ ↦ Prod.ext (Prod.ext (add_zero a)
      (Prod.ext (zero_add b) (zero_add c))) (Prod.ext (add_zero d) (add_zero e))
  let φ : A ⟶ ShortComplex.mk inl5 snd5 hz32 :=
    { τ₁ := 0, τ₂ := p₂ ≫ s_p₂, τ₃ := snd5, comm₁₂ := zero_comp, comm₂₃ := hom_rfl fun _ ↦ rfl }
  have hcC₁ : E.Conflation (ShortComplex.mk φ.τ₁ (𝟙 q3Obj) zero_comp) := E.conflation_zero_id q3Obj
  refine ⟨A, ShortComplex.mk inl5 snd5 hz32, φ, hA, hB, q3Obj, q2Obj, q3Obj, q2Obj, q3Obj,
    𝟙 q3Obj, zero_comp, hcC₁, κ₂, p₂, s_p₂, r_K₂, hzK₂, hzC₂, inl5, hz32, hB, hcK₂, hcC₂, rfl, ?_⟩
  have hδ : snakeConnecting E φ hA hB hcC₁ hB (Category.id_comp φ.τ₁) (Category.comp_id φ.τ₃) =
      fstProjQ3 := by
    have hdiag := comp_snakeConnecting_of_diagram E φ hA hB hcC₁ hB
      (Category.id_comp φ.τ₁) (Category.comp_id φ.τ₃) (𝟙 q3Obj) inl5 fstProjQ3
      (by dsimp [A]; rw [Category.comp_id, Category.id_comp]) (hom_rfl fun _ ↦ rfl)
    rwa [Category.id_comp, Category.comp_id] at hdiag
  rw [hδ]; refine ⟨fun hz ↦ (one_ne_zero : (1 : ℚ) ≠ 0) (congrArg Prod.fst (by
    change fstProjQ3.hom.hom.hom (1, (0, 0)) = 0
    rw [congrArg InducedCategory.Hom.hom hz]; rfl)), not_isAdmissible_fstProjQ3⟩

/-- Positive `[Nontrivial]` witness in `FGModuleCat.{0} ℚ`: a morphism of conflations on `ℚ²`
whose snake connecting morphism `δ : ℚ² ⟶ ℚ²` is both admissible and non-zero (in fact an
isomorphism). -/
theorem exists_snakeConnecting_isAdmissible_ne_zero :
    let E := ExactStructure.abelian (FGModuleCat.{0} ℚ)
    ∃ (A B : ShortComplex (FGModuleCat.{0} ℚ)) (φ : A ⟶ B)
      (hA : E.Conflation A) (hB : E.Conflation B) (C₁ K₃ : FGModuleCat.{0} ℚ)
      (π₁ : B.X₁ ⟶ C₁) (hzC₁ : φ.τ₁ ≫ π₁ = 0) (hcC₁ : E.Conflation (ShortComplex.mk φ.τ₁ π₁ hzC₁))
      (κ₃ : K₃ ⟶ A.X₃) (hzK₃ : κ₃ ≫ φ.τ₃ = 0)
      (hcK₃ : E.Conflation (ShortComplex.mk κ₃ φ.τ₃ hzK₃)),
      Nontrivial K₃ ∧
      E.IsAdmissible
        (snakeConnecting E φ hA hB hcC₁ hcK₃ (Category.id_comp φ.τ₁) (Category.comp_id φ.τ₃)) ∧
      snakeConnecting E φ hA hB hcC₁ hcK₃ (Category.id_comp φ.τ₁) (Category.comp_id φ.τ₃) ≠ 0 := by
  intro E; let V₂ : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (ℚ × ℚ)
  let A := ShortComplex.mk (0 : (0 : FGModuleCat.{0} ℚ) ⟶ V₂) (𝟙 V₂) zero_comp
  let B := ShortComplex.mk (𝟙 V₂) (0 : V₂ ⟶ (0 : FGModuleCat.{0} ℚ)) comp_zero
  let φ : A ⟶ B := { τ₁ := 0, τ₂ := 𝟙 V₂, τ₃ := 0, comm₁₂ := zero_comp, comm₂₃ := comp_zero }
  have hA := E.conflation_zero_id V₂; have hB := E.conflation_id_zero V₂
  have hcC₁ : E.Conflation (ShortComplex.mk φ.τ₁ (𝟙 V₂) zero_comp) := E.conflation_zero_id V₂
  have hcK₃ : E.Conflation (ShortComplex.mk (𝟙 V₂) φ.τ₃ comp_zero) := E.conflation_id_zero V₂
  refine ⟨A, B, φ, hA, hB, V₂, V₂, 𝟙 V₂, zero_comp, hcC₁, 𝟙 V₂, comp_zero, hcK₃,
    ⟨⟨((1 : ℚ), (0 : ℚ)), ((0 : ℚ), (0 : ℚ)), fun h ↦ one_ne_zero (congrArg Prod.fst h)⟩⟩,
    abelian_isAdmissible _, ?_⟩
  have hδ : snakeConnecting E φ hA hB hcC₁ hcK₃ (Category.id_comp φ.τ₁) (Category.comp_id φ.τ₃) =
      𝟙 V₂ := by
    have hdiag := comp_snakeConnecting_of_diagram E φ hA hB hcC₁ hcK₃
      (Category.id_comp φ.τ₁) (Category.comp_id φ.τ₃) (𝟙 V₂) (𝟙 V₂) (𝟙 V₂) rfl rfl
    rwa [Category.id_comp, Category.comp_id] at hdiag
  rw [hδ]; exact fun hz ↦ (one_ne_zero : (1 : ℚ) ≠ 0) (congrArg Prod.fst
    (by change ((𝟙 V₂ : V₂ ⟶ V₂).hom.hom ((1 : ℚ), (0 : ℚ))) = 0; rw [hz]; rfl))
end SnakeWitnesses
end PaperLib.CategoryTheory.Exact.ExactStructure
