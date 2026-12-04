module

public import PaperLib.NumberTheory.Iwasawa.KolyvaginCohomologySystem.EulerSystemNorms
public import PaperLib.NumberTheory.Iwasawa.KolyvaginCohomologySystem.KolyvaginTelescopingDeriv
public import PaperLib.NumberTheory.Iwasawa.KolyvaginCohomologySystem.LocalSingularDual
public import Mathlib.Data.ENat.Lattice
public import Mathlib.GroupTheory.Sylow
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.Iwasawa.Char.Ideal
public import TauCeti.RingTheory.RegularLocalRing.PowerSeries
public import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Rubin's Inductive Selmer Bounding Theorem and Iwasawa One-Sided Divisibility

Assembles Euler-system norm relations (`EulerSystemNorms`), Kolyvagin derivative telescoping and
transgression descent (`KolyvaginTelescopingDeriv`), and local finite/singular duality with global
Poitou–Tate reciprocity (`LocalSingularDual`) into Rubin's Selmer bounding machine and Iwasawa
one-sided characteristic-ideal divisibility:

1. **Exact dual Selmer length drop and single-step height inequality**:
   exactness of `0 → Sel^*(S ∪ {q}) → Sel^*(S) → I_q(S) → 0` paired with global reciprocity and
   `FiniteSingularComparison` yields
   `pHeightRelative(Sel_{S ∪ {q}}, κ_{S ∪ {q}}) + length_O(I_q) ≤ pHeight(loc_f(κ_S))`.
2. **Finite-level Kolyvagin systems, Euler-system bridge, and Rubin's inductive bound**:
   `FiniteLevelKolyvaginFamily`, `FiniteLevelKolyvaginFamily.ofEulerSystem`,
   `rubin_inductive_selmer_bound`, `rubin_inductive_selmer_bound_of_eulerSystem`,
   `pHeight_eq_length_quotient_span_of_ne_zero`, and `rubin_inductive_selmer_bound_quotient_index`.
3. **Iwasawa height-1 localization and one-sided characteristic-ideal divisibility**:
   `charDivisor_le_of_forall_height_one_length_le`, `iwasawa_one_sided_charIdeal_divisibility`,
   universe-polymorphic `iwasawa_one_sided_divisibility_of_localized_kolyvaginSystems`, and
   `padicPowerSeries_iwasawa_one_sided_divisibility` over `ℤ_[p]⟦X⟧`.
4. **Ideal class `p`-part bound**:
   `idealClassPPart_le_cyclotomicUnitIndex_of_kolyvaginSystem` (with instantiated two-prime,
   quadratic class-group, totally real unit-index, `ℤ_[p]⟦X⟧` pseudo-null, and sharpness witnesses
   in `CyclotomicIwasawaExamples`).

## References
- V. A. Kolyvagin, *Euler systems*, Grothendieck Festschrift II, Birkhäuser, 1990, 435–483.
- K. Rubin, *Euler Systems*, Ann. of Math. Stud. 147, Princeton Univ. Press, 2000, Ch. II–V.
- B. Mazur and K. Rubin, *Kolyvagin systems*, Mem. Amer. Math. Soc. 168 (2004), no. 799.
- K. Kato, *p-adic Hodge theory and values of zeta functions of modular forms*, Astérisque 295
  (2004).

All proofs use standard Lean axioms only.
-/

public section

namespace PaperLib.KolyvaginCohomologySystem

open scoped Polynomial PowerSeries Pointwise
open NumberTheory

/-! ### Section 1: Exact Dual Selmer Length Drop and Rubin's Single-Step Height Inequality -/

section SingleStepReciprocity

variable {R V D Hglob HglobDual : Type*} {Hloc HlocDual : V → Type*}
  [CommRing R] [AddCommGroup D] [Module R D] [AddCommGroup Hglob] [Module R Hglob]
  [AddCommGroup HglobDual] [Module R HglobDual]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module R (Hloc v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module R (HlocDual v)]

/-- The local evaluation map at `q` from the `S`-strictified dual Selmer module into the dual
local condition `(dualSelmerStructure B F).localCond q`. -/
noncomputable def strictifyDualEvalMap
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (F : LinearSelmerStructure R Hloc) (S : Set V) (q : V) :
    selmerModule locDual ((dualSelmerStructure B F).strictify S) →ₗ[R]
      (dualSelmerStructure B F).localCond q :=
  ((locDual q).comp
    (selmerModule locDual ((dualSelmerStructure B F).strictify S)).subtype).codRestrict
      ((dualSelmerStructure B F).localCond q)
      fun ψ => mem_selmerModule_iff.mp (mem_selmerModule_strictify_iff.mp ψ.2).1 q

/-- Evaluation formula for `strictifyDualEvalMap`. -/
@[simp] theorem strictifyDualEvalMap_apply
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (F : LinearSelmerStructure R Hloc) (S : Set V) (q : V)
    (ψ : selmerModule locDual ((dualSelmerStructure B F).strictify S)) :
    (strictifyDualEvalMap B locDual F S q ψ : HlocDual q) = locDual q ψ.1 := by
  rw [strictifyDualEvalMap]; rfl

/-- The range of `strictifyDualEvalMap` is `strictifyDualLocalImage`. -/
@[simp] theorem range_strictifyDualEvalMap
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (F : LinearSelmerStructure R Hloc) (S : Set V) (q : V) :
    LinearMap.range (strictifyDualEvalMap B locDual F S q) =
      strictifyDualLocalImage B locDual F S q := by
  ext y; rw [LinearMap.mem_range, mem_strictifyDualLocalImage_iff]
  exact ⟨fun ⟨ψ, hψ⟩ => ⟨ψ.1, ψ.2, by rw [← hψ, strictifyDualEvalMap_apply]⟩,
    fun ⟨ψ, hψ, hy⟩ => ⟨⟨ψ, hψ⟩, Subtype.ext (by rw [strictifyDualEvalMap_apply]; exact hy)⟩⟩

/-- The kernel of `strictifyDualEvalMap` at `q` is linearly equivalent to the
`insert q S`-strictified dual Selmer module. -/
noncomputable def kerStrictifyDualEvalEquiv
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (F : LinearSelmerStructure R Hloc) (S : Set V) (q : V) :
    LinearMap.ker (strictifyDualEvalMap B locDual F S q) ≃ₗ[R]
      selmerModule locDual ((dualSelmerStructure B F).strictify (insert q S)) :=
  LinearEquiv.ofLinearMap
    { toFun := fun ψ => ⟨ψ.1.1, mem_selmerModule_strictify_iff.mpr
        ⟨(mem_selmerModule_strictify_iff.mp ψ.1.2).1, fun v hv =>
          (Set.mem_insert_iff.mp hv).elim (fun h => h ▸ congrArg Subtype.val
            (LinearMap.mem_ker.mp ψ.2)) ((mem_selmerModule_strictify_iff.mp ψ.1.2).2 v)⟩⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    { toFun := fun ψ => ⟨⟨ψ.1, mem_selmerModule_strictify_iff.mpr
        ⟨(mem_selmerModule_strictify_iff.mp ψ.2).1,
          fun v hv => (mem_selmerModule_strictify_iff.mp ψ.2).2 v (Set.mem_insert_of_mem q hv)⟩⟩,
        LinearMap.mem_ker.mpr (Subtype.ext <|
          (mem_selmerModule_strictify_iff.mp ψ.2).2 q (Set.mem_insert q S))⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)

/-- Forward evaluation formula for `kerStrictifyDualEvalEquiv`. -/
@[simp] theorem kerStrictifyDualEvalEquiv_apply
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (F : LinearSelmerStructure R Hloc) (S : Set V) (q : V)
    (ψ : LinearMap.ker (strictifyDualEvalMap B locDual F S q)) :
    (kerStrictifyDualEvalEquiv B locDual F S q ψ : HglobDual) = ψ.1.1 := by
  rw [kerStrictifyDualEvalEquiv]; rfl

/-- Inverse evaluation formula for `kerStrictifyDualEvalEquiv`. -/
@[simp] theorem kerStrictifyDualEvalEquiv_symm_apply
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (F : LinearSelmerStructure R Hloc) (S : Set V) (q : V)
    (ψ : selmerModule locDual ((dualSelmerStructure B F).strictify (insert q S))) :
    (((kerStrictifyDualEvalEquiv B locDual F S q).symm ψ :
      selmerModule locDual ((dualSelmerStructure B F).strictify S)) : HglobDual) = ψ.1 := by
  rw [kerStrictifyDualEvalEquiv]; rfl

/-- **Exact strictified dual Selmer length drop**: strictifying at an additional prime `q`
reduces the `R`-module length of the dual Selmer module by the length of the local image
`strictifyDualLocalImage` at `q`. -/
theorem length_selmerModule_strictify_eq_add
    (B : ∀ v : V, Hloc v →ₗ[R] HlocDual v →ₗ[R] D)
    (locDual : ∀ v : V, HglobDual →ₗ[R] HlocDual v)
    (F : LinearSelmerStructure R Hloc) (S : Set V) (q : V) :
    Module.length R (selmerModule locDual ((dualSelmerStructure B F).strictify S)) =
      Module.length R (selmerModule locDual ((dualSelmerStructure B F).strictify (insert q S))) +
        Module.length R (strictifyDualLocalImage B locDual F S q) := by
  let f := strictifyDualEvalMap B locDual F S q
  rw [Module.length_eq_add_of_exact (LinearMap.ker f).subtype (LinearMap.ker f).mkQ
    Subtype.val_injective (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _),
    (kerStrictifyDualEvalEquiv B locDual F S q).length_eq,
    (f.quotKerEquivRange).length_eq, range_strictifyDualEvalMap]

end SingleStepReciprocity

section SingleStepDVR

variable {O V D Hglob HglobDual : Type*} {Hloc HlocDual : V → Type*}
  [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [AddCommGroup D] [Module O D] [AddCommGroup Hglob] [Module O Hglob]
  [AddCommGroup HglobDual] [Module O HglobDual]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module O (Hloc v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module O (HlocDual v)]

/-- **Rubin's core single-step reciprocity height inequality**: for any relaxed class
`κ ∈ Sel(F.relax (insert q S))` over a DVR `O` with uniformizer `ϖ`, the sum of the relative
`ϖ`-height of `κ` inside `Sel(F.relax (insert q S))` and the length of the `S`-strictified dual
local image at `q` is bounded above by the `ϖ`-height of the singular projection of `loc q κ`. -/
theorem pHeightRelative_add_length_le_pHeight_singular
    {ϖ : O} (hϖ : Irreducible ϖ) {m : ℕ}
    {B : ∀ v : V, Hloc v →ₗ[O] HlocDual v →ₗ[O] D}
    {loc : ∀ v : V, Hglob →ₗ[O] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[O] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure O Hloc} (S : Finset V) (q : V)
    (e₁ : (Hloc q ⧸ F.localCond q) ≃ₗ[O] (O ⧸ Ideal.span ({ϖ ^ m} : Set O)))
    (e₂ : ((dualSelmerStructure B F).localCond q) ≃ₗ[O] (O ⧸ Ideal.span ({ϖ ^ m} : Set O)))
    (hBq : ∀ x y, localSingularFinitePairing B F q x y = 0 ↔ e₁ x * e₂ y = 0)
    {κ : Hglob} (hκ : κ ∈ selmerModule loc (F.relax (insert q (S : Set V)))) :
    Submodule.pHeightRelative ϖ (selmerModule loc (F.relax (insert q (S : Set V)))) ⟨κ, hκ⟩ +
        Module.length O (strictifyDualLocalImage B locDual F (S : Set V) q) ≤
      Module.pHeight ϖ (Submodule.Quotient.mk (loc q κ) : Hloc q ⧸ F.localCond q) := by
  let W := selmerModule loc (F.relax (insert q (S : Set V)))
  let t := Module.length O (strictifyDualLocalImage B locDual F (S : Set V) q)
  rw [Submodule.pHeightRelative_def, ENat.iSup_add]
  refine iSup_le fun s => ?_
  by_cases hs : κ ∈ (ϖ ^ s) • W
  · have : Nonempty (κ ∈ (ϖ ^ s) • W) := ⟨hs⟩
    rw [ENat.iSup_add]
    refine iSup_le fun _ => ?_
    rcases Submodule.mem_pPow_smul_iff.mp hs with ⟨y, hyW, hyκ⟩
    calc (s : ℕ∞) + t
        ≤ (s : ℕ∞) + Module.pHeight ϖ (Submodule.Quotient.mk (loc q y) : Hloc q ⧸ F.localCond q) :=
          add_le_add_right (length_le_pHeight_of_strictify_reciprocity hϖ hrec S q e₁ e₂ hBq hyW) _
      _ ≤ Module.pHeight ϖ ((ϖ ^ s) • (Submodule.Quotient.mk (loc q y) : Hloc q ⧸ F.localCond q)) :=
          Module.add_pHeight_le_pHeight_pPow_smul ϖ s _
      _ = Module.pHeight ϖ (Submodule.Quotient.mk (loc q κ) : Hloc q ⧸ F.localCond q) := by
          congr 1; change (ϖ ^ s) • (F.localCond q).mkQ (loc q y) = (F.localCond q).mkQ (loc q κ)
          rw [← map_smul, ← map_smul, hyκ]
  · have : IsEmpty (κ ∈ (ϖ ^ s) • W) := ⟨hs⟩
    rw [iSup_of_empty _, bot_eq_zero, zero_add]
    exact length_le_pHeight_of_strictify_reciprocity hϖ hrec S q e₁ e₂ hBq hκ

/-- **Combined finite-singular Rubin height-drop inequality**: when `cmp` is a
`FiniteSingularComparison` at `q` transporting `loc_f(κ_S)` to `loc_s(κ_{insert q S})`, the sum of
the relative height of `κ_{insert q S}` and the dual local image length at `q` is bounded by the
`ϖ`-height of `loc_f(κ_S)`. -/
theorem pHeightRelative_add_length_le_pHeight_finite_of_comparison
    {ϖ : O} (hϖ : Irreducible ϖ) {m : ℕ}
    {B : ∀ v : V, Hloc v →ₗ[O] HlocDual v →ₗ[O] D}
    {loc : ∀ v : V, Hglob →ₗ[O] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[O] HlocDual v}
    (hrec : SatisfiesGlobalReciprocity B loc locDual)
    {F : LinearSelmerStructure O Hloc} (S : Finset V) (q : V)
    (cmp : FiniteSingularComparison O (Hloc q) (O ⧸ Ideal.span ({ϖ ^ m} : Set O)))
    (hfin : cmp.split.finiteSub = F.localCond q)
    (e₂ : ((dualSelmerStructure B F).localCond q) ≃ₗ[O] (O ⧸ Ideal.span ({ϖ ^ m} : Set O)))
    (hBq : ∀ x y, localSingularFinitePairing B F q x y = 0 ↔
      cmp.singularEval (Submodule.quotEquivOfEq (F.localCond q) cmp.split.finiteSub hfin.symm x) *
        e₂ y = 0)
    {κS κSq : Hglob} (hκSq : κSq ∈ selmerModule loc (F.relax (insert q (S : Set V))))
    (hlocS : loc q κS ∈ F.localCond q)
    (hfs : cmp.finiteSingularEquiv ⟨loc q κS, hfin.symm ▸ hlocS⟩ =
      Submodule.quotEquivOfEq (F.localCond q) cmp.split.finiteSub hfin.symm
        (Submodule.Quotient.mk (loc q κSq))) :
    Submodule.pHeightRelative ϖ (selmerModule loc (F.relax (insert q (S : Set V)))) ⟨κSq, hκSq⟩ +
        Module.length O (strictifyDualLocalImage B locDual F (S : Set V) q) ≤
      Module.pHeight ϖ (⟨loc q κS, hlocS⟩ : F.localCond q) := by
  let qEquiv := Submodule.quotEquivOfEq (F.localCond q) cmp.split.finiteSub hfin.symm
  have hstep := pHeightRelative_add_length_le_pHeight_singular hϖ hrec S q
    (qEquiv.trans cmp.singularEval) e₂ hBq hκSq
  have hheight :
      Module.pHeight ϖ (Submodule.Quotient.mk (loc q κSq) : Hloc q ⧸ F.localCond q) =
        Module.pHeight ϖ (⟨loc q κS, hlocS⟩ : F.localCond q) := by
    rw [← qEquiv.pHeight_apply ϖ, ← hfs, cmp.pHeight_finiteSingularEquiv,
      ← (LinearEquiv.ofEq cmp.split.finiteSub (F.localCond q) hfin).pHeight_apply ϖ]; rfl
  rwa [hheight] at hstep

end SingleStepDVR

/-! ### Section 2: Finite-Level Kolyvagin Systems and Rubin's Inductive Selmer Bound -/

section RubinInductiveBound

variable {O V D Hglob HglobDual : Type*} {Hloc HlocDual : V → Type*}
  [CommRing O] [DecidableEq V] [AddCommGroup D] [Module O D] [AddCommGroup Hglob] [Module O Hglob]
  [AddCommGroup HglobDual] [Module O HglobDual]
  [∀ v, AddCommGroup (Hloc v)] [∀ v, Module O (Hloc v)]
  [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module O (HlocDual v)]

/-- A **finite-level Kolyvagin system** over a ring `O` with uniformizer `ϖ` at modulus `ϖ ^ m`:
global cohomology classes `κ_S` relaxed inside `Sel(F.relax S)`, equipped at each Kolyvagin prime
`q` with a local finite/singular comparison `φ_q^{fs}` compatible with `B q` and satisfying
`φ_q^{fs}(loc_f(κ_S)) = loc_s(κ_{insert q S})`. -/
structure FiniteLevelKolyvaginFamily (ϖ : O) (m : ℕ)
    (B : ∀ v : V, Hloc v →ₗ[O] HlocDual v →ₗ[O] D) (loc : ∀ v : V, Hglob →ₗ[O] Hloc v)
    (locDual : ∀ v : V, HglobDual →ₗ[O] HlocDual v) (F : LinearSelmerStructure O Hloc)
    (isKolyvagin : V → Prop) where
  /-- Global Poitou–Tate reciprocity for `(B, loc, locDual)`. -/
  globalReciprocity : SatisfiesGlobalReciprocity B loc locDual
  /-- The Kolyvagin class `κ_S` attached to each finite subset `S` of primes. -/
  classAt : Finset V → Hglob
  /-- Relaxation support: `κ_S ∈ Sel(F.relax S)` for finite sets `S` of Kolyvagin primes. -/
  mem_relax : ∀ S : Finset V, (∀ r ∈ S, isKolyvagin r) →
    classAt S ∈ selmerModule loc (F.relax (S : Set V))
  /-- Local finite/singular comparison at each Kolyvagin prime `q`. -/
  comparison : ∀ q : V, isKolyvagin q →
    FiniteSingularComparison O (Hloc q) (O ⧸ Ideal.span ({ϖ ^ m} : Set O))
  /-- Compatibility of the splitting's finite subspace with `F.localCond q`. -/
  comparison_finiteSub : ∀ q (hq : isKolyvagin q),
    (comparison q hq).split.finiteSub = F.localCond q
  /-- Local identification of the dual finite condition with `O ⧸ (ϖ ^ m)`. -/
  dualLocalEquiv : ∀ q : V, isKolyvagin q →
    ((dualSelmerStructure B F).localCond q) ≃ₗ[O] (O ⧸ Ideal.span ({ϖ ^ m} : Set O))
  /-- Compatibility of the local Tate pairing zero locus with multiplication in `O ⧸ (ϖ ^ m)`. -/
  pairing_zero_iff : ∀ q (hq : isKolyvagin q) (x : Hloc q ⧸ F.localCond q)
    (y : (dualSelmerStructure B F).localCond q),
    localSingularFinitePairing B F q x y = 0 ↔
      (comparison q hq).singularEval (Submodule.quotEquivOfEq (F.localCond q)
        (comparison q hq).split.finiteSub (comparison_finiteSub q hq).symm x) *
        dualLocalEquiv q hq y = 0
  /-- Local finite-singular Kolyvagin relation: `φ_q^{fs}(loc_f(κ_S)) = loc_s(κ_{insert q S})`. -/
  finite_singular_rel : ∀ (S : Finset V) (hS : ∀ r ∈ S, isKolyvagin r)
    (q : V) (hq : isKolyvagin q) (hqS : q ∉ S),
    (comparison q hq).finiteSingularEquiv
      ⟨loc q (classAt S), (comparison_finiteSub q hq).symm ▸
        mem_selmerModule_relax_iff.mp (mem_relax S hS) q (by simpa using hqS)⟩ =
      Submodule.quotEquivOfEq (F.localCond q) (comparison q hq).split.finiteSub
        (comparison_finiteSub q hq).symm (Submodule.Quotient.mk (loc q (classAt (insert q S))))

namespace FiniteLevelKolyvaginFamily

variable {ϖ : O} {m : ℕ} {B : ∀ v : V, Hloc v →ₗ[O] HlocDual v →ₗ[O] D}
  {loc : ∀ v : V, Hglob →ₗ[O] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[O] HlocDual v}
  {F : LinearSelmerStructure O Hloc} {isKolyvagin : V → Prop}

/-- The relative `ϖ`-height of `κ_S` inside `Sel(F.relax S)`. -/
noncomputable def heightAt (κ : FiniteLevelKolyvaginFamily ϖ m B loc locDual F isKolyvagin)
    (S : Finset V) (hS : ∀ r ∈ S, isKolyvagin r) : ℕ∞ :=
  Submodule.pHeightRelative ϖ (selmerModule loc (F.relax (S : Set V)))
    ⟨κ.classAt S, κ.mem_relax S hS⟩

/-- Defining equation of `heightAt`. -/
theorem heightAt_def (κ : FiniteLevelKolyvaginFamily ϖ m B loc locDual F isKolyvagin)
    (S : Finset V) (hS : ∀ r ∈ S, isKolyvagin r) :
    κ.heightAt S hS = Submodule.pHeightRelative ϖ (selmerModule loc (F.relax (S : Set V)))
      ⟨κ.classAt S, κ.mem_relax S hS⟩ := by rw [heightAt]

/-- The base class `κ_∅` lies in the unrelaxed Selmer module `selmerModule loc F`. -/
theorem classAt_empty_mem_selmerModule
    (κ : FiniteLevelKolyvaginFamily ϖ m B loc locDual F isKolyvagin) :
    κ.classAt ∅ ∈ selmerModule loc F := by
  simpa [Finset.coe_empty, LinearSelmerStructure.relax_empty] using
    κ.mem_relax ∅ (fun _ hr => absurd hr (Finset.notMem_empty _))

/-- Rubin's **index** `ind_O(κ_∅)` of the base Kolyvagin class `κ_∅` inside `Sel(F)`. -/
noncomputable def baseIndex (κ : FiniteLevelKolyvaginFamily ϖ m B loc locDual F isKolyvagin) : ℕ∞ :=
  Submodule.pHeightRelative ϖ (selmerModule loc F) ⟨κ.classAt ∅, κ.classAt_empty_mem_selmerModule⟩

/-- Defining equation of `baseIndex`. -/
theorem baseIndex_def (κ : FiniteLevelKolyvaginFamily ϖ m B loc locDual F isKolyvagin) :
    κ.baseIndex = Submodule.pHeightRelative ϖ (selmerModule loc F)
      ⟨κ.classAt ∅, κ.classAt_empty_mem_selmerModule⟩ := by rw [baseIndex]

/-- `heightAt ∅` coincides with `baseIndex`. -/
@[simp] theorem heightAt_empty (κ : FiniteLevelKolyvaginFamily ϖ m B loc locDual F isKolyvagin) :
    κ.heightAt ∅ (fun _ hr => absurd hr (Finset.notMem_empty _)) = κ.baseIndex := by
  rw [heightAt_def, baseIndex_def, ← Submodule.pHeight_coe_eq_pHeightRelative,
    ← Submodule.pHeight_coe_eq_pHeightRelative]
  have hEq : selmerModule loc (F.relax ((∅ : Finset V) : Set V)) = selmerModule loc F := by
    rw [Finset.coe_empty, LinearSelmerStructure.relax_empty]
  exact ((LinearEquiv.ofEq _ _ hEq).pHeight_apply ϖ _).symm

/-- For `q ∉ S`, the local evaluation `loc q (κ_S)` lies in the finite condition `F.localCond q`. -/
theorem loc_classAt_mem_localCond (κ : FiniteLevelKolyvaginFamily ϖ m B loc locDual F isKolyvagin)
    (S : Finset V) (hS : ∀ r ∈ S, isKolyvagin r) {q : V} (hqS : q ∉ S) :
    loc q (κ.classAt S) ∈ F.localCond q :=
  mem_selmerModule_relax_iff.mp (κ.mem_relax S hS) q (by simpa using hqS)

/-- **Chebotarev prime-selection property** (Rubin Ch. V, Lemma 5.2.3): whenever `Sel^*(S)` is
nontrivial and `κ_S` has finite height, there exists a Kolyvagin prime `q ∉ S` with
`pHeight(loc_f(κ_S)) ≤ heightAt S` and nontrivial `strictifyDualLocalImage` at `q`. -/
def SatisfiesChebotarevSelection
    (κ : FiniteLevelKolyvaginFamily ϖ m B loc locDual F isKolyvagin) : Prop :=
  ∀ (S : Finset V) (hS : ∀ r ∈ S, isKolyvagin r),
    Nontrivial (selmerModule locDual ((dualSelmerStructure B F).strictify (S : Set V))) →
    κ.heightAt S hS ≠ ⊤ → ∃ (q : V) (_ : isKolyvagin q) (hqS : q ∉ S),
      Module.pHeight ϖ
        (⟨loc q (κ.classAt S), κ.loc_classAt_mem_localCond S hS hqS⟩ : F.localCond q) ≤
          κ.heightAt S hS ∧ Nontrivial (strictifyDualLocalImage B locDual F (S : Set V) q)

/-- Unfolding lemma for `SatisfiesChebotarevSelection`. -/
theorem satisfiesChebotarevSelection_iff
    (κ : FiniteLevelKolyvaginFamily ϖ m B loc locDual F isKolyvagin) :
    κ.SatisfiesChebotarevSelection ↔ ∀ (S : Finset V) (hS : ∀ r ∈ S, isKolyvagin r),
      Nontrivial (selmerModule locDual ((dualSelmerStructure B F).strictify (S : Set V))) →
      κ.heightAt S hS ≠ ⊤ → ∃ (q : V) (_ : isKolyvagin q) (hqS : q ∉ S),
        Module.pHeight ϖ
          (⟨loc q (κ.classAt S), κ.loc_classAt_mem_localCond S hS hqS⟩ : F.localCond q) ≤
            κ.heightAt S hS ∧ Nontrivial (strictifyDualLocalImage B locDual F (S : Set V) q) := by
  rw [SatisfiesChebotarevSelection]

section DVRInduction

variable [IsDomain O] [IsDiscreteValuationRing O]

/-- Single inductive step for a `FiniteLevelKolyvaginFamily`. -/
theorem heightAt_insert_add_length_le
    (κ : FiniteLevelKolyvaginFamily ϖ m B loc locDual F isKolyvagin) (hϖ : Irreducible ϖ)
    (S : Finset V) (hS : ∀ r ∈ S, isKolyvagin r) {q : V} (hq : isKolyvagin q) (hqS : q ∉ S) :
    κ.heightAt (insert q S)
        (fun r hr => (Finset.mem_insert.mp hr).elim (fun h => h ▸ hq) (hS r)) +
        Module.length O (strictifyDualLocalImage B locDual F (S : Set V) q) ≤
      Module.pHeight ϖ (⟨loc q (κ.classAt S), κ.loc_classAt_mem_localCond S hS hqS⟩ :
        F.localCond q) := by
  have hS' : ∀ r ∈ insert q S, isKolyvagin r :=
    fun r hr => (Finset.mem_insert.mp hr).elim (fun h => h ▸ hq) (hS r)
  have hκSq : κ.classAt (insert q S) ∈ selmerModule loc (F.relax (insert q (S : Set V))) := by
    simpa [Finset.coe_insert] using κ.mem_relax (insert q S) hS'
  have hstep := pHeightRelative_add_length_le_pHeight_finite_of_comparison hϖ κ.globalReciprocity
    S q (κ.comparison q hq) (κ.comparison_finiteSub q hq) (κ.dualLocalEquiv q hq)
    (κ.pairing_zero_iff q hq) hκSq (κ.loc_classAt_mem_localCond S hS hqS)
    (κ.finite_singular_rel S hS q hq hqS)
  have hht : κ.heightAt (insert q S) hS' =
      Submodule.pHeightRelative ϖ (selmerModule loc (F.relax (insert q (S : Set V))))
        ⟨κ.classAt (insert q S), hκSq⟩ := by
    rw [heightAt_def, ← Submodule.pHeight_coe_eq_pHeightRelative,
      ← Submodule.pHeight_coe_eq_pHeightRelative]
    exact ((LinearEquiv.ofEq _ _ (by rw [Finset.coe_insert])).pHeight_apply ϖ _).symm
  rwa [hht]

private theorem rubin_inductive_aux
    (κ : FiniteLevelKolyvaginFamily ϖ m B loc locDual F isKolyvagin)
    (hϖ : Irreducible ϖ) (hcheb : κ.SatisfiesChebotarevSelection) :
    ∀ (n : ℕ) (S : Finset V) (hS : ∀ r ∈ S, isKolyvagin r),
      κ.heightAt S hS ≤ (n : ℕ∞) →
      Module.length O (selmerModule locDual ((dualSelmerStructure B F).strictify (S : Set V))) ≤
        κ.heightAt S hS := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hS hle
    by_cases hnt : Nontrivial (selmerModule locDual
        ((dualSelmerStructure B F).strictify (S : Set V)))
    · obtain ⟨q, hq, hqS, hloc_le, hIq_nt⟩ :=
        hcheb S hS hnt (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle)
      have hS' : ∀ r ∈ insert q S, isKolyvagin r :=
        fun r hr => (Finset.mem_insert.mp hr).elim (fun h => h ▸ hq) (hS r)
      have hdrop := (κ.heightAt_insert_add_length_le hϖ S hS hq hqS).trans hloc_le
      have hsucc : κ.heightAt (insert q S) hS' + 1 ≤ (n : ℕ∞) :=
        (add_le_add le_rfl (Order.one_le_iff_pos.mpr (Module.length_pos_iff.mpr hIq_nt))).trans
          (hdrop.trans hle)
      have hn_pos : 0 < n := by
        by_contra h0; have hn0 : n = 0 := by omega
        rw [hn0] at hsucc; exact not_le_of_gt (by decide : (0 : ℕ∞) < 1) (le_add_self.trans hsucc)
      have hle_pred : κ.heightAt (insert q S) hS' ≤ ((n - 1 : ℕ) : ℕ∞) := by
        lift κ.heightAt (insert q S) hS' to ℕ using
          ne_top_of_le_ne_top (ENat.natCast_ne_top n) (le_self_add.trans hsucc) with k hk
        have : k + 1 ≤ n := by exact_mod_cast hsucc
        exact_mod_cast (show k ≤ n - 1 by omega)
      have hIH := ih (n - 1) (by omega) (insert q S) hS' hle_pred
      rw [length_selmerModule_strictify_eq_add B locDual F (S : Set V) q]
      have hEq : selmerModule locDual
            ((dualSelmerStructure B F).strictify ((insert q S : Finset V) : Set V)) =
          selmerModule locDual ((dualSelmerStructure B F).strictify (insert q (S : Set V))) := by
        rw [Finset.coe_insert]
      exact (add_le_add ((LinearEquiv.ofEq _ _ hEq).length_eq ▸ hIH) le_rfl).trans hdrop
    · rw [Module.length_eq_zero_iff.mpr (not_nontrivial_iff_subsingleton.mp hnt)]; exact zero_le

/-- **Rubin's inductive Selmer bounding theorem** at arbitrary strictification level `S`:
under Chebotarev prime selection, `Module.length O (Sel^*(S)) ≤ heightAt S`. -/
theorem rubin_inductive_selmer_bound_strictify
    (κ : FiniteLevelKolyvaginFamily ϖ m B loc locDual F isKolyvagin)
    (hϖ : Irreducible ϖ) (hcheb : κ.SatisfiesChebotarevSelection)
    (S : Finset V) (hS : ∀ r ∈ S, isKolyvagin r) :
    Module.length O (selmerModule locDual ((dualSelmerStructure B F).strictify (S : Set V))) ≤
      κ.heightAt S hS := by
  by_cases htop : κ.heightAt S hS = ⊤
  · rw [htop]; exact le_top
  · lift κ.heightAt S hS to ℕ using htop with n hn
    rw [hn]; exact κ.rubin_inductive_aux hϖ hcheb n S hS hn.ge

/-- **Rubin's inductive Selmer bounding theorem** (Rubin Ch. V, Theorem 5.2.2):
under Chebotarev prime selection, the `O`-module length of the dual Selmer group
`Sel^*(F)` is bounded by the index `ind_O(κ_∅) = κ.baseIndex`. -/
theorem rubin_inductive_selmer_bound
    (κ : FiniteLevelKolyvaginFamily ϖ m B loc locDual F isKolyvagin)
    (hϖ : Irreducible ϖ) (hcheb : κ.SatisfiesChebotarevSelection) :
    Module.length O (selmerModule locDual (dualSelmerStructure B F)) ≤ κ.baseIndex := by
  have h := κ.rubin_inductive_selmer_bound_strictify hϖ hcheb ∅
    (fun _ hr => absurd hr (Finset.notMem_empty _))
  have hEq : selmerModule locDual ((dualSelmerStructure B F).strictify ((∅ : Finset V) : Set V)) =
      selmerModule locDual (dualSelmerStructure B F) := by
    rw [Finset.coe_empty, LinearSelmerStructure.strictify_empty]
  rwa [heightAt_empty, (LinearEquiv.ofEq _ _ hEq).length_eq] at h

/-- **Finiteness corollary**: if the base Kolyvagin class has finite relative height
(`κ.baseIndex ≠ ⊤`), then the dual Selmer group `Sel^*(F)` has finite `O`-module length. -/
theorem finite_length_dualSelmer_of_baseIndex_ne_top
    (κ : FiniteLevelKolyvaginFamily ϖ m B loc locDual F isKolyvagin)
    (hϖ : Irreducible ϖ) (hcheb : κ.SatisfiesChebotarevSelection)
    (hfin : κ.baseIndex ≠ ⊤) :
    Module.length O (selmerModule locDual (dualSelmerStructure B F)) < ⊤ :=
  lt_of_le_of_lt (κ.rubin_inductive_selmer_bound hϖ hcheb) (lt_top_iff_ne_top.mpr hfin)

end DVRInduction

end FiniteLevelKolyvaginFamily

section EulerSystemBridge

open scoped PaperLib.KolyvaginCohomologySystem
open TauCeti.ContCohomology

variable {G T : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
  [DiscreteTopology T] [DistribMulAction G T] [ContinuousSMul G T]
  [Module O T] [SMulCommClass G O T] [ContinuousConstSMul O T]
  (ctower : CyclicAbelianPrimeTower G V) {frob : V → G} {eulerPoly : V → O[X]}
  (c : EulerCohomologyFamily O T ctower.toAbelianPrimeTower frob eulerPoly)
  (ϖ : O) (m M : ℕ) (hM : ∀ t : T, M • t = 0)
  {B : ∀ v : V, Hloc v →ₗ[O] HlocDual v →ₗ[O] D} {loc : ∀ v : V, H1 G T →ₗ[O] Hloc v}
  {locDual : ∀ v : V, HglobDual →ₗ[O] HlocDual v} {F : LinearSelmerStructure O Hloc}
  (isKolyvagin : V → Prop) (hdeg : ∀ q, isKolyvagin q → M ∣ ctower.deg q)
  (heval : ∀ q, isKolyvagin q → ∀ t : T, (eulerPoly q).eval 1 • t = 0)
  (hcont : ∀ S : Finset V, (∀ r ∈ S, isKolyvagin r) →
    ContinuousSMul (G ⧸ ctower.subgroup S) (FixedPoints.addSubgroup (ctower.subgroup S) T))
  (hH1 : ∀ S : Finset V, (∀ r ∈ S, isKolyvagin r) →
    Subsingleton (H1 (G ⧸ ctower.subgroup S) (FixedPoints.addSubgroup (ctower.subgroup S) T)))
  (hH2 : ∀ S : Finset V, (∀ r ∈ S, isKolyvagin r) →
    Subsingleton (H2 (G ⧸ ctower.subgroup S) (FixedPoints.addSubgroup (ctower.subgroup S) T)))
  (hrec : SatisfiesGlobalReciprocity B loc locDual)
  (hmem : ∀ (S : Finset V) (hS : ∀ r ∈ S, isKolyvagin r)
    [ContinuousSMul (G ⧸ ctower.subgroup S) (FixedPoints.addSubgroup (ctower.subgroup S) T)]
    [Subsingleton (H1 (G ⧸ ctower.subgroup S) (FixedPoints.addSubgroup (ctower.subgroup S) T))]
    [Subsingleton (H2 (G ⧸ ctower.subgroup S) (FixedPoints.addSubgroup (ctower.subgroup S) T))],
    kolyvaginClass ctower c M hM S (fun q hq => hdeg q (hS q hq))
      (fun q hq => heval q (hS q hq)) ∈ selmerModule loc (F.relax (S : Set V)))
  (cmp : ∀ q : V, isKolyvagin q →
    FiniteSingularComparison O (Hloc q) (O ⧸ Ideal.span ({ϖ ^ m} : Set O)))
  (hfin : ∀ q (hq : isKolyvagin q), (cmp q hq).split.finiteSub = F.localCond q)
  (dualEquiv : ∀ q : V, isKolyvagin q →
    ((dualSelmerStructure B F).localCond q) ≃ₗ[O] (O ⧸ Ideal.span ({ϖ ^ m} : Set O)))
  (hpair : ∀ q (hq : isKolyvagin q) (x : Hloc q ⧸ F.localCond q)
    (y : (dualSelmerStructure B F).localCond q),
    localSingularFinitePairing B F q x y = 0 ↔
      (cmp q hq).singularEval (Submodule.quotEquivOfEq (F.localCond q) (cmp q hq).split.finiteSub
        (hfin q hq).symm x) * dualEquiv q hq y = 0)
  (hfs : ∀ (S : Finset V) (hS : ∀ r ∈ S, isKolyvagin r) (q : V) (hq : isKolyvagin q) (hqS : q ∉ S)
    [ContinuousSMul (G ⧸ ctower.subgroup S) (FixedPoints.addSubgroup (ctower.subgroup S) T)]
    [Subsingleton (H1 (G ⧸ ctower.subgroup S) (FixedPoints.addSubgroup (ctower.subgroup S) T))]
    [Subsingleton (H2 (G ⧸ ctower.subgroup S) (FixedPoints.addSubgroup (ctower.subgroup S) T))]
    [ContinuousSMul (G ⧸ ctower.subgroup (insert q S))
      (FixedPoints.addSubgroup (ctower.subgroup (insert q S)) T)]
    [Subsingleton (H1 (G ⧸ ctower.subgroup (insert q S))
      (FixedPoints.addSubgroup (ctower.subgroup (insert q S)) T))]
    [Subsingleton (H2 (G ⧸ ctower.subgroup (insert q S))
      (FixedPoints.addSubgroup (ctower.subgroup (insert q S)) T))],
    (cmp q hq).finiteSingularEquiv
      ⟨loc q (kolyvaginClass ctower c M hM S (fun r hr => hdeg r (hS r hr))
          (fun r hr => heval r (hS r hr))),
        (hfin q hq).symm ▸ mem_selmerModule_relax_iff.mp (hmem S hS) q (by simpa using hqS)⟩ =
      Submodule.quotEquivOfEq (F.localCond q) (cmp q hq).split.finiteSub (hfin q hq).symm
        (Submodule.Quotient.mk (loc q (kolyvaginClass ctower c M hM (insert q S)
          (fun r hr => hdeg r ((Finset.mem_insert.mp hr).elim (fun h => h ▸ hq) (hS r)))
          (fun r hr => heval r ((Finset.mem_insert.mp hr).elim (fun h => h ▸ hq) (hS r)))))))

/-- **Euler-system-to-Kolyvagin-system bridge**: constructs a `FiniteLevelKolyvaginFamily` on
continuous cohomology `H¹(G, T)` directly from an `EulerCohomologyFamily` over a
`CyclicAbelianPrimeTower`, descending each Kolyvagin derivative via `kolyvaginClass`. -/
noncomputable def FiniteLevelKolyvaginFamily.ofEulerSystem :
    FiniteLevelKolyvaginFamily ϖ m B loc locDual F isKolyvagin where
  globalReciprocity := hrec
  classAt S :=
    @dite _ (∀ r ∈ S, isKolyvagin r) (Classical.propDecidable _)
      (fun hS =>
        have _ := hcont S hS; have _ := hH1 S hS; have _ := hH2 S hS
        kolyvaginClass ctower c M hM S (fun q hq => hdeg q (hS q hq))
          (fun q hq => heval q (hS q hq)))
      (fun _ => 0)
  mem_relax S hS := by
    have _ := hcont S hS; have _ := hH1 S hS; have _ := hH2 S hS
    simp only [dite_eq_left hS]; exact hmem S hS
  comparison := cmp
  comparison_finiteSub := hfin
  dualLocalEquiv := dualEquiv
  pairing_zero_iff := hpair
  finite_singular_rel S hS q hq hqS := by
    have hS' : ∀ r ∈ insert q S, isKolyvagin r :=
      fun r hr => (Finset.mem_insert.mp hr).elim (fun h => h ▸ hq) (hS r)
    have _ := hcont S hS; have _ := hH1 S hS; have _ := hH2 S hS
    have _ := hcont (insert q S) hS'; have _ := hH1 (insert q S) hS'
    have _ := hH2 (insert q S) hS'
    simp only [dite_eq_left hS, dite_eq_left hS']
    exact hfs S hS q hq hqS

/-- Evaluation of `FiniteLevelKolyvaginFamily.ofEulerSystem` at an admissible prime set `S`
recovers the descended Kolyvagin derivative class `kolyvaginClass`. -/
@[simp] theorem FiniteLevelKolyvaginFamily.ofEulerSystem_classAt
    (S : Finset V) (hS : ∀ r ∈ S, isKolyvagin r)
    [ContinuousSMul (G ⧸ ctower.subgroup S) (FixedPoints.addSubgroup (ctower.subgroup S) T)]
    [Subsingleton (H1 (G ⧸ ctower.subgroup S) (FixedPoints.addSubgroup (ctower.subgroup S) T))]
    [Subsingleton (H2 (G ⧸ ctower.subgroup S) (FixedPoints.addSubgroup (ctower.subgroup S) T))] :
    (FiniteLevelKolyvaginFamily.ofEulerSystem ctower c ϖ m M hM isKolyvagin hdeg heval
      hcont hH1 hH2 hrec hmem cmp hfin dualEquiv hpair hfs).classAt S =
      kolyvaginClass ctower c M hM S (fun q hq => hdeg q (hS q hq))
        (fun q hq => heval q (hS q hq)) := by
  change @dite _ (∀ r ∈ S, isKolyvagin r) (Classical.propDecidable _) _ _ = _
  simp only [dite_eq_left hS]

/-- Restricting the base class `classAt ∅` of `ofEulerSystem` to `ctower.subgroup ∅` recovers the
base Euler system class `c.classAt ∅`. -/
theorem explicitRes1_ofEulerSystem_empty :
    explicitRes1 G T (ctower.subgroup ∅)
        ((FiniteLevelKolyvaginFamily.ofEulerSystem ctower c ϖ m M hM isKolyvagin hdeg heval
          hcont hH1 hH2 hrec hmem cmp hfin dualEquiv hpair hfs).classAt ∅) =
      c.classAt ∅ := by
  have h0 : ∀ r ∈ (∅ : Finset V), isKolyvagin r := fun _ hr => absurd hr (Finset.notMem_empty _)
  have _ := hcont ∅ h0; have _ := hH1 ∅ h0; have _ := hH2 ∅ h0
  rw [FiniteLevelKolyvaginFamily.ofEulerSystem_classAt ctower c ϖ m M hM isKolyvagin hdeg heval
    hcont hH1 hH2 hrec hmem cmp hfin dualEquiv hpair hfs ∅ h0]
  exact explicitRes1_kolyvaginClass_empty ctower c M hM

/-- **End-to-end Euler-system-to-Rubin Selmer bound**: over a DVR `O` with uniformizer `ϖ`, any
`EulerCohomologyFamily` whose descended Kolyvagin classes satisfy local relaxation, finite-singular
comparison, global reciprocity, and Chebotarev prime selection bounds `Module.length O (Sel^*(F))`
by the relative `ϖ`-height of the base descended class `kolyvaginClass ... ∅` inside `Sel(F)`. -/
theorem rubin_inductive_selmer_bound_of_eulerSystem
    [IsDomain O] [IsDiscreteValuationRing O] (hϖ : Irreducible ϖ)
    (hcheb : (FiniteLevelKolyvaginFamily.ofEulerSystem ctower c ϖ m M hM isKolyvagin hdeg heval
      hcont hH1 hH2 hrec hmem cmp hfin dualEquiv hpair hfs).SatisfiesChebotarevSelection)
    [ContinuousSMul (G ⧸ ctower.subgroup ∅) (FixedPoints.addSubgroup (ctower.subgroup ∅) T)]
    [Subsingleton (H1 (G ⧸ ctower.subgroup ∅) (FixedPoints.addSubgroup (ctower.subgroup ∅) T))]
    [Subsingleton (H2 (G ⧸ ctower.subgroup ∅) (FixedPoints.addSubgroup (ctower.subgroup ∅) T))] :
    Module.length O (selmerModule locDual (dualSelmerStructure B F)) ≤
      Submodule.pHeightRelative ϖ (selmerModule loc F)
        ⟨kolyvaginClass ctower c M hM ∅ (fun _ h => absurd h (Finset.notMem_empty _))
          (fun _ h => absurd h (Finset.notMem_empty _)),
          by simpa [Finset.coe_empty, LinearSelmerStructure.relax_empty] using
            hmem ∅ (fun _ h => absurd h (Finset.notMem_empty _))⟩ := by
  have hbound := (FiniteLevelKolyvaginFamily.ofEulerSystem ctower c ϖ m M hM isKolyvagin hdeg heval
    hcont hH1 hH2 hrec hmem cmp hfin dualEquiv hpair hfs).rubin_inductive_selmer_bound hϖ hcheb
  rw [FiniteLevelKolyvaginFamily.baseIndex_def] at hbound; convert hbound using 2
  exact Subtype.ext (FiniteLevelKolyvaginFamily.ofEulerSystem_classAt ctower c ϖ m M hM isKolyvagin
    hdeg heval hcont hH1 hH2 hrec hmem cmp hfin dualEquiv hpair hfs ∅
    (fun _ hr => absurd hr (Finset.notMem_empty _))).symm

end EulerSystemBridge

section CyclicIndex

variable [IsDomain O] [IsDiscreteValuationRing O]

/-- **Cyclic quotient index identity**: in `O ⧸ Ideal.span {ϖ ^ m}`, the `ϖ`-height of any nonzero
element `x` equals the `O`-module length of the quotient `(O ⧸ (ϖ ^ m)) ⧸ (O ∙ x)`. -/
theorem pHeight_eq_length_quotient_span_of_ne_zero
    {ϖ : O} (hϖ : Irreducible ϖ) {m : ℕ}
    {x : O ⧸ Ideal.span ({ϖ ^ m} : Set O)} (hx : x ≠ 0) :
    Module.pHeight ϖ x =
      Module.length O ((O ⧸ Ideal.span ({ϖ ^ m} : Set O)) ⧸ Submodule.span O {x}) := by
  let R_m := O ⧸ Ideal.span ({ϖ ^ m} : Set O); let I : Submodule O R_m := Submodule.span O {x}
  have hle_m := length_submodule_le_of_quotient_span_pow hϖ m I
  lift Module.length O I to ℕ using ne_top_of_le_ne_top (ENat.natCast_ne_top m) hle_m with t ht
  have ht_le : t ≤ m := by rw [← ht] at hle_m; exact_mod_cast hle_m
  have hIeq := submodule_eq_pow_smul_top_of_length hϖ ht_le I ht.symm
  have ht_pos : 0 < t := by
    have hnt : Nontrivial I :=
      ⟨⟨x, Submodule.subset_span rfl⟩, 0, fun h => hx (congrArg Subtype.val h)⟩
    exact_mod_cast (ht ▸ Module.length_pos_iff.mpr hnt : (0 : ℕ∞) < (t : ℕ∞))
  have hhex : Module.pHeight ϖ x = ((m - t : ℕ) : ℕ∞) := by
    rw [Module.pHeight_eq_coe_iff]; refine ⟨hIeq ▸ Submodule.subset_span rfl, fun hmem => ?_⟩
    have hsub : I ≤ (ϖ ^ (m - t + 1)) • (⊤ : Submodule O R_m) :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
    have hlen_le : (t : ℕ∞) ≤ ((m - (m - t + 1) : ℕ) : ℕ∞) := by
      rw [ht, ← length_pow_smul_top_quotient_span_pow hϖ (by omega : m - t + 1 ≤ m)]
      exact Module.length_le_of_injective _ (Submodule.inclusion_injective hsub)
    have : t ≤ m - (m - t + 1) := by exact_mod_cast hlen_le
    omega
  have hexact := Module.length_eq_add_of_exact I.subtype I.mkQ Subtype.val_injective
    (Submodule.mkQ_surjective I) (LinearMap.exact_subtype_mkQ I)
  rw [length_quotient_span_pow_eq hϖ m, ← ht] at hexact
  lift Module.length O (R_m ⧸ I) to ℕ using
    ne_top_of_le_ne_top (ENat.natCast_ne_top m) (hexact ▸ le_add_self) with q hq
  have : m = t + q := by exact_mod_cast hexact
  rw [hhex, ← hq]; exact_mod_cast (show m - t = q by omega)

/-- **Index-quotient form of Rubin's Selmer bound**: when `Sel(F) ≃ₗ[O] O ⧸ Ideal.span {ϖ ^ m}`
and `κ_∅ ≠ 0`, Rubin's bound reads
`length_O(Sel^*(F)) ≤ length_O(Sel(F) ⧸ O ∙ κ_∅)`. -/
theorem rubin_inductive_selmer_bound_quotient_index
    {ϖ : O} (hϖ : Irreducible ϖ) {m : ℕ}
    {B : ∀ v : V, Hloc v →ₗ[O] HlocDual v →ₗ[O] D}
    {loc : ∀ v : V, Hglob →ₗ[O] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[O] HlocDual v}
    {F : LinearSelmerStructure O Hloc} {isKolyvagin : V → Prop}
    (κ : FiniteLevelKolyvaginFamily ϖ m B loc locDual F isKolyvagin)
    (hcheb : κ.SatisfiesChebotarevSelection)
    (eSel : selmerModule loc F ≃ₗ[O] (O ⧸ Ideal.span ({ϖ ^ m} : Set O))) (hne : κ.classAt ∅ ≠ 0) :
    Module.length O (selmerModule locDual (dualSelmerStructure B F)) ≤
      Module.length O (selmerModule loc F ⧸
        Submodule.span O ({⟨κ.classAt ∅, κ.classAt_empty_mem_selmerModule⟩} :
          Set (selmerModule loc F))) := by
  have hbound := κ.rubin_inductive_selmer_bound hϖ hcheb
  let c₀ : selmerModule loc F := ⟨κ.classAt ∅, κ.classAt_empty_mem_selmerModule⟩
  have hene : eSel c₀ ≠ 0 := fun h0 =>
    hne <| congrArg Subtype.val (eSel.injective (by simpa using h0))
  have hidx : κ.baseIndex = Module.length O
      (selmerModule loc F ⧸ Submodule.span O ({c₀} : Set (selmerModule loc F))) := by
    rw [FiniteLevelKolyvaginFamily.baseIndex_def, ← Submodule.pHeight_coe_eq_pHeightRelative,
      ← eSel.pHeight_apply ϖ c₀, pHeight_eq_length_quotient_span_of_ne_zero hϖ hene]
    exact (Submodule.Quotient.equiv _ _ eSel (by rw [Submodule.map_span, Set.image_singleton]; rfl)
      ).symm.length_eq
  rwa [← hidx]

end CyclicIndex

end RubinInductiveBound

/-! ### Section 3: Iwasawa Height-1 Prime Localization and One-Sided Divisibility -/

section IwasawaDivisibility

open TauCeti.Iwasawa

/-- Pointwise dominance of Iwasawa characteristic divisors from localized length bounds at all
height-1 primes. -/
theorem charDivisor_le_of_forall_height_one_length_le
    {Λ : Type*} [CommRing Λ] [IsNoetherianRing Λ]
    {X Y : Type*} [AddCommGroup X] [Module Λ X] [Module.Finite Λ X]
    [AddCommGroup Y] [Module Λ Y] [Module.Finite Λ Y]
    (hX : Module.IsTorsion Λ X) (hY : Module.IsTorsion Λ Y)
    (hloc : ∀ 𝔭 : PrimeSpectrum Λ, 𝔭.asIdeal.height = 1 →
      Module.length (Localization.AtPrime 𝔭.asIdeal) (LocalizedModule 𝔭.asIdeal.primeCompl X) ≤
        Module.length (Localization.AtPrime 𝔭.asIdeal) (LocalizedModule 𝔭.asIdeal.primeCompl Y)) :
    charDivisor Λ X ≤ charDivisor Λ Y := fun 𝔭 => by
  by_cases h1 : 𝔭.asIdeal.height = 1
  · exact_mod_cast (by
      rw [coe_charDivisor_apply hX h1, coe_charDivisor_apply hY h1]; exact hloc 𝔭 h1
      : (charDivisor Λ X 𝔭 : ℕ∞) ≤ (charDivisor Λ Y 𝔭 : ℕ∞))
  · rw [charDivisor_apply_of_height_ne_one h1, charDivisor_apply_of_height_ne_one h1]

/-- Characteristic-divisor dominance implies exact ideal divisibility
`charIdeal Λ X ∣ charIdeal Λ Y`. -/
theorem charIdeal_dvd_of_charDivisor_le {Λ : Type*} [CommRing Λ]
    {X Y : Type*} [AddCommGroup X] [Module Λ X] [AddCommGroup Y] [Module Λ Y]
    (hle : charDivisor Λ X ≤ charDivisor Λ Y) : charIdeal Λ X ∣ charIdeal Λ Y :=
  ⟨(charDivisor Λ Y - charDivisor Λ X).prod fun 𝔭 n => 𝔭.asIdeal ^ n, by
    rw [charIdeal_def, charIdeal_def, ← Finsupp.prod_add_index' (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _), add_tsub_cancel_of_le hle]⟩

/-- Characteristic-divisor dominance implies reverse ideal inclusion
`charIdeal Λ Y ≤ charIdeal Λ X`. -/
theorem charIdeal_le_of_charDivisor_le {Λ : Type*} [CommRing Λ]
    {X Y : Type*} [AddCommGroup X] [Module Λ X] [AddCommGroup Y] [Module Λ Y]
    (hle : charDivisor Λ X ≤ charDivisor Λ Y) : charIdeal Λ Y ≤ charIdeal Λ X :=
  Ideal.le_of_dvd (charIdeal_dvd_of_charDivisor_le hle)

/-- **Iwasawa one-sided characteristic-ideal divisibility** from height-1 prime localization:
if `length_{Λ_𝔭}(X_𝔭) ≤ length_{Λ_𝔭}(Y_𝔭)` for every height-1 prime `𝔭` of a Noetherian ring `Λ`,
then `charIdeal Λ X ∣ charIdeal Λ Y` and `charIdeal Λ Y ≤ charIdeal Λ X`. -/
theorem iwasawa_one_sided_charIdeal_divisibility
    {Λ : Type*} [CommRing Λ] [IsNoetherianRing Λ]
    {X Y : Type*} [AddCommGroup X] [Module Λ X] [Module.Finite Λ X]
    [AddCommGroup Y] [Module Λ Y] [Module.Finite Λ Y]
    (hX : Module.IsTorsion Λ X) (hY : Module.IsTorsion Λ Y)
    (hloc : ∀ 𝔭 : PrimeSpectrum Λ, 𝔭.asIdeal.height = 1 →
      Module.length (Localization.AtPrime 𝔭.asIdeal) (LocalizedModule 𝔭.asIdeal.primeCompl X) ≤
        Module.length (Localization.AtPrime 𝔭.asIdeal) (LocalizedModule 𝔭.asIdeal.primeCompl Y)) :
    charIdeal Λ X ∣ charIdeal Λ Y ∧ charIdeal Λ Y ≤ charIdeal Λ X :=
  have hdiv := charDivisor_le_of_forall_height_one_length_le hX hY hloc
  ⟨charIdeal_dvd_of_charDivisor_le hdiv, charIdeal_le_of_charDivisor_le hdiv⟩

/-- **Full Rubin-to-Iwasawa bridge**: if at every height-1 prime `𝔭` of `Λ`, the localization
`O_𝔭 := Localization.AtPrime 𝔭.asIdeal` is a DVR carrying a `FiniteLevelKolyvaginFamily`
satisfying `SatisfiesChebotarevSelection` whose dual Selmer module is isomorphic to `X_𝔭` and
whose base index is bounded by `length_{O_𝔭}(Y_𝔭)`, then `charIdeal Λ X ∣ charIdeal Λ Y` and
`charIdeal Λ Y ≤ charIdeal Λ X`. -/
theorem iwasawa_one_sided_divisibility_of_localized_kolyvaginSystems.{uΛ, uX, uY, uV, uD, uG, uGD,
    uL, uLD}
    {Λ : Type uΛ} [CommRing Λ] [IsNoetherianRing Λ]
    {X : Type uX} {Y : Type uY} [AddCommGroup X] [Module Λ X] [Module.Finite Λ X]
    [AddCommGroup Y] [Module Λ Y] [Module.Finite Λ Y]
    (hX : Module.IsTorsion Λ X) (hY : Module.IsTorsion Λ Y)
    (hsys : ∀ 𝔭 : PrimeSpectrum Λ, 𝔭.asIdeal.height = 1 →
      ∃ (_ : IsDomain (Localization.AtPrime 𝔭.asIdeal))
        (_ : IsDiscreteValuationRing (Localization.AtPrime 𝔭.asIdeal))
        (ϖ : Localization.AtPrime 𝔭.asIdeal) (_ : Irreducible ϖ) (m : ℕ)
        (V : Type uV) (D : Type uD) (Hglob : Type uG) (HglobDual : Type uGD)
        (_ : DecidableEq V) (Hloc : V → Type uL) (HlocDual : V → Type uLD)
        (_ : AddCommGroup D) (_ : Module (Localization.AtPrime 𝔭.asIdeal) D)
        (_ : AddCommGroup Hglob) (_ : Module (Localization.AtPrime 𝔭.asIdeal) Hglob)
        (_ : AddCommGroup HglobDual) (_ : Module (Localization.AtPrime 𝔭.asIdeal) HglobDual)
        (_ : ∀ v, AddCommGroup (Hloc v)) (_ : ∀ v, Module (Localization.AtPrime 𝔭.asIdeal) (Hloc v))
        (_ : ∀ v, AddCommGroup (HlocDual v))
        (_ : ∀ v, Module (Localization.AtPrime 𝔭.asIdeal) (HlocDual v))
        (B : ∀ v, Hloc v →ₗ[Localization.AtPrime 𝔭.asIdeal]
          HlocDual v →ₗ[Localization.AtPrime 𝔭.asIdeal] D)
        (loc : ∀ v, Hglob →ₗ[Localization.AtPrime 𝔭.asIdeal] Hloc v)
        (locDual : ∀ v, HglobDual →ₗ[Localization.AtPrime 𝔭.asIdeal] HlocDual v)
        (F : LinearSelmerStructure (Localization.AtPrime 𝔭.asIdeal) Hloc) (isKolyvagin : V → Prop)
        (κ : FiniteLevelKolyvaginFamily ϖ m B loc locDual F isKolyvagin),
        κ.SatisfiesChebotarevSelection ∧
        Nonempty (LocalizedModule 𝔭.asIdeal.primeCompl X ≃ₗ[Localization.AtPrime 𝔭.asIdeal]
          selmerModule locDual (dualSelmerStructure B F)) ∧
        κ.baseIndex ≤
          Module.length (Localization.AtPrime 𝔭.asIdeal) (LocalizedModule 𝔭.asIdeal.primeCompl Y)) :
    charIdeal Λ X ∣ charIdeal Λ Y ∧ charIdeal Λ Y ≤ charIdeal Λ X :=
  iwasawa_one_sided_charIdeal_divisibility hX hY fun 𝔭 h1 => by
    obtain ⟨_, _, _, hϖ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, κ, hcheb, ⟨eX⟩, hidx⟩ := hsys 𝔭 h1
    exact (eX.length_eq.le.trans (κ.rubin_inductive_selmer_bound hϖ hcheb)).trans hidx

/-- **Principal-ideal specialization** over a Noetherian UFD `Λ`: if `f ≠ 0` and
`length_{Λ_𝔭}(X_𝔭) ≤ length_{Λ_𝔭}((Λ ⧸ Ideal.span {f})_𝔭)` at every height-1 prime `𝔭`, then
`charIdeal Λ X ∣ Ideal.span {f}` and `f ∈ charIdeal Λ X`. -/
theorem iwasawa_mem_charIdeal_of_localized_length_le_span
    {Λ : Type*} [CommRing Λ] [IsDomain Λ] [IsNoetherianRing Λ] [UniqueFactorizationMonoid Λ]
    {X : Type*} [AddCommGroup X] [Module Λ X] [Module.Finite Λ X]
    (hX : Module.IsTorsion Λ X) {f : Λ} (hf : f ≠ 0)
    (hloc : ∀ 𝔭 : PrimeSpectrum Λ, 𝔭.asIdeal.height = 1 →
      Module.length (Localization.AtPrime 𝔭.asIdeal) (LocalizedModule 𝔭.asIdeal.primeCompl X) ≤
        Module.length (Localization.AtPrime 𝔭.asIdeal)
          (LocalizedModule 𝔭.asIdeal.primeCompl (Λ ⧸ Ideal.span ({f} : Set Λ)))) :
    charIdeal Λ X ∣ Ideal.span ({f} : Set Λ) ∧ f ∈ charIdeal Λ X := by
  have hY : Module.IsTorsion Λ (Λ ⧸ Ideal.span ({f} : Set Λ)) :=
    Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self f)
      (mem_nonZeroDivisors_of_ne_zero hf)
  have ⟨hdvd, hle⟩ := iwasawa_one_sided_charIdeal_divisibility hX hY hloc
  rw [charIdeal_quotient_span_singleton hf] at hdvd hle
  exact ⟨hdvd, hle (Ideal.mem_span_singleton_self f)⟩

/-- **Classical Iwasawa algebra specialization** over `ℤ_[p]⟦X⟧`: height-1 localized length bounds
against `ℤ_[p]⟦X⟧ ⧸ Ideal.span {f}` yield `charIdeal ℤ_[p]⟦X⟧ M ∣ Ideal.span {f}` and
`f ∈ charIdeal ℤ_[p]⟦X⟧ M`. -/
theorem padicPowerSeries_iwasawa_one_sided_divisibility
    (p : ℕ) [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M]
    [Module.Finite ℤ_[p]⟦X⟧ M] (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) {f : ℤ_[p]⟦X⟧} (hf : f ≠ 0)
    (hloc : ∀ 𝔭 : PrimeSpectrum ℤ_[p]⟦X⟧, 𝔭.asIdeal.height = 1 →
      Module.length (Localization.AtPrime 𝔭.asIdeal) (LocalizedModule 𝔭.asIdeal.primeCompl M) ≤
        Module.length (Localization.AtPrime 𝔭.asIdeal)
          (LocalizedModule 𝔭.asIdeal.primeCompl (ℤ_[p]⟦X⟧ ⧸ Ideal.span ({f} : Set ℤ_[p]⟦X⟧)))) :
    charIdeal ℤ_[p]⟦X⟧ M ∣ Ideal.span ({f} : Set ℤ_[p]⟦X⟧) ∧ f ∈ charIdeal ℤ_[p]⟦X⟧ M := by
  have : UniqueFactorizationMonoid ℤ_[p]⟦X⟧ :=
    TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid (R := ℤ_[p]⟦X⟧)
      TauCeti.PowerSeries.ringKrullDim_of_isDiscreteValuationRing.le
  exact iwasawa_mem_charIdeal_of_localized_length_le_span hM hf hloc

end IwasawaDivisibility

/-! ### Section 4: Totally Real Abelian Ideal Class `p`-Part Bound -/

section TotallyRealClassGroupBound

/-- **Ideal class `p`-part bound from a rank-1 `ℤ_[p]` Kolyvagin system** over a number field `K`:
if a `FiniteLevelKolyvaginFamily` over `ℤ_[p]` satisfies Chebotarev selection, has dual Selmer
length `(NumberField.classNumber K).factorization p`, and has base index bounded by
`C.index.factorization p` for a subgroup `C ≤ (𝓞 K)ˣ`, then `v_p(h_K) ≤ v_p(C.index)`,
`p ^ v_p(h_K) ∣ C.index`, and `Nat.card P ∣ C.index` for every Sylow `p`-subgroup `P`. -/
theorem idealClassPPart_le_cyclotomicUnitIndex_of_kolyvaginSystem
    (K : Type*) [Field K] [NumberField K] (p : ℕ) [hp : Fact p.Prime]
    (C : Subgroup (NumberField.RingOfIntegers K)ˣ)
    {V D Hglob HglobDual : Type*} [DecidableEq V] {Hloc HlocDual : V → Type*}
    [AddCommGroup D] [Module ℤ_[p] D] [AddCommGroup Hglob] [Module ℤ_[p] Hglob]
    [AddCommGroup HglobDual] [Module ℤ_[p] HglobDual]
    [∀ v, AddCommGroup (Hloc v)] [∀ v, Module ℤ_[p] (Hloc v)]
    [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module ℤ_[p] (HlocDual v)] {m : ℕ}
    {B : ∀ v : V, Hloc v →ₗ[ℤ_[p]] HlocDual v →ₗ[ℤ_[p]] D}
    {loc : ∀ v : V, Hglob →ₗ[ℤ_[p]] Hloc v} {locDual : ∀ v : V, HglobDual →ₗ[ℤ_[p]] HlocDual v}
    {F : LinearSelmerStructure ℤ_[p] Hloc} {isKolyvagin : V → Prop}
    (κ : FiniteLevelKolyvaginFamily (p : ℤ_[p]) m B loc locDual F isKolyvagin)
    (hcheb : κ.SatisfiesChebotarevSelection)
    (hdual : Module.length ℤ_[p] (selmerModule locDual (dualSelmerStructure B F)) =
      ((NumberField.classNumber K).factorization p : ℕ∞))
    (hidx : κ.baseIndex ≤ (C.index.factorization p : ℕ∞)) :
    (NumberField.classNumber K).factorization p ≤ C.index.factorization p ∧
    p ^ (NumberField.classNumber K).factorization p ∣ C.index ∧
    ∀ P : Sylow p (ClassGroup (NumberField.RingOfIntegers K)), Nat.card P ∣ C.index := by
  have hval : (NumberField.classNumber K).factorization p ≤ C.index.factorization p := by
    exact_mod_cast (hdual ▸ κ.rubin_inductive_selmer_bound PadicInt.irreducible_p hcheb).trans hidx
  have hdvd : p ^ (NumberField.classNumber K).factorization p ∣ C.index :=
    (pow_dvd_pow p hval).trans (Nat.ordProj_dvd C.index p)
  exact ⟨hval, hdvd, fun P => by
    rwa [show Nat.card P = p ^ (NumberField.classNumber K).factorization p by
      rw [P.card_eq_multiplicity, NumberField.classNumber, Nat.card_eq_fintype_card]]⟩

end TotallyRealClassGroupBound

end PaperLib.KolyvaginCohomologySystem
