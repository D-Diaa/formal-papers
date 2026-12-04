module

public import PaperLib.RingTheory.Idempotents.EndomorphismBaer
public import PaperLib.RingTheory.Injective.SemiInjective
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.Module.Submodule.Superfluous

import TauCeti.RingTheory.Semisimple.Multiplicity

/-!
# Coneat and Coclosed Submodules, Retractable Modules, and Max-Projectivity

This module develops four interrelated notions in module theory over associative rings:

1. **Coneat submodules (`PaperLib.Submodule.IsConeat`)**: a submodule `N ≤ M` is coneat if every
   linear map `N →ₗ[R] S` into a simple module extends to `M →ₗ[R] S`. We establish universe
   independence via `isSimpleModule_iff_quot_maximal`, linear-equivalence invariance, and closure
   under direct summands (`⊥`, `⊤`, `IsCompl`).
2. **Coclosed submodules (`PaperLib.Submodule.IsCoclosed`)**: a submodule `N ≤ M` is coclosed if
   for every `K ≤ N` with `N.map K.mkQ` superfluous in `M ⧸ K`, one has `K = N`. We prove that
   every coclosed submodule is coneat (`PaperLib.Submodule.IsCoclosed.isConeat`), and conversely
   every finitely generated coneat submodule is coclosed
   (`PaperLib.Submodule.IsConeat.isCoclosed_of_fg`), yielding the finitely generated equivalence
   `PaperLib.Submodule.isConeat_iff_isCoclosed_of_fg`.
3. **Retractable and coretractable modules (`Module.IsRetractable`,
   `PaperLib.Module.IsCoretractable`)**: an equivalence
   (`PaperLib.Module.isRetractable_iff_exists_linearMap_ne_zero`) characterizing the canonical
   `Module.IsRetractable` (from `PaperLib.RingTheory.Idempotents.EndomorphismBaer`) via nonzero
   homomorphisms `M →ₗ[R] K` into every nonzero submodule, together with an existential
   characterization (`PaperLib.Module.isCoretractable_iff_exists_ne_zero`) of
   `PaperLib.Module.IsCoretractable` (from `PaperLib.RingTheory.Injective.SemiInjective`) and
   `LinearEquiv` transfer laws for both properties.
4. **Max-projective modules (`PaperLib.Module.IsMaxProjective`)**: modules whose maps to simple
   quotients `R ⧸ m` lift along `m.mkQ` (equivalently along any epimorphism onto a simple module),
   permanence under projectivity, binary and finite indexed products, direct sums, retracts, and
   `LinearEquiv`, and lifting modulo the Jacobson radical `Ring.jacobson R` when
   `R ⧸ Ring.jacobson R` is semisimple
   (`PaperLib.Module.IsMaxProjective.exists_comp_mkQ_jacobson_eq`).
5. **Integral and rational separation witnesses**: concrete `[Nontrivial]` witnesses over `ℤ`,
   `ℚ`, and `ZMod 2`.

## Main definitions

- `PaperLib.Submodule.IsConeat`: coneat submodules extending maps into simple modules.
- `PaperLib.Submodule.IsCoclosed`: coclosed submodules with no proper superfluous quotient cover.
- `PaperLib.Module.IsMaxProjective`: modules lifting maps into simple quotients `R ⧸ m`.

## Main results

- `PaperLib.Submodule.IsConeat.exists_extend`, `PaperLib.Submodule.isConeat_iff_univ`,
  `PaperLib.Submodule.isConeat_map_equiv_iff`, `PaperLib.Submodule.IsConeat.of_isCompl`,
  `PaperLib.Submodule.isCoclosed_map_equiv_iff`, `PaperLib.Submodule.IsCoclosed.of_isCompl`,
  `PaperLib.Submodule.IsCoclosed.isConeat`, `PaperLib.Submodule.IsConeat.isCoclosed_of_fg`,
  `PaperLib.Submodule.isConeat_iff_isCoclosed_of_fg`.
- `PaperLib.Module.isRetractable_iff_exists_linearMap_ne_zero`,
  `PaperLib.LinearEquiv.isRetractable_iff`,
  `PaperLib.Module.isCoretractable_iff_exists_ne_zero`,
  `PaperLib.LinearEquiv.isCoretractable_iff`.
- `PaperLib.Module.IsMaxProjective.exists_lift_of_surjective`,
  `PaperLib.Module.isMaxProjective_iff_forall_isSimpleModule`,
  `PaperLib.Module.Projective.toIsMaxProjective`,
  `PaperLib.Module.IsMaxProjective.of_leftInverse`,
  `PaperLib.Module.IsMaxProjective.of_isCompl`, `PaperLib.Module.IsMaxProjective.prod`,
  `PaperLib.Module.IsMaxProjective.pi`, `PaperLib.Module.IsMaxProjective.directSum`,
  `PaperLib.LinearEquiv.isMaxProjective_iff`,
  `PaperLib.Module.IsMaxProjective.exists_comp_mkQ_jacobson_eq`.

## References

- S. Crivei, *Neat and coneat submodules of modules over commutative rings*, Bull. Aust. Math.
  Soc., 2013, DOI `10.1017/s0004972713000622`.
- S. M. Khuri, *Nonsingular retractable modules and their endomorphism rings*, Bull. Aust. Math.
  Soc., 1991, DOI `10.1017/s000497270002877x`.
- R. Wisbauer, *Foundations of Module and Ring Theory*, CRC Press, 2018,
  DOI `10.1201/9780203755532`.
- F. W. Anderson and K. R. Fuller, *Rings and Categories of Modules*, Springer, 1992,
  DOI `10.1007/978-1-4612-4418-9`.
-/

public section

namespace PaperLib

/-! ### 1. Coneat submodules -/

namespace Submodule

open TauCeti

section Coneat
universe u v w

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- A submodule `N` of a left `R`-module `M` is **coneat** if every `R`-linear map from `N` into a
simple `R`-module `S` in the universe of `R` extends to an `R`-linear map `M →ₗ[R] S`. -/
def IsConeat (N : Submodule R M) : Prop :=
  ∀ (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S] (f : N →ₗ[R] S),
    ∃ g : M →ₗ[R] S, g ∘ₗ N.subtype = f

/-- Definitional expansion of `Submodule.IsConeat`. -/
theorem isConeat_def (N : Submodule R M) :
    IsConeat N = (∀ (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S]
      (f : N →ₗ[R] S), ∃ g : M →ₗ[R] S, g ∘ₗ N.subtype = f) := by
  rfl

/-- Characterization of `Submodule.IsConeat` via simple-module extensions. -/
@[grind =]
theorem isConeat_iff {N : Submodule R M} :
    IsConeat N ↔ ∀ (S : Type u) [AddCommGroup S] [Module R S] [IsSimpleModule R S]
      (f : N →ₗ[R] S), ∃ g : M →ₗ[R] S, g ∘ₗ N.subtype = f := by
  rfl

/-- A coneat submodule extends every `R`-linear map into a simple module in any universe. -/
theorem IsConeat.exists_extend {N : Submodule R M} (hN : IsConeat N)
    {S : Type w} [AddCommGroup S] [Module R S] [IsSimpleModule R S] (f : N →ₗ[R] S) :
    ∃ g : M →ₗ[R] S, g ∘ₗ N.subtype = f := by
  obtain ⟨m, hm, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule R S›
  have : IsSimpleModule R (R ⧸ m) := isSimpleModule_iff_isCoatom.mpr hm.out
  obtain ⟨g, hg⟩ := hN (R ⧸ m) (e.toLinearMap ∘ₗ f)
  refine ⟨e.symm.toLinearMap ∘ₗ g, LinearMap.ext fun x ↦ ?_⟩
  simpa [LinearMap.comp_assoc] using congrArg e.symm (LinearMap.congr_fun hg x)

/-- Universe-polymorphic characterization of `Submodule.IsConeat` via simple modules in
`Type (max u w)`. -/
theorem isConeat_iff_univ {N : Submodule R M} :
    IsConeat N ↔
      ∀ (S : Type (max u w)) [AddCommGroup S] [Module R S] [IsSimpleModule R S]
        (f : N →ₗ[R] S), ∃ g : M →ₗ[R] S, g ∘ₗ N.subtype = f := by
  refine ⟨fun hN S _ _ _ f ↦ hN.exists_extend f, fun H S _ _ _ f ↦ ?_⟩
  let e : ULift.{w} S ≃ₗ[R] S := ULift.moduleEquiv
  have : IsSimpleModule R (ULift.{w} S) := (LinearEquiv.isSimpleModule_iff e).mpr ‹_›
  obtain ⟨g, hg⟩ := H (ULift.{w} S) (e.symm.toLinearMap ∘ₗ f)
  refine ⟨e.toLinearMap ∘ₗ g, LinearMap.ext fun x ↦ ?_⟩
  simpa using congrArg e (LinearMap.congr_fun hg x)

/-- Every direct summand of a left `R`-module is coneat. -/
theorem IsConeat.of_isCompl {N K : Submodule R M} (hNK : IsCompl N K) : IsConeat N :=
  fun _ _ _ _ f ↦ ⟨f ∘ₗ N.projectionOnto K hNK,
    LinearMap.ext fun x ↦ congrArg f (Submodule.projectionOnto_apply_left hNK x)⟩

/-- The zero submodule is coneat. -/
@[simp]
theorem isConeat_bot : IsConeat (⊥ : Submodule R M) :=
  IsConeat.of_isCompl isCompl_bot_top

/-- The whole module is coneat in itself. -/
@[simp]
theorem isConeat_top : IsConeat (⊤ : Submodule R M) :=
  IsConeat.of_isCompl isCompl_top_bot

/-- Transport along a linear equivalence preserves and reflects `Submodule.IsConeat`. -/
@[simp]
theorem isConeat_map_equiv_iff {M₂ : Type w} [AddCommGroup M₂] [Module R M₂]
    {N : Submodule R M} (e : M ≃ₗ[R] M₂) :
    IsConeat (N.map (e : M →ₗ[R] M₂)) ↔ IsConeat N := by
  let eN : N ≃ₗ[R] N.map (e : M →ₗ[R] M₂) := N.equivMapOfInjective (e : M →ₗ[R] M₂) e.injective
  refine ⟨fun h S _ _ _ f ↦ ?_, fun h S _ _ _ f ↦ ?_⟩
  · obtain ⟨g, hg⟩ := h.exists_extend (f ∘ₗ eN.symm.toLinearMap)
    refine ⟨g ∘ₗ (e : M →ₗ[R] M₂), LinearMap.ext fun x ↦ ?_⟩
    have hx := LinearMap.congr_fun hg (eN x)
    simpa [eN] using hx
  · obtain ⟨g, hg⟩ := h.exists_extend (f ∘ₗ eN.toLinearMap)
    refine ⟨g ∘ₗ (e.symm : M₂ →ₗ[R] M), LinearMap.ext fun y ↦ ?_⟩
    obtain ⟨x, rfl⟩ := eN.surjective y
    have hx := LinearMap.congr_fun hg x
    simpa [eN] using hx

end Coneat

/-! ### 2. Coclosed submodules and comparison with coneat submodules -/

section Coclosed
universe u v w

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- A submodule `N` of `M` is **coclosed** in `M` if whenever `K ≤ N` and `N.map K.mkQ` is
superfluous in `M ⧸ K`, one has `K = N`. -/
def IsCoclosed (N : Submodule R M) : Prop :=
  ∀ K : Submodule R M, K ≤ N → IsSuperfluous (N.map K.mkQ) → K = N

/-- Definitional expansion of `Submodule.IsCoclosed`. -/
theorem isCoclosed_def (N : Submodule R M) :
    IsCoclosed N = (∀ K : Submodule R M, K ≤ N → IsSuperfluous (N.map K.mkQ) → K = N) := by
  rfl

/-- Characterization of `Submodule.IsCoclosed`: `N` admits no proper submodule `K < N` with `N / K`
superfluous in `M / K`. -/
@[grind =]
theorem isCoclosed_iff {N : Submodule R M} :
    IsCoclosed N ↔ ∀ K : Submodule R M, K ≤ N → IsSuperfluous (N.map K.mkQ) → K = N := by
  rfl

/-- Every direct summand of a left `R`-module is coclosed. -/
theorem IsCoclosed.of_isCompl {N K : Submodule R M} (hNK : IsCompl N K) : IsCoclosed N := by
  intro L hLN hsup
  have hmap_top : N.map L.mkQ ⊔ K.map L.mkQ = ⊤ := by
    rw [← Submodule.map_sup, hNK.sup_eq_top, Submodule.map_top,
      LinearMap.range_eq_top.mpr L.mkQ_surjective]
  have hK_top : K.map L.mkQ = ⊤ := hsup.eq_top_of_sup_eq_top hmap_top
  refine le_antisymm hLN fun x hxN ↦ ?_
  have hx_mem : L.mkQ x ∈ K.map L.mkQ := hK_top ▸ Submodule.mem_top
  obtain ⟨k, hkK, hkx⟩ := hx_mem
  have hsub : x - k ∈ L := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub,
      ← L.mkQ_apply, ← L.mkQ_apply, hkx, sub_self]
  have hkN : k ∈ N := by
    have heq : k = x - (x - k) := by abel
    rw [heq]
    exact sub_mem hxN (hLN hsub)
  have hk0 : k = 0 := Submodule.disjoint_def.mp hNK.disjoint k hkN hkK
  simpa [hk0] using hsub

/-- The zero submodule is coclosed. -/
@[simp]
theorem isCoclosed_bot : IsCoclosed (⊥ : Submodule R M) :=
  IsCoclosed.of_isCompl isCompl_bot_top

/-- The whole module is coclosed in itself. -/
@[simp]
theorem isCoclosed_top : IsCoclosed (⊤ : Submodule R M) :=
  IsCoclosed.of_isCompl isCompl_top_bot

private lemma isCoclosed_map_of_equiv {M₂ : Type w} [AddCommGroup M₂] [Module R M₂]
    {N : Submodule R M} (e : M ≃ₗ[R] M₂) (hN : IsCoclosed N) :
    IsCoclosed (N.map (e : M →ₗ[R] M₂)) := by
  intro K₂ hK₂N hsup₂
  let K : Submodule R M := K₂.map (e.symm : M₂ →ₗ[R] M)
  have hKe : K.map (e : M →ₗ[R] M₂) = K₂ := by ext y; simp [K]
  let eQ : (M ⧸ K) ≃ₗ[R] (M₂ ⧸ K₂) := Submodule.Quotient.equiv K K₂ e hKe
  have hmap_eq : (N.map K.mkQ).map (eQ : (M ⧸ K) →ₗ[R] (M₂ ⧸ K₂)) =
      (N.map (e : M →ₗ[R] M₂)).map K₂.mkQ := by
    ext z
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, Submodule.mkQ_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨q, ⟨x, hxN, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hxN, rfl⟩, Submodule.Quotient.equiv_apply K K₂ e hKe (K.mkQ x)⟩
    · rintro ⟨y, ⟨x, hxN, rfl⟩, rfl⟩
      exact ⟨K.mkQ x, ⟨x, hxN, rfl⟩, (Submodule.Quotient.equiv_apply K K₂ e hKe (K.mkQ x)).symm⟩
  have hsup : IsSuperfluous (N.map K.mkQ) := by
    rwa [← isSuperfluous_map_equiv_iff eQ, hmap_eq]
  have hKN : K ≤ N := by
    intro x hxK
    obtain ⟨y, hyK₂, rfl⟩ := hxK
    obtain ⟨z, hzN, hzy⟩ := hK₂N hyK₂
    simpa [← hzy] using hzN
  have heq : K = N := hN K hKN hsup
  rw [← hKe, heq]

/-- Transport along a linear equivalence preserves and reflects `Submodule.IsCoclosed`. -/
@[simp]
theorem isCoclosed_map_equiv_iff {M₂ : Type w} [AddCommGroup M₂] [Module R M₂]
    {N : Submodule R M} (e : M ≃ₗ[R] M₂) :
    IsCoclosed (N.map (e : M →ₗ[R] M₂)) ↔ IsCoclosed N := by
  refine ⟨fun h ↦ ?_, isCoclosed_map_of_equiv e⟩
  have h' := isCoclosed_map_of_equiv e.symm h
  have hN : (N.map (e : M →ₗ[R] M₂)).map (e.symm : M₂ →ₗ[R] M) = N := by ext x; simp
  rwa [hN] at h'

/-- Every coclosed submodule is coneat. -/
theorem IsCoclosed.isConeat {N : Submodule R M} (hN : IsCoclosed N) : IsConeat N := by
  intro S _ _ _ f
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf]⟩
  let K : Submodule R M := (LinearMap.ker f).map N.subtype
  have hKN : K ≤ N := Submodule.map_subtype_le N _
  have hK_ne : K ≠ N := by
    intro hEq
    apply hf
    ext ⟨x, hxN⟩
    have hxK : x ∈ K := hEq ▸ hxN
    obtain ⟨⟨y, hyN⟩, hyker, hyx⟩ := hxK
    have hy_eq : (⟨y, hyN⟩ : N) = ⟨x, hxN⟩ := Subtype.ext hyx
    rw [← hy_eq]
    exact LinearMap.mem_ker.mp hyker
  have hnot_sup : ¬ IsSuperfluous (N.map K.mkQ) := fun hsup ↦ hK_ne (hN K hKN hsup)
  rw [isSuperfluous_iff] at hnot_sup
  push Not at hnot_sup
  obtain ⟨U, hNU, hU_ne⟩ := hnot_sup
  let qN : N →ₗ[R] N.map K.mkQ :=
    (K.mkQ ∘ₗ N.subtype).codRestrict (N.map K.mkQ) fun x ↦ Submodule.mem_map_of_mem x.2
  have hqN_surj : Function.Surjective qN := by
    rintro ⟨y, x, hxN, rfl⟩
    exact ⟨⟨x, hxN⟩, rfl⟩
  have hker_eq : LinearMap.ker qN = LinearMap.ker f := by
    ext x
    rw [LinearMap.mem_ker, LinearMap.mem_ker, Subtype.ext_iff]
    change K.mkQ x.1 = 0 ↔ f x = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨fun ⟨y, hyker, hyx⟩ ↦ Subtype.ext hyx ▸ hyker, fun hx ↦ ⟨x, hx, rfl⟩⟩
  have hf_surj : Function.Surjective f := LinearMap.surjective_of_ne_zero hf
  let e : N.map K.mkQ ≃ₗ[R] S :=
    (qN.quotKerEquivOfSurjective hqN_surj).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker_eq).trans (f.quotKerEquivOfSurjective hf_surj))
  have he_apply (x : N) : e (qN x) = f x := by
    have hsymm : (qN.quotKerEquivOfSurjective hqN_surj).symm (qN x) = Submodule.Quotient.mk x :=
      (qN.quotKerEquivOfSurjective hqN_surj).symm_apply_eq.mpr
        (LinearMap.quotKerEquivOfSurjective_apply_mk qN hqN_surj x).symm
    change (f.quotKerEquivOfSurjective hf_surj)
      (Submodule.quotEquivOfEq _ _ hker_eq ((qN.quotKerEquivOfSurjective hqN_surj).symm (qN x))) =
      f x
    rw [hsymm, Submodule.quotEquivOfEq_mk]
    exact LinearMap.quotKerEquivOfSurjective_apply_mk f hf_surj x
  have : IsSimpleModule R (N.map K.mkQ) := IsSimpleModule.congr e
  have hatom : IsAtom (N.map K.mkQ) := isSimpleModule_iff_isAtom.mp ‹_›
  have hdisj : Disjoint (N.map K.mkQ) U := by
    rw [disjoint_iff]
    rcases hatom.le_iff.mp (inf_le_left : N.map K.mkQ ⊓ U ≤ N.map K.mkQ) with hbot | htop
    · exact hbot
    · exfalso
      have hle : N.map K.mkQ ≤ U := inf_eq_left.mp htop
      exact hU_ne (by simpa [sup_eq_right.mpr hle] using hNU)
  have hcompl : IsCompl (N.map K.mkQ) U := ⟨hdisj, codisjoint_iff.mpr hNU⟩
  refine ⟨e.toLinearMap ∘ₗ (N.map K.mkQ).projectionOnto U hcompl ∘ₗ K.mkQ,
    LinearMap.ext fun x ↦ ?_⟩
  change e ((N.map K.mkQ).projectionOnto U hcompl (K.mkQ x.1)) = f x
  rw [Submodule.projectionOnto_apply_of_mem_left hcompl (Submodule.mem_map_of_mem x.2)]
  exact he_apply x

/-- Every finitely generated coneat submodule is coclosed. -/
theorem IsConeat.isCoclosed_of_fg {N : Submodule R M} (hN : IsConeat N) (hfg : N.FG) :
    IsCoclosed N := by
  intro K hKN hsup
  by_contra hne
  let Q : Submodule R (M ⧸ K) := N.map K.mkQ
  have hQ_ne : Q ≠ ⊥ := by
    intro hbot
    apply hne
    refine le_antisymm hKN fun x hxN ↦ ?_
    have hmem : K.mkQ x ∈ Q := Submodule.mem_map_of_mem hxN
    rwa [hbot, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hmem
  have : Module.Finite R Q := Module.Finite.of_fg (hfg.map K.mkQ)
  have : Nontrivial Q := Submodule.nontrivial_iff_ne_bot.mpr hQ_ne
  obtain ⟨m₀, hm₀, -⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R Q)).resolve_left bot_ne_top
  let S := Q ⧸ m₀
  have : IsSimpleModule R S := isSimpleModule_iff_isCoatom.mpr hm₀
  have : Nontrivial S := IsSimpleModule.nontrivial R S
  let qN : N →ₗ[R] Q :=
    (K.mkQ ∘ₗ N.subtype).codRestrict Q fun x ↦ Submodule.mem_map_of_mem x.2
  let f : N →ₗ[R] S := m₀.mkQ ∘ₗ qN
  obtain ⟨g, hg⟩ := hN.exists_extend f
  have hK_ker : K ≤ LinearMap.ker g := fun x hxK ↦ by
    rw [LinearMap.mem_ker]
    have hxN : x ∈ N := hKN hxK
    have hgx := LinearMap.congr_fun hg ⟨x, hxN⟩
    simp only [LinearMap.comp_apply, Submodule.coe_subtype] at hgx
    change g x = m₀.mkQ (qN ⟨x, hxN⟩) at hgx
    have hq0 : qN ⟨x, hxN⟩ = 0 := Subtype.ext (by
      simpa [qN, Submodule.mkQ_apply] using (Submodule.Quotient.mk_eq_zero K).mpr hxK)
    rw [hgx, hq0, map_zero]
  let gbar : (M ⧸ K) →ₗ[R] S := K.liftQ g hK_ker
  have hsup_top : Q ⊔ LinearMap.ker gbar = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨q, hq⟩ := m₀.mkQ_surjective (gbar y)
    obtain ⟨x, hxN, hxq⟩ := q.2
    have hgbar_q : gbar q = m₀.mkQ q := by
      have hqx : q = qN ⟨x, hxN⟩ := Subtype.ext hxq.symm
      rw [← hxq]
      change gbar (K.mkQ x) = m₀.mkQ q
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
      have hgx := LinearMap.congr_fun hg ⟨x, hxN⟩
      rw [hqx]
      exact hgx
    have hsub : y - (q : M ⧸ K) ∈ LinearMap.ker gbar := by
      rw [LinearMap.mem_ker, map_sub, hgbar_q, hq, sub_self]
    have hy : y = (q : M ⧸ K) + (y - (q : M ⧸ K)) := by abel
    rw [hy]
    exact Submodule.add_mem_sup q.2 hsub
  have hker_top : LinearMap.ker gbar = ⊤ := hsup.eq_top_of_sup_eq_top hsup_top
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  obtain ⟨q, hq⟩ := m₀.mkQ_surjective s
  obtain ⟨x, hxN, hxq⟩ := q.2
  have hgbar_0 : gbar (q : M ⧸ K) = 0 :=
    LinearMap.mem_ker.mp (hker_top ▸ Submodule.mem_top)
  rw [← hxq, Submodule.mkQ_apply, Submodule.liftQ_apply] at hgbar_0
  apply hs
  rw [← hq, show q = qN ⟨x, hxN⟩ from Subtype.ext hxq.symm]
  change f ⟨x, hxN⟩ = 0
  rw [← LinearMap.congr_fun hg ⟨x, hxN⟩]
  exact hgbar_0

/-- On a finitely generated submodule `N` (`N.FG`), coneatness and coclosedness coincide. -/
theorem isConeat_iff_isCoclosed_of_fg {N : Submodule R M} (hfg : N.FG) :
    IsConeat N ↔ IsCoclosed N :=
  ⟨fun h ↦ h.isCoclosed_of_fg hfg, IsCoclosed.isConeat⟩

end Coclosed

end Submodule

/-! ### 3. Retractable and coretractable modules -/

section RetractableCoretractable

namespace Module

section Retractable
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Characterization of `Module.IsRetractable` via nonzero `R`-linear maps `M →ₗ[R] K` into every
nonzero submodule `K ≤ M`. -/
theorem isRetractable_iff_exists_linearMap_ne_zero :
    _root_.Module.IsRetractable R M ↔ ∀ K : Submodule R M, K ≠ ⊥ → ∃ f : M →ₗ[R] K, f ≠ 0 := by
  rw [_root_.Module.isRetractable_iff]
  refine forall₂_congr fun K _ ↦ ⟨fun ⟨ψ, hψ, hle⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · refine ⟨ψ.codRestrict K fun m ↦ hle ⟨m, rfl⟩, fun h0 ↦ hψ <| LinearMap.ext fun m ↦ ?_⟩
    exact congrArg Subtype.val (LinearMap.congr_fun h0 m)
  · refine ⟨K.subtype ∘ₗ f, fun h0 ↦ hf <| LinearMap.ext fun m ↦ Subtype.ext ?_, ?_⟩
    · exact LinearMap.congr_fun h0 m
    · rintro _ ⟨m, rfl⟩
      exact (f m).2

end Retractable

section Coretractable
variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Characterization of `PaperLib.Module.IsCoretractable` via existence of nonzero maps out of
proper quotients `M ⧸ K`. -/
theorem isCoretractable_iff_exists_ne_zero :
    IsCoretractable R M ↔ ∀ K : Submodule R M, K ≠ ⊤ → ∃ f : (M ⧸ K) →ₗ[R] M, f ≠ 0 := by
  rw [Module.isCoretractable_iff]
  refine forall₂_congr fun K _ ↦ ?_
  exact ⟨fun _ ↦ exists_ne 0, fun ⟨f, hf⟩ ↦ nontrivial_of_ne f 0 hf⟩

end Coretractable

end Module

namespace LinearEquiv

private lemma isRetractable_of_equiv {R M M₂ : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup M₂] [Module R M₂]
    (e : M ≃ₗ[R] M₂) (hM : _root_.Module.IsRetractable R M) :
    _root_.Module.IsRetractable R M₂ := by
  rw [Module.isRetractable_iff_exists_linearMap_ne_zero] at hM ⊢
  intro K₂ hK₂
  let K : Submodule R M := K₂.map (e.symm : M₂ →ₗ[R] M)
  have hK_ne : K ≠ ⊥ := by
    intro hbot
    apply hK₂
    have hmap : K.map (e : M →ₗ[R] M₂) = K₂ := by ext y; simp [K]
    rw [← hmap, hbot, Submodule.map_bot]
  obtain ⟨f, hf⟩ := hM K hK_ne
  let eK : K ≃ₗ[R] K₂ := (K₂.equivMapOfInjective (e.symm : M₂ →ₗ[R] M) e.symm.injective).symm
  refine ⟨eK.toLinearMap ∘ₗ f ∘ₗ (e.symm : M₂ →ₗ[R] M), fun h0 ↦ hf ?_⟩
  ext x
  have hx := congrArg eK.symm (LinearMap.congr_fun h0 (e x))
  simpa using hx

/-- An `R`-linear equivalence preserves and reflects `Module.IsRetractable`. -/
theorem isRetractable_iff {R M M₂ : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup M₂] [Module R M₂]
    (e : M ≃ₗ[R] M₂) : _root_.Module.IsRetractable R M ↔ _root_.Module.IsRetractable R M₂ :=
  ⟨isRetractable_of_equiv e, isRetractable_of_equiv e.symm⟩

private lemma isCoretractable_of_equiv {R M M₂ : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup M₂] [Module R M₂]
    (e : M ≃ₗ[R] M₂) (hM : Module.IsCoretractable R M) : Module.IsCoretractable R M₂ := by
  rw [Module.isCoretractable_iff_exists_ne_zero]
  intro K₂ hK₂
  let K : Submodule R M := K₂.map (e.symm : M₂ →ₗ[R] M)
  have hKe : K.map (e : M →ₗ[R] M₂) = K₂ := by ext y; simp [K]
  have hK_ne : K ≠ ⊤ := by
    intro htop
    apply hK₂
    rw [← hKe, htop, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
  obtain ⟨f, hf⟩ := (Module.isCoretractable_iff_exists_ne_zero.mp hM) K hK_ne
  let eQ : (M ⧸ K) ≃ₗ[R] (M₂ ⧸ K₂) := Submodule.Quotient.equiv K K₂ e hKe
  refine ⟨(e : M →ₗ[R] M₂) ∘ₗ f ∘ₗ eQ.symm.toLinearMap, fun h0 ↦ hf ?_⟩
  ext q
  have hq := congrArg e.symm (LinearMap.congr_fun h0 (eQ (K.mkQ q)))
  simpa [eQ] using hq

/-- An `R`-linear equivalence preserves and reflects `PaperLib.Module.IsCoretractable`. -/
theorem isCoretractable_iff {R M M₂ : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup M₂] [Module R M₂]
    (e : M ≃ₗ[R] M₂) : Module.IsCoretractable R M ↔ Module.IsCoretractable R M₂ :=
  ⟨isCoretractable_of_equiv e, isCoretractable_of_equiv e.symm⟩

end LinearEquiv

end RetractableCoretractable

/-! ### 4. Max-projective modules -/

section MaxProjective

namespace Module
section DefAndBasic
variable (R M : Type*) [Ring R] [AddCommGroup M] [Module R M]

/-- A left `R`-module `M` is **max-projective** if every `R`-linear map `M →ₗ[R] (R ⧸ m)` into a
simple cyclic quotient (for `m : Ideal R` maximal) lifts along `m.mkQ` to `M →ₗ[R] R`. -/
class IsMaxProjective : Prop where
  /-- Every linear map `M →ₗ[R] (R ⧸ m)` with `m` maximal lifts to `M →ₗ[R] R`. -/
  exists_lift : ∀ (m : Ideal R), m.IsMaximal → ∀ f : M →ₗ[R] (R ⧸ m),
    ∃ g : M →ₗ[R] R, m.mkQ ∘ₗ g = f

variable {R M}

/-- Characterization of `PaperLib.Module.IsMaxProjective` via lifting along `m.mkQ` for maximal
left ideals `m`. -/
@[grind =]
theorem isMaxProjective_iff :
    IsMaxProjective R M ↔
      ∀ (m : Ideal R), m.IsMaximal → ∀ f : M →ₗ[R] (R ⧸ m),
        ∃ g : M →ₗ[R] R, m.mkQ ∘ₗ g = f :=
  ⟨fun h ↦ h.exists_lift, fun h ↦ ⟨h⟩⟩

variable (R M) in
/-- Definitional expansion of `PaperLib.Module.IsMaxProjective`. -/
theorem isMaxProjective_def :
    IsMaxProjective R M =
      (∀ (m : Ideal R), m.IsMaximal → ∀ f : M →ₗ[R] (R ⧸ m),
        ∃ g : M →ₗ[R] R, m.mkQ ∘ₗ g = f) :=
  propext isMaxProjective_iff

/-- Every projective left `R`-module is max-projective. -/
instance Projective.toIsMaxProjective [_root_.Module.Projective R M] : IsMaxProjective R M where
  exists_lift m _ f := _root_.Module.projective_lifting_property m.mkQ f m.mkQ_surjective

end DefAndBasic

section SimpleLifting
universe u v w w₁ w₂

variable {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]

/-- A max-projective module lifts every map into a simple `R`-module `S` along any surjective
`R`-linear map `p : A →ₗ[R] S` across arbitrary universes. -/
theorem IsMaxProjective.exists_lift_of_surjective [IsMaxProjective R M]
    {A : Type w₁} {S : Type w₂} [AddCommGroup A] [Module R A]
    [AddCommGroup S] [Module R S] [IsSimpleModule R S]
    {p : A →ₗ[R] S} (hp : Function.Surjective p) (f : M →ₗ[R] S) :
    ∃ g : M →ₗ[R] A, p ∘ₗ g = f := by
  have := IsSimpleModule.nontrivial R S
  obtain ⟨s, hs⟩ := exists_ne (0 : S)
  obtain ⟨a, ha⟩ := hp s
  let q : R →ₗ[R] S := p ∘ₗ LinearMap.toSpanSingleton R A a
  have hq_ne : q ≠ 0 := fun h ↦ hs (by simpa [q, ha] using LinearMap.congr_fun h 1)
  have hq_surj : Function.Surjective q := LinearMap.surjective_of_ne_zero hq_ne
  have hm : Ideal.IsMaximal (LinearMap.ker q) :=
    Ideal.isMaximal_def.mpr (LinearMap.isCoatom_ker_of_surjective hq_surj)
  let e : (R ⧸ LinearMap.ker q) ≃ₗ[R] S := q.quotKerEquivOfSurjective hq_surj
  obtain ⟨h, hh⟩ := IsMaxProjective.exists_lift (LinearMap.ker q) hm (e.symm.toLinearMap ∘ₗ f)
  refine ⟨LinearMap.toSpanSingleton R A a ∘ₗ h, LinearMap.ext fun x ↦ ?_⟩
  have hqx : q (h x) = f x := by
    have hx := congrArg e (LinearMap.congr_fun hh x)
    simpa [e] using hx
  simpa [q] using hqx

/-- **Simple-module characterization of max-projectivity**: `M` is max-projective iff every linear
map from `M` into a simple `R`-module `S` lifts along every surjection `p : A →ₗ[R] S` in
`Type (max u w)`. -/
theorem isMaxProjective_iff_forall_isSimpleModule :
    IsMaxProjective R M ↔
      ∀ (A S : Type (max u w)) [AddCommGroup A] [Module R A]
        [AddCommGroup S] [Module R S] [IsSimpleModule R S]
        (p : A →ₗ[R] S) (f : M →ₗ[R] S),
        Function.Surjective p → ∃ g : M →ₗ[R] A, p ∘ₗ g = f := by
  refine ⟨fun _ A S _ _ _ _ _ p f hp ↦ IsMaxProjective.exists_lift_of_surjective hp f,
    fun H ↦ ⟨fun m hm f ↦ ?_⟩⟩
  have : IsSimpleModule R (R ⧸ m) := isSimpleModule_iff_isCoatom.mpr hm.out
  let eA : ULift.{w} R ≃ₗ[R] R := ULift.moduleEquiv
  let eS : ULift.{w} (R ⧸ m) ≃ₗ[R] (R ⧸ m) := ULift.moduleEquiv
  have : IsSimpleModule R (ULift.{w} (R ⧸ m)) := (_root_.LinearEquiv.isSimpleModule_iff eS).mpr ‹_›
  let p : ULift.{w} R →ₗ[R] ULift.{w} (R ⧸ m) :=
    eS.symm.toLinearMap ∘ₗ m.mkQ ∘ₗ eA.toLinearMap
  have hp : Function.Surjective p :=
    eS.symm.surjective.comp (m.mkQ_surjective.comp eA.surjective)
  obtain ⟨g, hg⟩ := H (ULift.{w} R) (ULift.{w} (R ⧸ m)) p (eS.symm.toLinearMap ∘ₗ f) hp
  refine ⟨eA.toLinearMap ∘ₗ g, LinearMap.ext fun x ↦ ?_⟩
  have hx := congrArg eS (LinearMap.congr_fun hg x)
  simpa [p, eS] using hx

end SimpleLifting

section Permanence
variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Any linear retract of a max-projective left `R`-module is max-projective. -/
theorem IsMaxProjective.of_leftInverse [IsMaxProjective R M]
    (s : N →ₗ[R] M) (r : M →ₗ[R] N) (hrs : r ∘ₗ s = LinearMap.id) : IsMaxProjective R N where
  exists_lift m hm f := by
    obtain ⟨g, hg⟩ := IsMaxProjective.exists_lift m hm (f ∘ₗ r)
    refine ⟨g ∘ₗ s, LinearMap.ext fun x ↦ ?_⟩
    have hx := LinearMap.congr_fun hg (s x)
    have hrsx : r (s x) = x := LinearMap.congr_fun hrs x
    simpa [hrsx] using hx

/-- Every direct summand of a max-projective left `R`-module is max-projective. -/
theorem IsMaxProjective.of_isCompl [IsMaxProjective R M] {D K : Submodule R M}
    (hDK : IsCompl D K) : IsMaxProjective R D :=
  IsMaxProjective.of_leftInverse D.subtype (D.projectionOnto K hDK)
    (LinearMap.ext (Submodule.projectionOnto_apply_left hDK))

/-- Binary direct products of max-projective left `R`-modules are max-projective. -/
instance IsMaxProjective.prod [IsMaxProjective R M] [IsMaxProjective R N] :
    IsMaxProjective R (M × N) where
  exists_lift m hm f := by
    obtain ⟨g₁, hg₁⟩ := IsMaxProjective.exists_lift m hm (f ∘ₗ LinearMap.inl R M N)
    obtain ⟨g₂, hg₂⟩ := IsMaxProjective.exists_lift m hm (f ∘ₗ LinearMap.inr R M N)
    refine ⟨LinearMap.coprod g₁ g₂, ?_⟩
    rw [LinearMap.comp_coprod, hg₁, hg₂, ← LinearMap.comp_coprod, LinearMap.coprod_inl_inr,
      LinearMap.comp_id]

/-- Finite indexed products of max-projective left `R`-modules are max-projective. -/
instance IsMaxProjective.pi {ι : Type*} [Finite ι] {F : ι → Type*}
    [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] [∀ i, IsMaxProjective R (F i)] :
    IsMaxProjective R (∀ i, F i) where
  exists_lift m hm f := by
    classical
    let _ := Fintype.ofFinite ι
    choose g hg using fun i ↦ IsMaxProjective.exists_lift m hm (f ∘ₗ LinearMap.single R F i)
    refine ⟨∑ i : ι, g i ∘ₗ LinearMap.proj i, LinearMap.ext fun x ↦ ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply, map_sum]
    have hterm (i : ι) : m.mkQ (g i (x i)) = f (Pi.single i (x i)) := by
      simpa [LinearMap.single_apply] using LinearMap.congr_fun (hg i) (x i)
    simp_rw [hterm, ← map_sum, Finset.univ_sum_single]

section DirectSumPermanence
open scoped DirectSum

/-- Arbitrary direct sums of max-projective left `R`-modules are max-projective. -/
instance IsMaxProjective.directSum {ι : Type*} {F : ι → Type*}
    [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)] [∀ i, IsMaxProjective R (F i)] :
    IsMaxProjective R (⨁ i, F i) where
  exists_lift m hm f := by
    classical
    choose g hg using fun i ↦ IsMaxProjective.exists_lift m hm (f ∘ₗ DirectSum.lof R ι F i)
    refine ⟨DirectSum.toModule R ι R g, ?_⟩
    ext i x
    simpa [DirectSum.toModule_lof] using LinearMap.congr_fun (hg i) x

end DirectSumPermanence

end Permanence

section JacobsonLift

/-- **Jacobson-radical lifting for max-projective modules**: if `R ⧸ Ring.jacobson R` is a
semisimple ring and `M` is max-projective over `R`, then every `R`-linear map
`f : M →ₗ[R] (R ⧸ Ring.jacobson R)` lifts along `(Ring.jacobson R).mkQ` to `M →ₗ[R] R`. -/
theorem IsMaxProjective.exists_comp_mkQ_jacobson_eq {R : Type*} [Ring R]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] {M : Type*} [AddCommGroup M] [Module R M]
    [IsMaxProjective R M] (f : M →ₗ[R] (R ⧸ Ring.jacobson R)) :
    ∃ g : M →ₗ[R] R, (Ring.jacobson R).mkQ ∘ₗ g = f := by
  let J := Ring.jacobson R
  let π : R →+* R ⧸ J := Ideal.Quotient.mk J
  have : RingHomSurjective π := ⟨Ideal.Quotient.mk_surjective⟩
  let ιQ : (R ⧸ J) →ₛₗ[π] (R ⧸ J) := { AddMonoidHom.id (R ⧸ J) with map_smul' := fun _ _ ↦ rfl }
  have hss : IsSemisimpleModule R (R ⧸ J) :=
    (ιQ.isSemisimpleModule_iff_of_bijective Function.bijective_id).mpr inferInstance
  have hfin : _root_.Module.Finite R (R ⧸ J) := _root_.Module.Finite.quotient R J
  obtain ⟨n, m, hm, ⟨e⟩⟩ := IsSemisimpleModule.exists_linearEquiv_pi_quotient (R := R) (R ⧸ J)
  choose g hg using fun i : Fin n ↦
    IsMaxProjective.exists_lift (m i) (hm i) ((LinearMap.proj i ∘ₗ e.toLinearMap) ∘ₗ f)
  let u (i : Fin n) : (R ⧸ m i) →ₗ[R] (R ⧸ J) :=
    e.symm.toLinearMap ∘ₗ LinearMap.single R (fun j ↦ R ⧸ m j) i
  have ha_ex (i : Fin n) : ∃ a : R, J.mkQ a = u i ((m i).mkQ 1) :=
    J.mkQ_surjective (u i ((m i).mkQ 1))
  choose a ha using ha_ex
  refine ⟨∑ i : Fin n, LinearMap.toSpanSingleton R R (a i) ∘ₗ g i, LinearMap.ext fun x ↦ ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.toSpanSingleton_apply, map_sum,
    map_smul]
  have hterm (i : Fin n) : g i x • J.mkQ (a i) = e.symm (Pi.single i (e (f x) i)) := by
    rw [ha i, ← (u i).map_smul, ← (m i).mkQ.map_smul, smul_eq_mul, mul_one]
    have hgi : (m i).mkQ (g i x) = e (f x) i := LinearMap.congr_fun (hg i) x
    change u i ((m i).mkQ (g i x)) = _
    rw [hgi]
    rfl
  have hsum : (∑ i : Fin n, g i x • J.mkQ (a i)) =
      ∑ i : Fin n, e.symm (Pi.single i (e (f x) i)) :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hsum, ← map_sum, Finset.univ_sum_single, e.symm_apply_apply]

end JacobsonLift

end Module

/-- An `R`-linear equivalence preserves and reflects `PaperLib.Module.IsMaxProjective`. -/
theorem LinearEquiv.isMaxProjective_iff {R M M₂ : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup M₂] [Module R M₂]
    (e : M ≃ₗ[R] M₂) : Module.IsMaxProjective R M ↔ Module.IsMaxProjective R M₂ :=
  ⟨fun _ ↦ Module.IsMaxProjective.of_leftInverse e.symm.toLinearMap e.toLinearMap
    (LinearMap.ext e.apply_symm_apply),
   fun _ ↦ Module.IsMaxProjective.of_leftInverse e.toLinearMap e.symm.toLinearMap
    (LinearMap.ext e.symm_apply_apply)⟩

end MaxProjective

/-! ### 5. Concrete nontrivial positive and negative witnesses -/

section Witnesses

private def halfTwoInt : _root_.Submodule.span ℤ {(2 : ℤ)} →ₗ[ℤ] ZMod 2 where
  toFun x := (((x : ℤ) / 2 : ℤ) : ZMod 2)
  map_add' x y := by
    obtain ⟨a, ha⟩ := _root_.Submodule.mem_span_singleton.mp x.2
    obtain ⟨b, hb⟩ := _root_.Submodule.mem_span_singleton.mp y.2
    change ((((x : ℤ) + (y : ℤ)) / 2 : ℤ) : ZMod 2) =
      (((x : ℤ) / 2 : ℤ) : ZMod 2) + (((y : ℤ) / 2 : ℤ) : ZMod 2)
    rw [← ha, ← hb]
    simp only [smul_eq_mul, mul_comm _ (2 : ℤ)]
    rw [← mul_add, Int.mul_ediv_cancel_left _ (by decide),
      Int.mul_ediv_cancel_left _ (by decide), Int.mul_ediv_cancel_left _ (by decide), Int.cast_add]
  map_smul' r x := by
    obtain ⟨a, ha⟩ := _root_.Submodule.mem_span_singleton.mp x.2
    change (((r * (x : ℤ)) / 2 : ℤ) : ZMod 2) = (r : ℤ) • (((x : ℤ) / 2 : ℤ) : ZMod 2)
    rw [← ha]
    simp only [smul_eq_mul, mul_comm _ (2 : ℤ)]
    rw [← mul_assoc, mul_comm r 2, mul_assoc, Int.mul_ediv_cancel_left _ (by decide),
      Int.mul_ediv_cancel_left _ (by decide), Int.cast_mul, zsmul_eq_mul]

private lemma isSimpleModule_int_zmod_two : IsSimpleModule ℤ (ZMod 2) := by
  refine (isSimpleModule_iff ℤ (ZMod 2)).mpr ⟨fun K ↦ ?_⟩
  by_cases h1 : (1 : ZMod 2) ∈ K
  · right
    refine eq_top_iff.mpr fun x _ ↦ ?_
    fin_cases x
    · exact K.zero_mem
    · exact h1
  · left
    refine (_root_.Submodule.eq_bot_iff K).mpr fun x hx ↦ ?_
    fin_cases x
    · rfl
    · exact (h1 hx).elim

/-- Negative witness: `2ℤ ≤ ℤ` is not coneat as a `ℤ`-submodule of `ℤ`. -/
theorem Submodule.not_isConeat_two_int :
    ¬ Submodule.IsConeat (_root_.Submodule.span ℤ {(2 : ℤ)}) := by
  intro h
  have := isSimpleModule_int_zmod_two
  obtain ⟨g, hg⟩ := h (ZMod 2) halfTwoInt
  have h2 : (2 : ℤ) ∈ _root_.Submodule.span ℤ {(2 : ℤ)} :=
    _root_.Submodule.mem_span_singleton_self (2 : ℤ)
  have hhalf : halfTwoInt ⟨2, h2⟩ = (1 : ZMod 2) := by
    change (((2 : ℤ) / 2 : ℤ) : ZMod 2) = 1
    decide
  have hg2 : g 2 = (1 : ZMod 2) := by simpa [hhalf] using LinearMap.congr_fun hg ⟨2, h2⟩
  have hzero : g (2 : ℤ) = (0 : ZMod 2) := by
    rw [show (2 : ℤ) = (2 : ℤ) • (1 : ℤ) by decide, map_smul]
    generalize g 1 = y
    fin_cases y <;> decide
  exact (by decide : (1 : ZMod 2) ≠ 0) (hg2.symm.trans hzero)

/-- Negative witness: `2ℤ ≤ ℤ` is not coclosed as a `ℤ`-submodule of `ℤ`. -/
theorem Submodule.not_isCoclosed_two_int :
    ¬ Submodule.IsCoclosed (_root_.Submodule.span ℤ {(2 : ℤ)}) :=
  fun h ↦ Submodule.not_isConeat_two_int h.isConeat

/-- Positive witness: `ℤ` is retractable over `ℤ`. -/
theorem Module.isRetractable_int : _root_.Module.IsRetractable ℤ ℤ :=
  Module.isRetractable_iff_exists_linearMap_ne_zero.mpr fun K hK ↦ by
    obtain ⟨a, ha, ha0⟩ := (_root_.Submodule.ne_bot_iff K).mp hK
    refine ⟨LinearMap.toSpanSingleton ℤ K ⟨a, ha⟩, fun h0 ↦ ha0 ?_⟩
    have hx := LinearMap.congr_fun h0 1
    simp only [LinearMap.toSpanSingleton_apply, one_smul, LinearMap.zero_apply] at hx
    exact congrArg Subtype.val hx

/-- Separation witness: `ℚ` is max-projective over `ℤ` yet not projective over `ℤ`. -/
theorem Module.isMaxProjective_rat_int_and_not_projective :
    Module.IsMaxProjective ℤ ℚ ∧ ¬ _root_.Module.Projective ℤ ℚ := by
  refine ⟨⟨fun m hm f ↦ ⟨0, LinearMap.ext fun q ↦ ?_⟩⟩, fun hproj ↦ ?_⟩
  · have hm_ne : m ≠ ⊥ := by
      intro hbot
      let I : Ideal ℤ := Ideal.span {(2 : ℤ)}
      have hI_lt : I < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
        obtain ⟨c, hc⟩ :=
          Ideal.mem_span_singleton.mp (htop ▸ _root_.Submodule.mem_top : (1 : ℤ) ∈ I)
        omega
      have hbot_lt : ⊥ < I := lt_of_le_of_ne bot_le fun hbotI ↦ by
        have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := hbotI ▸ Ideal.mem_span_singleton_self (2 : ℤ)
        rw [Ideal.mem_bot] at h2
        omega
      exact hbot_lt.ne (hbot ▸ hm.eq_of_le hI_lt.ne (hbot ▸ bot_le))
    obtain ⟨n, hn, hn0⟩ := _root_.Submodule.exists_mem_ne_zero_of_ne_bot hm_ne
    have hq : q = n • ((n : ℚ)⁻¹ * q) := by
      rw [zsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hn0), one_mul]
    rw [LinearMap.comp_apply, LinearMap.zero_apply, map_zero]
    conv_rhs => rw [hq, map_smul]
    obtain ⟨r, hr⟩ := m.mkQ_surjective (f ((n : ℚ)⁻¹ * q))
    rw [← hr, _root_.Submodule.mkQ_apply, ← _root_.Submodule.Quotient.mk_smul, eq_comm,
      _root_.Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_comm n r]
    exact m.smul_mem r hn
  · obtain ⟨s, hs⟩ := _root_.Module.projective_def.mp hproj
    have hs1 : s 1 ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℚ) ≠ 0) (by simpa [h0] using (hs 1).symm)
    obtain ⟨q, hq⟩ := Finsupp.support_nonempty_iff.mpr hs1
    have hq0 : s 1 q ≠ 0 := Finsupp.mem_support_iff.mp hq
    let k : ℕ := (s 1 q).natAbs + 2
    have h1 : (1 : ℚ) = (k : ℤ) • ((k : ℚ)⁻¹) := by
      rw [zsmul_eq_mul, Int.cast_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
    have hs_eq : s 1 q = (k : ℤ) * (s ((k : ℚ)⁻¹) q) := by
      have h1' := congrArg (fun v : ℚ →₀ ℤ ↦ v q) (congrArg s h1)
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at h1'
      exact h1'
    have hdvd : k ∣ (s 1 q).natAbs := by
      refine ⟨(s ((k : ℚ)⁻¹) q).natAbs, ?_⟩
      have := congrArg Int.natAbs hs_eq
      simpa [Int.natAbs_mul] using this
    have hle : k ≤ (s 1 q).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hq0) hdvd
    omega

/-- Negative witness: `ZMod 2` is not max-projective over `ℤ`. -/
theorem Module.not_isMaxProjective_zmod_two_int : ¬ Module.IsMaxProjective ℤ (ZMod 2) := by
  intro h
  let m : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hm : m.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 ↦ ?_, fun J x hmJ hxm hxJ ↦ ?_⟩
    · obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h1
      omega
    · have h2m : (2 : ℤ) ∈ J := hmJ (Ideal.mem_span_singleton_self (2 : ℤ))
      have hmod : x % 2 = 1 := by
        have hndvd : ¬ (2 : ℤ) ∣ x := fun hd ↦ hxm (Ideal.mem_span_singleton.mpr hd)
        omega
      have heq : (1 : ℤ) = x - (x / 2) * 2 := by omega
      rw [heq]
      exact J.sub_mem hxJ (J.mul_mem_left (x / 2) h2m)
  let fAdd : ZMod 2 →+ (ℤ ⧸ m) := ZMod.lift 2 ⟨m.mkQ.toAddMonoidHom, by
    change m.mkQ ((2 : ℕ) • (1 : ℤ)) = 0
    rw [_root_.Submodule.mkQ_apply, _root_.Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton_self (2 : ℤ)⟩
  let f : ZMod 2 →ₗ[ℤ] (ℤ ⧸ m) := fAdd.toIntLinearMap
  obtain ⟨g, hg⟩ := h.exists_lift m hm f
  have h2g : (2 : ℤ) • g 1 = 0 := by
    have h2 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
    rw [← map_smul, h2, map_zero]
  have hg0 : g 1 = 0 := by
    have hmul : (2 : ℤ) * g 1 = 0 := smul_eq_mul 2 (g 1) ▸ h2g
    omega
  have hf1 : f ((1 : ℤ) : ZMod 2) = m.mkQ 1 := by
    change fAdd ((1 : ℤ) : ZMod 2) = m.mkQ 1
    simpa [fAdd] using ZMod.lift_coe 2 ⟨m.mkQ.toAddMonoidHom, _⟩ 1
  have h1m : m.mkQ 1 = 0 := by
    rw [← hf1, show ((1 : ℤ) : ZMod 2) = 1 from Int.cast_one,
      ← LinearMap.congr_fun hg 1, LinearMap.comp_apply, hg0, map_zero]
  rw [_root_.Submodule.mkQ_apply, _root_.Submodule.Quotient.mk_eq_zero] at h1m
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp h1m
  omega

end Witnesses

end PaperLib
