module

public import PaperLib.NumberTheory.GaloisCohomology.BrauerTorsionSequence
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.BaseChange
public import TauCeti.NumberTheory.LocalField.Unramified.ZHat
public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiveTerm
public import TauCeti.Topology.Algebra.Group.Profinite.ZHat.CohomologicalDimension

import Mathlib.FieldTheory.Galois.Profinite
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Quotient
import TauCeti.NumberTheory.ClassFieldTheory.Brauer.RootsOfUnity
import TauCeti.NumberTheory.NumberField.Kummer.Ramification
import TauCeti.NumberTheory.NumberField.LocalGlobal.Completion
import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
import TauCeti.NumberTheory.NumberField.SplitsCompletely.GaloisClosure
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.RingTheory.DedekindDomain.AdicValuation.RamificationIndex
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.Unramified.AlgEquiv

/-!
# Maximal $S$-Ramified Extensions, Radical Closure, and $S$-Brauer Localization

Constructs the separable and algebraic generator families for maximal $S$-ramified extensions of
number fields and proves:

1. **Compositum directedness and radical closure (`sup_mem_unramifiedSepSet`,
   `radical_mem_maximalSep`)**: finite Galois extensions unramified outside $S$ are closed under
   binary composita, and $m$-th roots of elements whose valuations outside $S$ are divisible by $m$
   lie in $F_S^{\mathrm{sep}}$ whenever $S$ contains all primes dividing $m$.
2. **Local unramifiedness outside $S$ (`map_mem_maximalUnramified_sSup`)**: at every finite place
   $v \notin S$, every $F$-embedding of separable closures carries $F_S^{\mathrm{sep}}$ into the
   maximal unramified extension $K_v^{\mathrm{ur}}$.
3. **Global $S$-Brauer localization and two-place sharpness (`infl2_mem_sBrauerTorsion`,
   `nontrivial_sBrauer_two_places`)**: inflating degree-$2$ Kummer classes from $G_E / N_E$ to $G_E$
   lands in $\mathrm{Br}(E)[\ell]_S$, while enlarging $S$ to two or more finite places forces
   $\mathrm{Br}(E)[\ell]_S$ to be nontrivial.
-/

public section

noncomputable section

open IsDedekindDomain NumberField TauCeti
open scoped AdicCompletionExtension NumberField Pointwise Topology ValuativeRel nonZeroDivisors

namespace PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.UnramifiedBrauer

/-! ### 1. Maximal $S$-Ramified Extensions, Radical Closure, and Local Unramifiedness -/

section UnramifiedOutside

/-- Generator set of finite Galois subextensions of `SeparableClosure F` unramified outside `S`. -/
@[expose]
def unramifiedSepSet (F : Type*) [Field F] (S : Set (HeightOneSpectrum (𝓞 F))) :
    Set (IntermediateField F (SeparableClosure F)) :=
  {E | FiniteDimensional F E ∧ IsGalois F E ∧
    ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal}

/-- Membership characterization for `unramifiedSepSet F S`. -/
theorem mem_unramifiedSepSet_iff {F : Type*} [Field F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {E : IntermediateField F (SeparableClosure F)} :
    E ∈ unramifiedSepSet F S ↔
      FiniteDimensional F E ∧ IsGalois F E ∧
        ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal :=
  Iff.rfl

/-- Generator set of finite Galois subextensions of `AlgebraicClosure F` unramified outside `S`. -/
@[expose]
def unramifiedAlgSet (F : Type*) [Field F] (S : Set (HeightOneSpectrum (𝓞 F))) :
    Set (IntermediateField F (AlgebraicClosure F)) :=
  {E | FiniteDimensional F E ∧ IsGalois F E ∧
    ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal}

/-- Membership characterization for `unramifiedAlgSet F S`. -/
theorem mem_unramifiedAlgSet_iff {F : Type*} [Field F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {E : IntermediateField F (AlgebraicClosure F)} :
    E ∈ unramifiedAlgSet F S ↔
      FiniteDimensional F E ∧ IsGalois F E ∧
        ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → Algebra.IsUnramifiedIn (𝓞 E) v.asIdeal :=
  Iff.rfl

/-- Maximal $S$-ramified extension inside `SeparableClosure F`. -/
@[expose]
def maximalUnramifiedSep (F : Type*) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) : IntermediateField F (SeparableClosure F) :=
  sSup (unramifiedSepSet F S)

/-- Definitional expansion of `maximalUnramifiedSep F S`. -/
theorem maximalUnramifiedSep_def (F : Type*) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    maximalUnramifiedSep F S = sSup (unramifiedSepSet F S) :=
  (rfl)

/-- Monotonicity of `unramifiedSepSet F S` with respect to the allowed ramification set `S`. -/
@[gcongr]
theorem unramifiedSepSet_mono {F : Type*} [Field F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂) :
    unramifiedSepSet F S₁ ⊆ unramifiedSepSet F S₂ :=
  fun _ hE ↦ ⟨hE.1, hE.2.1, fun v hv ↦ hE.2.2 v fun h1 ↦ hv (hS h1)⟩

/-- Monotonicity of `maximalUnramifiedSep F S` with respect to `S`. -/
@[gcongr]
theorem maximalUnramifiedSep_mono {F : Type*} [Field F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS : S₁ ⊆ S₂) :
    maximalUnramifiedSep F S₁ ≤ maximalUnramifiedSep F S₂ :=
  sSup_le_sSup (unramifiedSepSet_mono hS)

/-- Normality of `maximalUnramifiedSep F S` over `F`. -/
scoped instance instNormalMaxUnramifiedSep (F : Type*) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    Normal F (maximalUnramifiedSep F S) := by
  let genSet := unramifiedSepSet F S
  have heq : maximalUnramifiedSep F S = ⨆ E : genSet, E.1 := sSup_eq_iSup' genSet
  have (E : genSet) : Normal F E.1 := E.2.2.1.to_normal
  rw [heq]
  exact IntermediateField.normal_iSup F (SeparableClosure F) (fun E : genSet ↦ E.1)

/-- Galoisness of `maximalUnramifiedSep F S` over `F`. -/
scoped instance instGaloisMaxUnramifiedSep (F : Type*) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    IsGalois F (maximalUnramifiedSep F S) where
  to_isSeparable := Algebra.IsSeparable.of_algHom (f := (maximalUnramifiedSep F S).val)
  to_normal := instNormalMaxUnramifiedSep F S

/-- Normality of the fixing subgroup of `maximalUnramifiedSep F S`. -/
scoped instance instNormalFixMaxUnramifiedSep (F : Type*) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    (maximalUnramifiedSep F S).fixingSubgroup.Normal :=
  (maximalUnramifiedSep F S).fixingSubgroup_normal

/-- Normality of `sSup (unramifiedAlgSet F S)` over `F`. -/
scoped instance instNormalAlgSSup (F : Type*) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    Normal F ↥(sSup (unramifiedAlgSet F S)) := by
  let genSet := unramifiedAlgSet F S
  have heq : sSup genSet = ⨆ E : genSet, E.1 := sSup_eq_iSup' genSet
  have (E : genSet) : Normal F E.1 := E.2.2.1.to_normal
  rw [heq]
  exact IntermediateField.normal_iSup F (AlgebraicClosure F) (fun E : genSet ↦ E.1)

/-- Closedness of the fixing subgroup of `maximalUnramifiedSep F S` in `G_F`. -/
theorem isClosed_fixing_maximalSep (F : Type*) [Field F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    IsClosed ((maximalUnramifiedSep F S).fixingSubgroup :
      Set (AbsoluteGaloisGroup F)) :=
  InfiniteGalois.fixingSubgroup_isClosed (maximalUnramifiedSep F S)

private lemma isUnramifiedIn_of_algEquiv {F L₁ L₂ : Type*} [Field F]
    [Field L₁] [Algebra F L₁] [Field L₂] [Algebra F L₂]
    (e : L₁ ≃ₐ[F] L₂) {p : Ideal (𝓞 F)} (h : Algebra.IsUnramifiedIn (𝓞 L₁) p) :
    Algebra.IsUnramifiedIn (𝓞 L₂) p := by
  let eInt : 𝓞 L₁ ≃ₐ[𝓞 F] 𝓞 L₂ :=
    { RingOfIntegers.mapRingEquiv e.toRingEquiv with
      commutes' := fun r ↦ by
        apply RingOfIntegers.ext
        change e (algebraMap F L₁ (r : F)) = algebraMap F L₂ (r : F)
        exact e.commutes (r : F) }
  intro Q hQprime hQlies
  have : Q.IsPrime := hQprime
  let Q₁ : Ideal (𝓞 L₁) := Ideal.comap eInt.toRingHom Q
  have : Q₁.IsPrime := Ideal.comap_isPrime eInt.toRingHom Q
  have hQ₁_lies : Q₁.LiesOver p :=
    ⟨by
      rw [hQlies.over, Ideal.under_def, Ideal.under_def, Ideal.comap_comap]
      exact congrArg (Ideal.comap · Q) (RingHom.ext fun r ↦ (eInt.commutes r).symm)⟩
  exact (AlgEquiv.isUnramifiedAt_iff_of_eq_comap eInt (p := Q₁) rfl).mp
    (h Q₁ inferInstance hQ₁_lies)

/-- The base field `⊥` belongs to `unramifiedSepSet F S`. -/
theorem bot_mem_unramifiedSepSet (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    (⊥ : IntermediateField F (SeparableClosure F)) ∈ unramifiedSepSet F S := by
  have : NumberField ↥(⊥ : IntermediateField F (SeparableClosure F)) :=
    NumberField.of_module_finite F _
  refine ⟨inferInstance, inferInstance, fun v _ ↦ ?_⟩
  have hur_self : Algebra.IsUnramifiedIn (𝓞 F) v.asIdeal := by
    intro Q hQprime _
    have : Q.IsPrime := hQprime
    exact inferInstance
  exact isUnramifiedIn_of_algEquiv (IntermediateField.botEquiv F (SeparableClosure F)).symm
    hur_self

/-- The base field `⊥` belongs to `unramifiedAlgSet F S`. -/
theorem bot_mem_unramifiedAlgSet (F : Type*) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    (⊥ : IntermediateField F (AlgebraicClosure F)) ∈ unramifiedAlgSet F S := by
  have : NumberField ↥(⊥ : IntermediateField F (AlgebraicClosure F)) :=
    NumberField.of_module_finite F _
  refine ⟨inferInstance, inferInstance, fun v _ ↦ ?_⟩
  have hur_self : Algebra.IsUnramifiedIn (𝓞 F) v.asIdeal := by
    intro Q hQprime _
    have : Q.IsPrime := hQprime
    exact inferInstance
  exact isUnramifiedIn_of_algEquiv (IntermediateField.botEquiv F (AlgebraicClosure F)).symm
    hur_self

/-- Binary compositum closure of `unramifiedSepSet F S`. -/
theorem sup_mem_unramifiedSepSet {F : Type*} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {L₁ L₂ : IntermediateField F (SeparableClosure F)}
    (h₁ : L₁ ∈ unramifiedSepSet F S) (h₂ : L₂ ∈ unramifiedSepSet F S) :
    L₁ ⊔ L₂ ∈ unramifiedSepSet F S := by
  have : FiniteDimensional F L₁ := h₁.1
  have : IsGalois F L₁ := h₁.2.1
  have : FiniteDimensional F L₂ := h₂.1
  have : IsGalois F L₂ := h₂.2.1
  let M : IntermediateField F (SeparableClosure F) := L₁ ⊔ L₂
  have : FiniteDimensional F M := inferInstance
  have : NumberField L₁ := NumberField.of_module_finite F L₁
  have : NumberField L₂ := NumberField.of_module_finite F L₂
  have : NumberField M := NumberField.of_module_finite F M
  have : IsGalois F M := inferInstance
  refine ⟨inferInstance, inferInstance, fun v hvS ↦ ?_⟩
  let E₁ : IntermediateField F M := L₁.comap M.val
  let E₂ : IntermediateField F M := L₂.comap M.val
  let e₁ : L₁ ≃ₐ[F] E₁ :=
    { toFun := fun x ↦ ⟨⟨x.1, (le_sup_left : L₁ ≤ L₁ ⊔ L₂) x.2⟩, x.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  let e₂ : L₂ ≃ₐ[F] E₂ :=
    { toFun := fun x ↦ ⟨⟨x.1, (le_sup_right : L₂ ≤ L₁ ⊔ L₂) x.2⟩, x.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have : NumberField E₁ := NumberField.of_module_finite F E₁
  have : NumberField E₂ := NumberField.of_module_finite F E₂
  have hur₁ : Algebra.IsUnramifiedIn (𝓞 E₁) v.asIdeal :=
    isUnramifiedIn_of_algEquiv e₁ (h₁.2.2 v hvS)
  have hur₂ : Algebra.IsUnramifiedIn (𝓞 E₂) v.asIdeal :=
    isUnramifiedIn_of_algEquiv e₂ (h₂.2.2 v hvS)
  have hsup_top : E₁ ⊔ E₂ = (⊤ : IntermediateField F M) := by
    apply IntermediateField.map_injective M.val
    rw [IntermediateField.map_sup]
    have htop_map : (⊤ : IntermediateField F M).map M.val = M := by
      ext x
      rw [IntermediateField.mem_map]
      exact ⟨fun ⟨y, _, hy⟩ ↦ hy ▸ y.2, fun hx ↦ ⟨⟨x, hx⟩, IntermediateField.mem_top, rfl⟩⟩
    have hm₁ : E₁.map M.val = L₁ := by
      ext x
      rw [IntermediateField.mem_map]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy,
        fun hx ↦ ⟨⟨x, (le_sup_left : L₁ ≤ L₁ ⊔ L₂) hx⟩, hx, rfl⟩⟩
    have hm₂ : E₂.map M.val = L₂ := by
      ext x
      rw [IntermediateField.mem_map]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy,
        fun hx ↦ ⟨⟨x, (le_sup_right : L₂ ≤ L₁ ⊔ L₂) hx⟩, hx, rfl⟩⟩
    rw [htop_map, hm₁, hm₂]
  have hur_sup : Algebra.IsUnramifiedIn (𝓞 ↥(E₁ ⊔ E₂)) v.asIdeal :=
    (Ideal.isUnramifiedIn_sup_iff v.asIdeal E₁ E₂).mpr ⟨hur₁, hur₂⟩
  let eTop : ↥(E₁ ⊔ E₂) ≃ₐ[F] M :=
    (IntermediateField.equivOfEq hsup_top).trans IntermediateField.topEquiv
  exact isUnramifiedIn_of_algEquiv eTop hur_sup

/-- Every element of `maximalUnramifiedSep F S` belongs to some finite Galois subextension in
`unramifiedSepSet F S`. -/
theorem exists_mem_sepSet_of_mem_sSup {F : Type*} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {x : SeparableClosure F}
    (hx : x ∈ maximalUnramifiedSep F S) :
    ∃ L ∈ unramifiedSepSet F S, x ∈ L := by
  let U : IntermediateField F (SeparableClosure F) :=
    { toSubalgebra :=
        { carrier := {z | ∃ L ∈ unramifiedSepSet F S, z ∈ L}
          add_mem' := fun ⟨L₁, h₁, hx₁⟩ ⟨L₂, h₂, hx₂⟩ ↦
            ⟨L₁ ⊔ L₂, sup_mem_unramifiedSepSet h₁ h₂,
              add_mem ((le_sup_left : L₁ ≤ L₁ ⊔ L₂) hx₁) ((le_sup_right : L₂ ≤ L₁ ⊔ L₂) hx₂)⟩
          zero_mem' := ⟨⊥, bot_mem_unramifiedSepSet F S, zero_mem ⊥⟩
          mul_mem' := fun ⟨L₁, h₁, hx₁⟩ ⟨L₂, h₂, hx₂⟩ ↦
            ⟨L₁ ⊔ L₂, sup_mem_unramifiedSepSet h₁ h₂,
              mul_mem ((le_sup_left : L₁ ≤ L₁ ⊔ L₂) hx₁) ((le_sup_right : L₂ ≤ L₁ ⊔ L₂) hx₂)⟩
          one_mem' := ⟨⊥, bot_mem_unramifiedSepSet F S, one_mem ⊥⟩
          algebraMap_mem' := fun r ↦
            ⟨⊥, bot_mem_unramifiedSepSet F S, IntermediateField.algebraMap_mem ⊥ r⟩ }
      inv_mem' := fun {z} hz ↦ by
        rcases hz with ⟨L, hL, hzL⟩
        exact ⟨L, hL, inv_mem hzL⟩ }
  have hle : maximalUnramifiedSep F S ≤ U :=
    sSup_le fun L hL z hz ↦ ⟨L, hL, hz⟩
  exact hle hx

/-- Every finite Galois subextension contained in `maximalUnramifiedSep F S` belongs to
`unramifiedSepSet F S`. -/
theorem mem_unramifiedSepSet_of_le {F : Type*} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (E : IntermediateField F (SeparableClosure F))
    [FiniteDimensional F E] [IsGalois F E]
    (hle : E ≤ maximalUnramifiedSep F S) :
    E ∈ unramifiedSepSet F S := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F E
  obtain ⟨L, hL_mem, hαL⟩ := exists_mem_sepSet_of_mem_sSup (hle α.2)
  have hE_le_L : E ≤ L := by
    have hEα : E = IntermediateField.adjoin F {(α : SeparableClosure F)} := by
      rw [← IntermediateField.lift_adjoin_simple, hα, IntermediateField.lift_top]
    rw [hEα, IntermediateField.adjoin_simple_le_iff]
    exact hαL
  have : FiniteDimensional F L := hL_mem.1
  have : NumberField E := NumberField.of_module_finite F E
  have : NumberField L := NumberField.of_module_finite F L
  let inc : E →ₐ[F] L := IntermediateField.inclusion hE_le_L
  let : Algebra E L := inc.toRingHom.toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  refine ⟨inferInstance, inferInstance, fun v hvS ↦ ?_⟩
  intro Q hQprime hQlies
  have : Q.IsPrime := hQprime
  have : Q.LiesOver v.asIdeal := hQlies
  exact TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn
    (S := 𝓞 L) (hL_mem.2.2 v hvS) Q

/-- **Radical closure of `maximalUnramifiedSep`**: if `L ∈ unramifiedSepSet F S`, `m` is invertible
modulo every prime outside `S`, `a ∈ Lˣ` has `m ∣ count L w ((a))` at every prime `w` of `𝓞 L`
lying over a prime `v ∉ S`, and `η ^ m = L.val a` in `SeparableClosure F`, then
`η ∈ maximalUnramifiedSep F S`. -/
theorem radical_mem_maximalSep {F : Type*} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {m : ℕ}
    (hSm : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (m : 𝓞 F) ∉ v.asIdeal)
    {L : IntermediateField F (SeparableClosure F)} [NumberField L]
    (hL : L ∈ unramifiedSepSet F S)
    {a : Lˣ} {η : SeparableClosure F} (hη : η ^ m = L.val (a : L))
    (hdvd : ∀ (v : HeightOneSpectrum (𝓞 F)), v ∉ S →
      ∀ (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.LiesOver v.asIdeal →
        (m : ℤ) ∣ FractionalIdeal.count L w (FractionalIdeal.spanSingleton (𝓞 L)⁰ (a : L))) :
    η ∈ maximalUnramifiedSep F S := by
  have : FiniteDimensional F L := hL.1
  have : IsGalois F L := hL.2.1
  have hη_int : IsIntegral F η := Algebra.IsIntegral.isIntegral η
  let Eη : IntermediateField F (SeparableClosure F) := IntermediateField.adjoin F {η}
  have : FiniteDimensional F Eη := IntermediateField.adjoin.finiteDimensional hη_int
  let K₀ : IntermediateField F (SeparableClosure F) := L ⊔ Eη
  have : FiniteDimensional F K₀ := inferInstance
  have : NumberField K₀ := NumberField.of_module_finite F K₀
  let M : IntermediateField F (SeparableClosure F) :=
    IntermediateField.normalClosure F K₀ (SeparableClosure F)
  have hK₀_le_M : K₀ ≤ M := IntermediateField.le_normalClosure K₀
  have : FiniteDimensional F M :=
    normalClosure.is_finiteDimensional F K₀ (SeparableClosure F)
  have hnormM : Normal F M := normalClosure.normal F K₀ (SeparableClosure F)
  have : IsGalois F M :=
    { to_isSeparable := Algebra.IsSeparable.of_algHom (f := M.val)
      to_normal := hnormM }
  have : NumberField M := NumberField.of_module_finite F M
  have hur_K₀ : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      Algebra.IsUnramifiedIn (𝓞 K₀) v.asIdeal := by
    intro v hvS
    let incL : L →ₐ[F] K₀ := IntermediateField.inclusion (le_sup_left : L ≤ L ⊔ Eη)
    let : Algebra L K₀ := incL.toRingHom.toAlgebra
    have : IsScalarTower F L K₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let ηK : K₀ :=
      ⟨η, (le_sup_right : Eη ≤ L ⊔ Eη) (IntermediateField.mem_adjoin_simple_self F η)⟩
    have hadjK : IntermediateField.adjoin L {ηK} = (⊤ : IntermediateField L K₀) := by
      rw [eq_top_iff]
      intro x _
      let subF : IntermediateField F (SeparableClosure F) :=
        ((IntermediateField.adjoin L {ηK}).restrictScalars F).map K₀.val
      have hle₁ : L ≤ subF := fun z hz ↦
        ⟨⟨z, (le_sup_left : L ≤ L ⊔ Eη) hz⟩,
          IntermediateField.algebraMap_mem (IntermediateField.adjoin L {ηK}) ⟨z, hz⟩, rfl⟩
      have hle₂ : Eη ≤ subF := by
        rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact ⟨ηK, IntermediateField.mem_adjoin_simple_self L ηK, rfl⟩
      rcases (sup_le hle₁ hle₂) x.2 with ⟨y, hy, hyx⟩
      exact (Subtype.ext hyx : y = x) ▸ hy
    have hpowK : ηK ^ m = algebraMap L K₀ (a : L) := Subtype.ext hη
    intro Q hQprime hQlies
    have : Q.IsPrime := hQprime
    have : Q.LiesOver v.asIdeal := hQlies
    let P₁ : Ideal (𝓞 L) := Q.under (𝓞 L)
    have : P₁.IsPrime := Q.comap_isPrime _
    have : Q.LiesOver P₁ := ⟨rfl⟩
    have hP₁_lies : P₁.LiesOver v.asIdeal :=
      ⟨by
        rw [hQlies.over, Ideal.under_def, Ideal.under_def,
          IsScalarTower.algebraMap_eq (𝓞 F) (𝓞 L) (𝓞 K₀), Ideal.comap_comap]⟩
    have : P₁.LiesOver v.asIdeal := hP₁_lies
    have hP₁_ne_bot : P₁ ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P₁
    let w : HeightOneSpectrum (𝓞 L) := ⟨P₁, inferInstance, hP₁_ne_bot⟩
    have hw_lies : w.asIdeal.LiesOver v.asIdeal := hP₁_lies
    have hm_w : (m : 𝓞 L) ∉ w.asIdeal := fun hm_mem ↦ hSm v hvS (by
      rw [hP₁_lies.over]
      exact Ideal.mem_comap.mpr (by simpa using hm_mem))
    obtain ⟨c, hc_count⟩ := hdvd v hvS w hw_lies
    obtain ⟨π, hπ⟩ := w.intValuation_exists_uniformizer
    have hπ_ne0 : (π : L) ≠ 0 := by
      intro h0
      have hπ0 : π = 0 := Subtype.ext h0
      rw [hπ0, map_zero] at hπ
      exact WithZero.zero_ne_coe hπ
    let uπ : Lˣ := Units.mk0 (π : L) hπ_ne0
    have hval_π : w.valuation L (uπ : L) = WithZero.exp (-1 : ℤ) := by
      change w.valuation L (algebraMap (𝓞 L) L π) = _
      rw [HeightOneSpectrum.valuation_of_algebraMap, hπ]
    have hval_a : w.valuation L (a : L) = WithZero.exp (-(m * c : ℤ)) := by
      have hcnt := FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation L w a
      rw [coe_toPrincipalIdeal, hc_count] at hcnt
      have hlog : WithZero.log (w.valuation L (a : L)) = -(m * c : ℤ) := by omega
      have hv_ne0 : w.valuation L (a : L) ≠ 0 := (Valuation.ne_zero_iff _).mpr a.ne_zero
      rw [← WithZero.exp_log hv_ne0, hlog]
    let a' : Lˣ := a * uπ ^ (-(m * c : ℤ))
    have hval_a' : w.valuation L (a' : L) = 1 := by
      rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hval_a, hval_π,
        ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one, neg_neg, ← WithZero.exp_add,
        neg_add_cancel, WithZero.exp_zero]
    let η' : K₀ := ηK * algebraMap L K₀ ((uπ ^ (-c) : Lˣ) : L)
    have hpow' : η' ^ m = algebraMap L K₀ (a' : L) := by
      dsimp only [η', a']
      rw [mul_pow, hpowK, ← map_pow, ← map_mul]
      congr 1
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm (-c) (m : ℤ),
        mul_neg, Units.val_mul]
    have hadj' : IntermediateField.adjoin L {η'} = (⊤ : IntermediateField L K₀) := by
      rw [eq_top_iff, ← hadjK, IntermediateField.adjoin_simple_le_iff]
      have hη_recover : ηK = η' * algebraMap L K₀ ((uπ ^ c : Lˣ) : L) := by
        dsimp only [η']
        rw [mul_assoc, ← map_mul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
          Units.val_one, map_one, mul_one]
      rw [hη_recover]
      exact mul_mem (IntermediateField.mem_adjoin_simple_self L η')
        (IntermediateField.algebraMap_mem _ _)
    have : Algebra.IsUnramifiedAt (𝓞 F) P₁ := hL.2.2 v hvS P₁ inferInstance hP₁_lies
    have : Algebra.IsUnramifiedAt (𝓞 L) Q :=
      TauCeti.NumberField.isUnramifiedIn_of_pow_eq_of_valuation_eq_one hadj' hpow' hm_w hval_a'
        Q hQprime ⟨rfl⟩
    exact Algebra.IsUnramifiedAt.comp P₁ Q
  let K₀M : IntermediateField F M := K₀.comap M.val
  have : NumberField K₀M := NumberField.of_module_finite F K₀M
  let NC : IntermediateField F M := IntermediateField.normalClosure F K₀M M
  have : FiniteDimensional F NC := normalClosure.is_finiteDimensional F K₀M M
  have : NumberField NC := NumberField.of_module_finite F NC
  have hnc_top : NC = (⊤ : IntermediateField F M) := by
    apply IntermediateField.map_injective M.val
    have htop_map : (⊤ : IntermediateField F M).map M.val = M :=
      SetLike.ext fun x ↦ by
        rw [IntermediateField.mem_map]
        refine ⟨?_, ?_⟩
        · rintro ⟨y, _, hy⟩
          rw [← hy]
          exact y.2
        · intro hx
          exact ⟨⟨x, hx⟩, IntermediateField.mem_top, rfl⟩
    rw [htop_map]
    have hle₁ : NC.map M.val ≤ M := fun _ hx ↦ by
      rw [IntermediateField.mem_map] at hx
      rcases hx with ⟨y, _, hy⟩
      rw [← hy]
      exact y.2
    have hK₀_sub : K₀ ≤ NC.map M.val := fun x hx ↦ by
      rw [IntermediateField.mem_map]
      exact ⟨⟨x, hK₀_le_M hx⟩, (IntermediateField.le_normalClosure K₀M) hx, rfl⟩
    have : Normal F ↥(NC.map M.val) :=
      Normal.of_algEquiv (IntermediateField.equivMap NC M.val)
    have hM_le : M ≤ NC.map M.val :=
      IntermediateField.normalClosure_le_iff_of_normal.mpr hK₀_sub
    exact le_antisymm hle₁ hM_le
  have hur_M : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S →
      Algebra.IsUnramifiedIn (𝓞 M) v.asIdeal := by
    intro v hvS
    let eK₀ : K₀ ≃ₐ[F] K₀M :=
      { toFun := fun x ↦ ⟨⟨x.1, hK₀_le_M x.2⟩, x.2⟩
        invFun := fun x ↦ ⟨x.1.1, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    have hur_K₀M : Algebra.IsUnramifiedIn (𝓞 K₀M) v.asIdeal :=
      isUnramifiedIn_of_algEquiv eK₀ (hur_K₀ v hvS)
    have hur_nc : Algebra.IsUnramifiedIn (𝓞 NC) v.asIdeal :=
      (Ideal.isUnramifiedIn_normalClosure_iff v.asIdeal K₀M).mpr hur_K₀M
    have hmem_nc : ∀ y : M, y ∈ NC := fun y ↦ by
      rw [hnc_top]
      exact IntermediateField.mem_top
    let eM : ↥NC ≃ₐ[F] M :=
      { toFun := fun x ↦ x.1
        invFun := fun y ↦ ⟨y, hmem_nc y⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        commutes' := fun _ ↦ rfl }
    exact isUnramifiedIn_of_algEquiv eM hur_nc
  have hM_mem : M ∈ unramifiedSepSet F S := ⟨inferInstance, inferInstance, hur_M⟩
  exact le_sSup hM_mem
    (hK₀_le_M ((le_sup_right : Eη ≤ L ⊔ Eη) (IntermediateField.mem_adjoin_simple_self F η)))

/-- Any root of unity of order `m` invertible outside `S` lies in `maximalUnramifiedSep F S`. -/
theorem rootOfUnity_mem_maximalSep {F : Type*} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {m : ℕ}
    (hSm : ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → (m : 𝓞 F) ∉ v.asIdeal)
    {ζ : SeparableClosure F} (hζ : ζ ^ m = 1) :
    ζ ∈ maximalUnramifiedSep F S := by
  have : NumberField ↥(⊥ : IntermediateField F (SeparableClosure F)) :=
    NumberField.of_module_finite F _
  exact radical_mem_maximalSep hSm
    (bot_mem_unramifiedSepSet F S) (a := 1) (by simpa using hζ)
    (fun _ _ w _ ↦ by
      rw [Units.val_one, map_one, FractionalIdeal.count_one]
      exact dvd_zero (m : ℤ))

private lemma algHom_range_subset_of_normal {F L Ω : Type*} [Field F] [Field L] [Algebra F L]
    [Normal F L] [Field Ω] [Algebra F Ω]
    (φ₁ φ₂ : L →ₐ[F] Ω) (x : L) : φ₁ x ∈ Set.range φ₂ := by
  have hsp : Polynomial.Splits (Polynomial.map (algebraMap F L) (minpoly F x)) :=
    (inferInstance : Normal F L).splits x
  have hmon : (minpoly F x).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  obtain ⟨s, hs⟩ := Polynomial.splits_iff_exists_multiset.mp hsp
  have hlc : (Polynomial.map (algebraMap F L) (minpoly F x)).leadingCoeff = 1 :=
    (hmon.map (algebraMap F L)).leadingCoeff
  rw [hlc, Polynomial.C_1, one_mul] at hs
  have hmap₂ := congrArg (Polynomial.map φ₂.toRingHom) hs
  rw [Polynomial.map_map] at hmap₂
  have hcomp₂ : φ₂.toRingHom.comp (algebraMap F L) = algebraMap F Ω := φ₂.comp_algebraMap
  rw [hcomp₂, Polynomial.map_multiset_prod] at hmap₂
  have haeval : Polynomial.eval (φ₁ x) (Polynomial.map (algebraMap F Ω) (minpoly F x)) = 0 := by
    rw [Polynomial.eval_map_algebraMap, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]
  rw [hmap₂, Polynomial.eval_multiset_prod] at haeval
  obtain ⟨q, hq_mem, hq_zero⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp haeval)
  obtain ⟨r, hr_mem, rfl⟩ := Multiset.mem_map.mp hq_mem
  obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hr_mem
  rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hq_zero
  exact ⟨y, hq_zero.symm⟩

/-- **Local unramifiedness of `maximalUnramifiedSep`**: for every finite place `v ∉ S` and every
`F`-embedding `τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)`, the image under
`τ` of `maximalUnramifiedSep F S` lies in
`maximalUnramifiedExtension (v.adicCompletion F) (SeparableClosure (v.adicCompletion F))`. -/
theorem map_mem_maximalUnramified_sSup {F : Type} [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)} (hvS : v ∉ S)
    (τ : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F))
    {x : SeparableClosure F} (hx : x ∈ maximalUnramifiedSep F S) :
    τ x ∈ maximalUnramifiedExtension (v.adicCompletion F)
      (SeparableClosure (v.adicCompletion F)) := by
  obtain ⟨L, hL, hxL⟩ := exists_mem_sepSet_of_mem_sSup hx
  have : FiniteDimensional F L := hL.1
  have : IsGalois F L := hL.2.1
  have : NumberField L := NumberField.of_module_finite F L
  obtain ⟨⟨Q, hQprime, hQlies⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 L)))
  have : Q.IsPrime := hQprime
  have : Q.LiesOver v.asIdeal := hQlies
  have hQ_ne_bot : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Q
  let w : HeightOneSpectrum (𝓞 L) := ⟨Q, hQprime, hQ_ne_bot⟩
  have : w.asIdeal.LiesOver v.asIdeal := hQlies
  have : Algebra.IsUnramifiedAt (𝓞 F) w.asIdeal := hL.2.2 v hvS Q hQprime hQlies
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have : Finite (𝓞 L ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  let Kv := v.adicCompletion F
  let Lw := w.adicCompletion L
  have : IsUnramified Kv Lw := v.isUnramified_adicCompletion_of_isUnramifiedAt w
  have : Algebra.IsSeparable Kv Lw := by
    let hchar : CharZero Kv := v.adicCompletion_charZero
    exact ⟨fun y ↦ @_root_.Irreducible.separable _ inferInstance hchar _
      (minpoly.irreducible (IsIntegral.of_finite _ y))⟩
  let κ : Lw →ₐ[Kv] SeparableClosure Kv := IsSepClosed.lift
  let φ₁ : L →ₐ[F] SeparableClosure Kv := τ.comp L.val
  let φ₂ : L →ₐ[F] SeparableClosure Kv :=
    (κ.restrictScalars F).comp (IsScalarTower.toAlgHom F L Lw)
  obtain ⟨y, hy⟩ := algHom_range_subset_of_normal φ₁ φ₂ ⟨x, hxL⟩
  change φ₁ ⟨x, hxL⟩ ∈ maximalUnramifiedExtension Kv (SeparableClosure Kv)
  rw [← hy]
  change κ (algebraMap L Lw y) ∈ maximalUnramifiedExtension Kv (SeparableClosure Kv)
  have hf_ne : Module.finrank Kv Lw ≠ 0 := Module.finrank_pos.ne'
  have hcard : Nat.card 𝓀[Lw] = Nat.card 𝓀[Kv] ^ Module.finrank Kv Lw := by
    rw [natCard_residueField Kv Lw, IsUnramified.inertiaDegree_eq_finrank]
  obtain ⟨η, hη⟩ := exists_isPrimitiveRoot_natCard_residueField_sub_one Lw
  rw [hcard] at hη
  have hη_sep : IsPrimitiveRoot (κ η) (Nat.card 𝓀[Kv] ^ Module.finrank Kv Lw - 1) :=
    hη.map_of_injective κ.injective
  have hur_le : unramifiedExtension Kv (SeparableClosure Kv) (Module.finrank Kv Lw) ≤
      κ.fieldRange := by
    rw [unramifiedExtension_eq_adjoin_simple hf_ne hη_sep, IntermediateField.adjoin_simple_le_iff]
    exact ⟨η, rfl⟩
  have hfr_eq : Module.finrank Kv (unramifiedExtension Kv (SeparableClosure Kv)
      (Module.finrank Kv Lw)) = Module.finrank Kv κ.fieldRange := by
    rw [finrank_unramifiedExtension hf_ne, ← κ.equivFieldRange.toLinearEquiv.finrank_eq]
  have : FiniteDimensional Kv κ.fieldRange := κ.toLinearMap.finiteDimensional_range
  have heq_range : κ.fieldRange =
      unramifiedExtension Kv (SeparableClosure Kv) (Module.finrank Kv Lw) :=
    (IntermediateField.eq_of_le_of_finrank_eq hur_le hfr_eq).symm
  have hmem_range : κ (algebraMap L Lw y) ∈ κ.fieldRange := ⟨algebraMap L Lw y, rfl⟩
  rw [heq_range] at hmem_range
  exact unramifiedExtension_le_maximalUnramifiedExtension Kv (SeparableClosure Kv) _ hmem_range

end UnramifiedOutside

/-! ### 2. Global $S$-Supported Brauer Localization and Two-Place Sharpness -/

section BrauerLocalization

private lemma explicitMap2_explicitInfl2_eq_zero_of_subsingleton
    {G K M P : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
    [ContinuousSMul G M]
    [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P] [DistribMulAction K P]
    [ContinuousSMul K P]
    (N : Subgroup G) [N.Normal] (L : Subgroup K) [L.Normal]
    (φ : K →ₜ* G) (hmap : ∀ k ∈ L, φ k ∈ N)
    (f : M →+ P) (hf_smul : ∀ (k : K) (m : M), f (φ k • m) = k • f m)
    (hsub : Subsingleton (ContCohomology.H2 (K ⧸ L) (FixedPoints.addSubgroup L P)))
    (z : ContCohomology.H2 (G ⧸ N) (FixedPoints.addSubgroup N M)) :
    ContCohomology.explicitMap2 G M K P φ f continuous_of_discreteTopology hf_smul
      (ContCohomology.explicitInfl2 G M N z) = 0 := by
  let φQ : K ⧸ L →* G ⧸ N := QuotientGroup.map L N φ hmap
  have hφQ_cont : Continuous φQ :=
    (QuotientGroup.isQuotientMap_mk L).continuous_iff.mpr
      (QuotientGroup.continuous_mk.comp φ.continuous)
  let φQc : K ⧸ L →ₜ* G ⧸ N := ⟨φQ, hφQ_cont⟩
  let fFix : FixedPoints.addSubgroup N M →+ FixedPoints.addSubgroup L P :=
    { toFun := fun m ↦ ⟨f m.1,
        (FixedPoints.mem_addSubgroup L P _).mpr fun k ↦ by
          rw [Subgroup.smul_def, ← hf_smul k.1 m.1]
          exact congrArg f ((FixedPoints.mem_addSubgroup N M m.1).mp m.2 ⟨_, hmap k.1 k.2⟩)⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1) }
  have hfFix_smul : ∀ (q : K ⧸ L) (m : FixedPoints.addSubgroup N M),
      fFix (φQc q • m) = q • fFix m := by
    intro q m
    induction q using QuotientGroup.induction_on with
    | H k =>
      apply Subtype.ext
      exact hf_smul k m.1
  have hl := ContCohomology.explicitMap2_comp
    (G ⧸ N) (FixedPoints.addSubgroup N M) G M
    (Subgroup.quotientMkContinuousMonoidHom N) (FixedPoints.addSubgroup N M).subtype
    continuous_subtype_val N.fixedPoints_subtype_quotientMk_smul
    K P φ f continuous_of_discreteTopology hf_smul
  have hr := ContCohomology.explicitMap2_comp
    (G ⧸ N) (FixedPoints.addSubgroup N M) (K ⧸ L) (FixedPoints.addSubgroup L P)
    φQc fFix continuous_of_discreteTopology hfFix_smul
    K P (Subgroup.quotientMkContinuousMonoidHom L) (FixedPoints.addSubgroup L P).subtype
    continuous_subtype_val L.fixedPoints_subtype_quotientMk_smul
  have hi₁ : ContCohomology.explicitInfl2 G M N =
      ContCohomology.explicitMap2 (G ⧸ N) (FixedPoints.addSubgroup N M) G M
        (Subgroup.quotientMkContinuousMonoidHom N) (FixedPoints.addSubgroup N M).subtype
        continuous_subtype_val N.fixedPoints_subtype_quotientMk_smul :=
    (ContCohomology.explicitInfl2_eq_explicitMap2 G M N).trans
      (ContCohomology.explicitMap2_congr_of_eq _ _ _ _ _ _ _ _ rfl rfl)
  have hi₂ : ContCohomology.explicitInfl2 K P L =
      ContCohomology.explicitMap2 (K ⧸ L) (FixedPoints.addSubgroup L P) K P
        (Subgroup.quotientMkContinuousMonoidHom L) (FixedPoints.addSubgroup L P).subtype
        continuous_subtype_val L.fixedPoints_subtype_quotientMk_smul :=
    (ContCohomology.explicitInfl2_eq_explicitMap2 K P L).trans
      (ContCohomology.explicitMap2_congr_of_eq _ _ _ _ _ _ _ _ rfl rfl)
  have hcomm_hom :
      (ContCohomology.explicitMap2 G M K P φ f continuous_of_discreteTopology hf_smul).comp
        (ContCohomology.explicitInfl2 G M N) =
      (ContCohomology.explicitInfl2 K P L).comp
        (ContCohomology.explicitMap2 (G ⧸ N) (FixedPoints.addSubgroup N M)
          (K ⧸ L) (FixedPoints.addSubgroup L P)
          φQc fFix continuous_of_discreteTopology hfFix_smul) := by
    rw [hi₁, hi₂]
    refine hl.symm.trans ((ContCohomology.explicitMap2_congr_of_eq
      (G ⧸ N) (FixedPoints.addSubgroup N M) K P
      ((Subgroup.quotientMkContinuousMonoidHom N).comp φ)
      (φQc.comp (Subgroup.quotientMkContinuousMonoidHom L))
      (f.comp (FixedPoints.addSubgroup N M).subtype)
      ((FixedPoints.addSubgroup L P).subtype.comp fFix) ?_ ?_).trans hr)
    · ext k
      change N.quotientMkContinuousMonoidHom (φ k) = φQ (L.quotientMkContinuousMonoidHom k)
      rw [Subgroup.quotientMkContinuousMonoidHom_apply,
        Subgroup.quotientMkContinuousMonoidHom_apply]
      exact (QuotientGroup.map_mk L N (↑φ) hmap k).symm
    · ext m
      rfl
  have hcomm := DFunLike.congr_fun hcomm_hom z
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply] at hcomm
  rw [hcomm, hsub.elim
    (ContCohomology.explicitMap2 _ _ _ _ φQc fFix continuous_of_discreteTopology hfFix_smul z) 0,
    map_zero]

private lemma subsingleton_h2_quotient_equiv_zHat
    {K P : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [AddCommGroup P] [TopologicalSpace P] [DiscreteTopology P] [Finite P]
    [DistribMulAction K P] [ContinuousSMul K P]
    (L : Subgroup K) [L.Normal] (eZHat : (K ⧸ L) ≃ₜ* zHat.{0}) :
    Subsingleton (ContCohomology.H2 (K ⧸ L) (FixedPoints.addSubgroup L P)) := by
  let Mfix := FixedPoints.addSubgroup L P
  let : DistribMulAction zHat.{0} Mfix :=
    DistribMulAction.compHom Mfix eZHat.symm.toMonoidHom
  have : ContinuousSMul zHat.{0} Mfix :=
    { continuous_smul :=
        (continuous_smul (M := K ⧸ L) (X := Mfix)).comp
          (eZHat.symm.continuous.prodMap continuous_id) }
  let eH2 : ContCohomology.H2 zHat.{0} Mfix ≃+ ContCohomology.H2 (K ⧸ L) Mfix :=
    ContCohomology.explicitMap2Equiv zHat.{0} Mfix (K ⧸ L) Mfix
      eZHat (AddEquiv.refl Mfix) continuous_id continuous_id (fun q m ↦ by
        change eZHat.symm (eZHat q) • m = q • m
        rw [eZHat.symm_apply_apply])
  exact eH2.symm.injective.subsingleton

/-- **Brauer localization of inflated $S$-ramified degree-$2$ Kummer cohomology**: for any number
field `E : Type`, prime `ℓ`, and finite set `S` of finite places of `E`, inflating a class from
`H2 (G_E ⧸ N_E) (FixedPoints.addSubgroup N_E (KummerCoeff E ℓ))` (where `N_E` is the fixing
subgroup of `maximalUnramifiedSep E S`) into `Br E` lands inside
`sBrauerTorsion E hS_fin.toFinset ℓ`. -/
theorem infl2_mem_sBrauerTorsion (E : Type) [Field E] [NumberField E] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    {S : Set (HeightOneSpectrum (𝓞 E))} (hS_fin : S.Finite)
    (z : ContCohomology.H2
      (AbsoluteGaloisGroup E ⧸ (maximalUnramifiedSep E S).fixingSubgroup)
      (FixedPoints.addSubgroup (maximalUnramifiedSep E S).fixingSubgroup
        (KummerCoeff E ℓ))) :
    ClassFieldTheory.h2MuToBr ℓ E
      (ClassFieldTheory.muNRepH2Equiv ℓ E
        (ContCohomology.explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ)
          (maximalUnramifiedSep E S).fixingSubgroup z)) ∈
      GaloisCohomology.BrauerTorsion.sBrauerTorsion E hS_fin.toFinset ℓ := by
  have hℓ_unit : IsUnit (ℓ : E) := IsUnit.mk0 (ℓ : E) (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
  let NE := (maximalUnramifiedSep E S).fixingSubgroup
  let zG := ContCohomology.explicitInfl2 (AbsoluteGaloisGroup E) (KummerCoeff E ℓ) NE z
  let b := ClassFieldTheory.h2MuToBr ℓ E (ClassFieldTheory.muNRepH2Equiv ℓ E zG)
  rw [GaloisCohomology.BrauerTorsion.mem_sBrauerTorsion_iff]
  refine ⟨?_, fun v hv_fin ↦ ?_⟩
  · exact (ClassFieldTheory.h2MuToBr_range ℓ E hℓ_unit b).mp ⟨_, rfl⟩
  · have hvS : v ∉ S := fun hv ↦ hv_fin (hS_fin.mem_toFinset.mpr hv)
    have : Finite (𝓞 E ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    let Kv := v.adicCompletion E
    let τ : SeparableClosure E →ₐ[E] SeparableClosure Kv := IsSepClosed.lift
    rw [ClassFieldTheory.finiteInvAt_eq_zero_iff]
    change ClassFieldTheory.brBaseChange E Kv b = 0
    rw [ClassFieldTheory.brBaseChange_h2MuToBr_muNRepH2Equiv ℓ τ zG]
    let Mur := maximalUnramifiedExtension Kv (SeparableClosure Kv)
    let Nur := Mur.fixingSubgroup
    have hmap_le : ∀ g ∈ Nur, absoluteGaloisGroupMap τ g ∈ NE := by
      intro g hg ⟨x, hx⟩
      have hτx := map_mem_maximalUnramified_sSup hvS τ hx
      have hfix : g (τ x) = τ x := hg ⟨τ x, hτx⟩
      exact τ.injective ((absoluteGaloisGroupMap_commutes τ g x).trans hfix)
    have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
    have hcard_mu : Nat.card (KummerCoeff Kv ℓ) = ℓ :=
      (Nat.card_congr Additive.toMul).trans
        (HasEnoughRootsOfUnity.natCard_rootsOfUnity (SeparableClosure Kv) ℓ)
    have : Finite (KummerCoeff Kv ℓ) :=
      Nat.finite_of_card_ne_zero (hcard_mu.trans_ne hℓ.out.ne_zero)
    let eZHat : (AbsoluteGaloisGroup Kv ⧸ Nur) ≃ₜ* zHat.{0} :=
      (quotientFixingSubgroupEquiv Kv (SeparableClosure Kv) Mur).trans
        (maximalUnramifiedGaloisGroupEquivZHat Kv (SeparableClosure Kv))
    have hsub := subsingleton_h2_quotient_equiv_zHat (P := KummerCoeff Kv ℓ) Nur eZHat
    rw [explicitMap2_explicitInfl2_eq_zero_of_subsingleton NE Nur (absoluteGaloisGroupMap τ)
      hmap_le (kummerCoeffBaseChange ℓ τ) (kummerCoeffBaseChange_smul ℓ τ) hsub z,
      AddEquiv.map_zero, map_zero]

/-- **Two-place sharpness of single-place Brauer vanishing**: whenever `S` contains at least two
finite places (`2 ≤ S.card`) and `ℓ` is prime, the `S`-supported `ℓ`-torsion Brauer group
`sBrauerTorsion E S ℓ` is nontrivial. -/
theorem nontrivial_sBrauer_two_places (E : Type) [Field E] [NumberField E] (ℓ : ℕ)
    [hℓ : Fact ℓ.Prime] {S : Finset (HeightOneSpectrum (𝓞 E))} (hcard : 2 ≤ S.card) :
    Nontrivial (GaloisCohomology.BrauerTorsion.sBrauerTorsion E S ℓ) := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have h1le : 1 ≤ S.card - 1 := by omega
  have hlt_pow : 1 < ℓ ^ (S.card - 1) :=
    lt_of_lt_of_le (by simpa using hℓ.out.one_lt)
      (Nat.pow_le_pow_right hℓ.out.pos h1le)
  have hgcd_pos : 1 ≤ (Nat.gcd ℓ 2) ^ InfinitePlace.nrRealPlaces E :=
    Nat.one_le_pow _ _ (Nat.gcd_pos_of_pos_left 2 hℓ.out.pos)
  have hcard_gt : 1 < Nat.card (GaloisCohomology.BrauerTorsion.sBrauerTorsion E S ℓ) := by
    rw [GaloisCohomology.BrauerTorsion.natCard_sBrauerTorsion E ℓ hne]
    exact lt_of_lt_of_le hlt_pow (Nat.le_mul_of_pos_right _ hgcd_pos)
  have : Finite (GaloisCohomology.BrauerTorsion.sBrauerTorsion E S ℓ) :=
    Nat.finite_of_card_ne_zero (by omega)
  exact Finite.one_lt_card_iff_nontrivial.mp hcard_gt

/-- Primality fact instance for `3`. -/
scoped instance instFactThreePrime : Fact (Nat.Prime 3) :=
  ⟨Nat.prime_three⟩

/-- Unconditional ground witness of `infl2_mem_sBrauerTorsion` over `ℚ` at `ℓ = 3` and `S = ∅`. -/
theorem infl2_zero_mem_sBrauer_rat3 :
    ClassFieldTheory.h2MuToBr 3 ℚ
      (ClassFieldTheory.muNRepH2Equiv 3 ℚ
        (ContCohomology.explicitInfl2 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 3)
          (maximalUnramifiedSep ℚ ∅).fixingSubgroup 0)) ∈
      GaloisCohomology.BrauerTorsion.sBrauerTorsion ℚ Set.finite_empty.toFinset 3 := by
  exact infl2_mem_sBrauerTorsion ℚ 3 (S := ∅) Set.finite_empty _

end BrauerLocalization

end PaperLib.NumberTheory.Iwasawa.EtalePoitouTate.UnramifiedBrauer
