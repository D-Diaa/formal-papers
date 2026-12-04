module

public import PaperLib.AlgebraicGeometry.IdealSheaf.FiniteType

import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.RingTheory.Ideal.Colon

/-!
# Colon Ideal Sheaves, Saturation, Schematic Closure, and Effective Cartier Residuals

For a scheme $X$ and quasi-coherent ideal sheaves $\mathcal{I}, \mathcal{J} \in \mathrm{Idl}(X)$,
naive sectionwise colon formation $U \mapsto (\mathcal{I}(U) : \mathcal{J}(U))$ need not commute
with basic-open localization when $\mathcal{J}$ is not of finite type. Applying the coreflector
`ofIdeals` constructs the canonical quasi-coherent colon ideal sheaf `I.colon J`, annihilator ideal
sheaf `I.annihilator`, and saturation ideal sheaf `I.saturation J`.

This module establishes:

1. **Residuated commutative quantale structure**: without any finiteness or Noetherian assumption,
   `K ≤ I.colon J ↔ K * J ≤ I` (`le_colon_iff`) makes `X.IdealSheafData` a residuated commutative
   quantale in which multiplication distributes over arbitrary suprema (`iSup_mul`, `mul_iSup`,
   `sSup_mul`, `mul_sSup`) and colon division preserves arbitrary infima on the left (`inf_colon`,
   `iInf_colon`), converts arbitrary suprema on the right into infima (`colon_sup`, `colon_iSup`),
   and satisfies `(I : J₁ · J₂) = ((I : J₁) : J₂)` (`colon_mul`).
2. **Localization, affine evaluation, and open-immersion commutation**: ring-level colon ideals
   with finitely generated divisors commute with localization (`Ideal.map_colon_of_fg`), yielding
   sectionwise affine evaluation `(I.colon J).ideal U = (I.ideal U).colon (J.ideal U)`
   (`ideal_colon_of_isFiniteType_sheaf`) and open-immersion pullback commutation
   (`comap_colon_of_isOpenImmersion`) whenever `J.sheaf` is of finite type, alongside unconditional
   global-section formulas on affine schemes (`ofIdealTop_colon_of_isAffine`,
   `ofIdealTop_colon_map_ΓSpecIso_inv`).
3. **Effective Cartier residual factorization and order reflection**: for any effective Cartier
   divisor ideal sheaf `D`, one has `I ⊓ D = D * I.colon D` (`IsEffectiveCartier.inf_eq_mul_colon`),
   left-invertibility `(D * K).colon D = K` (`IsEffectiveCartier.colon_mul_self_left`), and
   order reflection `D * K₁ ≤ D * K₂ ↔ K₁ ≤ K₂` (`IsEffectiveCartier.mul_le_mul_iff_right`).
4. **Saturation idempotence, schematic closure, and arithmetic witnesses**: under
   `[J.sheaf.IsFiniteType]`, saturation evaluates on affine opens as the ascending union of
   `I(U) : J(U)^n` (`coe_ideal_saturation_of_isFiniteType_sheaf`), stabilizes under further colon
   division and saturation (`saturation_colon_self_of_isFiniteType_sheaf`,
   `saturation_idem_of_isFiniteType_sheaf`), and cuts out the schematic closure of the restriction
   of `V(I)` to `X \ Supp(J)` (`map_comap_compl_ι_eq_saturation`,
   `ker_compl_ι_eq_bot_saturation`). On `Spec (.of ℤ)`, the ideals `(12)` and `(2)` exhibit the
   strict four-step chain `(12) < (12 : 2) = (6) < (12 : 2^∞) = (3) < ⊤`.

## Main declarations

* `Ideal.map_colon_of_fg`: localization commutes with colon ideals for finitely generated divisors.
* `AlgebraicGeometry.Scheme.IdealSheafData.colon`,
  `AlgebraicGeometry.Scheme.IdealSheafData.annihilator`,
  `AlgebraicGeometry.Scheme.IdealSheafData.saturation`: colon, annihilator, and saturation ideal
  sheaves on a scheme.
* `AlgebraicGeometry.Scheme.IdealSheafData.le_colon_iff`,
  `AlgebraicGeometry.Scheme.IdealSheafData.le_annihilator_iff`,
  `AlgebraicGeometry.Scheme.IdealSheafData.iInf_colon`,
  `AlgebraicGeometry.Scheme.IdealSheafData.colon_iSup`,
  `AlgebraicGeometry.Scheme.IdealSheafData.colon_mul`: residuated quantale universal property and
  lattice/multiplicative laws.
* `AlgebraicGeometry.Scheme.IdealSheafData.ideal_colon_of_isFiniteType_sheaf`,
  `AlgebraicGeometry.Scheme.IdealSheafData.ideal_annihilator_of_isFiniteType_sheaf`,
  `AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_colon_of_isAffine`,
  `AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_colon_map_ΓSpecIso_inv`,
  `AlgebraicGeometry.Scheme.IdealSheafData.comap_colon_of_isOpenImmersion`: affine evaluation and
  open-immersion pullback compatibility.
* `AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.inf_eq_mul_colon`,
  `AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.le_iff_eq_mul_colon`,
  `AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.colon_mul_self_left`,
  `AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.mul_le_mul_iff_right`: residual
  intersection factorization and order reflection for effective Cartier divisors.
* `AlgebraicGeometry.Scheme.IdealSheafData.ideal_saturation_of_isFiniteType_sheaf`,
  `AlgebraicGeometry.Scheme.IdealSheafData.coe_ideal_saturation_of_isFiniteType_sheaf`,
  `AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_saturation_of_isAffine`,
  `AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_saturation_map_ΓSpecIso_inv`,
  `AlgebraicGeometry.Scheme.IdealSheafData.bot_saturation_ofIdealTop_map_ΓSpecIso_inv`,
  `AlgebraicGeometry.Scheme.IdealSheafData.saturation_colon_self_of_isFiniteType_sheaf`,
  `AlgebraicGeometry.Scheme.IdealSheafData.saturation_idem_of_isFiniteType_sheaf`,
  `AlgebraicGeometry.Scheme.IdealSheafData.map_comap_compl_ι_eq_saturation`,
  `AlgebraicGeometry.Scheme.IdealSheafData.ker_compl_ι_eq_bot_saturation`,
  `AlgebraicGeometry.Scheme.IdealSheafData.ker_compl_ι_eq_iSup_annihilator_pow`,
  `AlgebraicGeometry.Scheme.IdealSheafData.ker_opens_ι_eq_bot_saturation_of_eq_compl`: saturation
  evaluation, idempotence, and schematic-closure / complement-kernel formulas.
* `AlgebraicGeometry.Scheme.IdealSheafData.instNontrivialIdealSheafDataSpecInt`,
  `AlgebraicGeometry.Scheme.IdealSheafData.colon_ofIdealTop_span_twelve_span_two_int`,
  `AlgebraicGeometry.Scheme.IdealSheafData.saturation_ofIdealTop_span_twelve_span_two_int`,
  `AlgebraicGeometry.Scheme.IdealSheafData.strict_chain_colon_saturation_span_twelve_span_two_int`:
  explicit nontrivial arithmetic witnesses on `Spec (.of ℤ)`.
-/

public section

open CategoryTheory Opposite TopologicalSpace

private lemma ideal_le_colon_iff {R : Type*} [CommSemiring R] {I J K : Ideal R} :
    K ≤ I.colon (J : Set R) ↔ K * J ≤ I :=
  ⟨fun h ↦ Ideal.mul_le.mpr fun _ hr s hs ↦ Submodule.mem_colon.mp (h hr) s hs,
    fun h _ hr ↦ Submodule.mem_colon.mpr fun _ hs ↦ h (Ideal.mul_mem_mul hr hs)⟩

private lemma map_ringEquiv_colon {A B : Type*} [CommSemiring A] [CommSemiring B]
    (e : A ≃+* B) (I J : Ideal A) :
    (I.colon (J : Set A)).map e.toRingHom =
      (I.map e.toRingHom).colon (J.map e.toRingHom : Set B) := by
  refine le_antisymm ?_ ?_
  · rw [ideal_le_colon_iff, ← Ideal.map_mul]
    exact Ideal.map_mono (ideal_le_colon_iff.mp le_rfl)
  · intro b hb
    rw [Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    refine ⟨e.symm b, Submodule.mem_colon.mpr fun a ha ↦ ?_, e.apply_symm_apply b⟩
    have hmem : b * e a ∈ I.map e.toRingHom :=
      Submodule.mem_colon.mp hb (e a) (Ideal.mem_map_of_mem e.toRingHom ha)
    obtain ⟨c, hc, hce⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp hmem
    have hca : c = e.symm b * a :=
      e.injective (by simpa [map_mul, e.apply_symm_apply] using hce)
    change e.symm b * a ∈ I
    exact hca ▸ hc

namespace Ideal

/-- Over a commutative semiring `R` with localization `S` at a multiplicative submonoid `M`,
extending ideals along `algebraMap R S` commutes with colon formation whenever the divisor ideal
`J` is finitely generated. -/
theorem map_colon_of_fg {R : Type*} [CommSemiring R] (M : Submonoid R) (S : Type*)
    [CommSemiring S] [Algebra R S] [IsLocalization M S] {I J : Ideal R} (hJ : J.FG) :
    (I.map (algebraMap R S)).colon (J.map (algebraMap R S) : Set S) =
      (I.colon (J : Set R)).map (algebraMap R S) := by
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · classical
    obtain ⟨a, u, rfl⟩ := IsLocalization.exists_mk'_eq M x
    obtain ⟨s, hs⟩ := hJ
    have hgen (g : s) : ∃ t ∈ M, t * (g.1 * a) ∈ I := by
      have hgJ : algebraMap R S g.1 ∈ J.map (algebraMap R S) :=
        Ideal.mem_map_of_mem (algebraMap R S) (hs ▸ Ideal.subset_span g.2)
      have hmul : algebraMap R S g.1 * IsLocalization.mk' S a u ∈ I.map (algebraMap R S) := by
        rw [mul_comm]
        exact Submodule.mem_colon.mp hx _ hgJ
      rw [IsLocalization.mul_mk'_eq_mk'_of_mul] at hmul
      exact (IsLocalization.mk'_mem_map_algebraMap_iff M S I (g.1 * a) u).mp hmul
    choose t htM htg using hgen
    let v : R := ∏ g ∈ s.attach, t g
    have hvM : v ∈ M := M.prod_mem fun g _ ↦ htM g
    have hva : v * a ∈ I.colon (J : Set R) := by
      rw [← hs, Ideal.colon_span, Submodule.mem_colon]
      intro b hb
      let g : s := ⟨b, hb⟩
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem t (Finset.mem_attach s g)
      have heq : (v * a) • b = c * (t g * (g.1 * a)) := by
        change ((∏ i ∈ s.attach, t i) * a) * g.1 = c * (t g * (g.1 * a))
        rw [hc]
        ring
      rw [heq]
      exact I.mul_mem_left c (htg g)
    exact (IsLocalization.mk'_mem_map_algebraMap_iff M S _ a u).mpr ⟨v, hvM, hva⟩
  · rw [ideal_le_colon_iff, ← Ideal.map_mul]
    exact Ideal.map_mono (ideal_le_colon_iff.mp le_rfl)

end Ideal

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

section DefsAndQuantale

variable {X : Scheme.{u}}

/-! ### Definitions of colon, annihilator, and saturation ideal sheaves -/

/-- The colon ideal sheaf `(I : J)` of two quasi-coherent ideal sheaves `I` and `J` on a scheme
`X`, defined via the coreflector `ofIdeals` as the largest quasi-coherent ideal sheaf on `X` whose
component on every affine open `U ⊆ X` lies in `(I.ideal U).colon (J.ideal U)`. -/
def colon (I J : X.IdealSheafData) : X.IdealSheafData :=
  ofIdeals fun U ↦ (I.ideal U).colon (J.ideal U)

/-- Definitional characterization of `colon` via `ofIdeals`. -/
theorem colon_def (I J : X.IdealSheafData) :
    I.colon J = ofIdeals fun U ↦ (I.ideal U).colon (J.ideal U) := by
  rw [colon]

/-- On every affine open `U ⊆ X`, the component ideal of `I.colon J` is contained in the ring-level
colon ideal `(I.ideal U).colon (J.ideal U)`. -/
theorem ideal_colon_le (I J : X.IdealSheafData) (U : X.affineOpens) :
    (I.colon J).ideal U ≤ (I.ideal U).colon (J.ideal U) :=
  ideal_ofIdeals_le _ U

/-- The annihilator ideal sheaf `(0 : I)` of a quasi-coherent ideal sheaf `I` on `X`. -/
def annihilator (I : X.IdealSheafData) : X.IdealSheafData :=
  (⊥ : X.IdealSheafData).colon I

/-- Definitional characterization of `annihilator` as `(⊥ : X.IdealSheafData).colon I`. -/
theorem annihilator_def (I : X.IdealSheafData) :
    I.annihilator = (⊥ : X.IdealSheafData).colon I := by
  rw [annihilator]

/-- On every affine open `U ⊆ X`, the component ideal of `I.annihilator` is contained in
`(I.ideal U).annihilator`. -/
theorem ideal_annihilator_le (I : X.IdealSheafData) (U : X.affineOpens) :
    I.annihilator.ideal U ≤ (I.ideal U).annihilator :=
  (ideal_colon_le ⊥ I U).trans_eq Submodule.bot_colon

/-- The saturation ideal sheaf `(I : J^∞) = ⨆ n : ℕ, I.colon (J ^ n)` of `I` with respect to `J`
on `X`. -/
def saturation (I J : X.IdealSheafData) : X.IdealSheafData :=
  ⨆ n : ℕ, I.colon (J ^ n)

/-- Definitional characterization of `saturation` as `⨆ n : ℕ, I.colon (J ^ n)`. -/
theorem saturation_def (I J : X.IdealSheafData) :
    I.saturation J = ⨆ n : ℕ, I.colon (J ^ n) := by
  rw [saturation]

/-! ### Unconditional residuated commutative quantale structure -/

/-- **Residuation equivalence for ideal sheaves.** Without any finiteness hypothesis on `X` or
`I, J, K`, an ideal sheaf `K` lies in `I.colon J` if and only if `K * J ≤ I`. -/
@[simp, grind =]
theorem le_colon_iff {I J K : X.IdealSheafData} : K ≤ I.colon J ↔ K * J ≤ I := by
  rw [colon_def, le_ofIdeals_iff]
  exact ⟨fun h U ↦ ideal_le_colon_iff.mp (h U), fun h U ↦ ideal_le_colon_iff.mpr (h U)⟩

/-- Right multiplication by `J` and colon division by `J` form a Galois connection on
`X.IdealSheafData`. -/
theorem gc_mul_colon (J : X.IdealSheafData) : GaloisConnection (· * J) (·.colon J) :=
  fun _ _ ↦ le_colon_iff.symm

/-- Counit of colon residuation: `(I : J) · J ≤ I`. -/
theorem colon_mul_le (I J : X.IdealSheafData) : I.colon J * J ≤ I :=
  le_colon_iff.mp le_rfl

/-- Commuted counit of colon residuation: `J · (I : J) ≤ I`. -/
theorem mul_colon_le (I J : X.IdealSheafData) : J * I.colon J ≤ I :=
  (mul_comm J (I.colon J)).trans_le (colon_mul_le I J)

/-- Every ideal sheaf `I` is contained in `I.colon J`. -/
theorem le_colon_self (I J : X.IdealSheafData) : I ≤ I.colon J :=
  le_colon_iff.mpr fun _ ↦ Ideal.mul_le_left

/-- An ideal sheaf `K` lies in `I.annihilator` if and only if `K * I = ⊥`. -/
@[simp, grind =]
theorem le_annihilator_iff {I K : X.IdealSheafData} : K ≤ I.annihilator ↔ K * I = ⊥ := by
  rw [annihilator_def, le_colon_iff, le_bot_iff]

/-- Multiplying `I.annihilator` on the right by `I` gives `⊥`. -/
@[simp, grind =]
theorem annihilator_mul (I : X.IdealSheafData) : I.annihilator * I = ⊥ :=
  le_annihilator_iff.mp le_rfl

/-- Multiplying `I` on the right by `I.annihilator` gives `⊥`. -/
@[simp, grind =]
theorem mul_annihilator (I : X.IdealSheafData) : I * I.annihilator = ⊥ :=
  (mul_comm I I.annihilator).trans (annihilator_mul I)

/-- Dividing an ideal sheaf by `⊤` leaves it unchanged. -/
@[simp, grind =]
theorem colon_top (I : X.IdealSheafData) : I.colon ⊤ = I :=
  le_antisymm (by simpa using colon_mul_le I ⊤) (le_colon_self I ⊤)

/-- Dividing any ideal sheaf by `⊥` yields `⊤`. -/
@[simp, grind =]
theorem colon_bot (I : X.IdealSheafData) : I.colon ⊥ = ⊤ :=
  eq_top_iff.mpr (le_colon_iff.mpr (by simp))

/-- Dividing `⊤` by any ideal sheaf yields `⊤`. -/
@[simp, grind =]
theorem top_colon (J : X.IdealSheafData) : (⊤ : X.IdealSheafData).colon J = ⊤ :=
  eq_top_iff.mpr (le_colon_iff.mpr le_top)

/-- The colon ideal sheaf `I.colon J` equals `⊤` if and only if `J ≤ I`. -/
@[simp, grind =]
theorem colon_eq_top_iff {I J : X.IdealSheafData} : I.colon J = ⊤ ↔ J ≤ I := by
  rw [← top_le_iff, le_colon_iff, top_mul]

/-- The annihilator of the zero ideal sheaf `⊥` is `⊤`. -/
@[simp, grind =]
theorem annihilator_bot : (⊥ : X.IdealSheafData).annihilator = ⊤ :=
  colon_bot ⊥

/-- The annihilator of the unit ideal sheaf `⊤` is `⊥`. -/
@[simp, grind =]
theorem annihilator_top : (⊤ : X.IdealSheafData).annihilator = ⊥ := by
  rw [annihilator_def, colon_top]

/-- The annihilator of `I` equals `⊤` if and only if `I = ⊥`. -/
@[simp, grind =]
theorem annihilator_eq_top_iff {I : X.IdealSheafData} : I.annihilator = ⊤ ↔ I = ⊥ := by
  rw [annihilator_def, colon_eq_top_iff, le_bot_iff]

/-- Colon formation is monotone in its first argument. -/
theorem colon_mono_left {I₁ I₂ : X.IdealSheafData} (h : I₁ ≤ I₂) (J : X.IdealSheafData) :
    I₁.colon J ≤ I₂.colon J :=
  (gc_mul_colon J).monotone_u h

/-- Colon formation is antitone in its second argument. -/
theorem colon_anti_right (I : X.IdealSheafData) {J₁ J₂ : X.IdealSheafData} (h : J₁ ≤ J₂) :
    I.colon J₂ ≤ I.colon J₁ :=
  le_colon_iff.mpr ((show I.colon J₂ * J₁ ≤ I.colon J₂ * J₂ from
    fun U ↦ Ideal.mul_mono_right (h U)).trans (colon_mul_le I J₂))

/-- Joint monotonicity-antitonicity of `colon`. -/
theorem colon_mono {I₁ I₂ J₁ J₂ : X.IdealSheafData} (hI : I₁ ≤ I₂) (hJ : J₂ ≤ J₁) :
    I₁.colon J₁ ≤ I₂.colon J₂ :=
  (colon_mono_left hI J₁).trans (colon_anti_right I₂ hJ)

/-- Taking the annihilator reverses inclusions of ideal sheaves. -/
theorem annihilator_anti {I₁ I₂ : X.IdealSheafData} (h : I₁ ≤ I₂) :
    I₂.annihilator ≤ I₁.annihilator :=
  colon_anti_right ⊥ h

/-- Ideal-sheaf multiplication distributes on the right over arbitrary indexed suprema. -/
theorem iSup_mul {ι : Sort*} (I : ι → X.IdealSheafData) (J : X.IdealSheafData) :
    (⨆ i, I i) * J = ⨆ i, I i * J :=
  (gc_mul_colon J).l_iSup

/-- Ideal-sheaf multiplication distributes on the left over arbitrary indexed suprema. -/
theorem mul_iSup {ι : Sort*} (I : X.IdealSheafData) (J : ι → X.IdealSheafData) :
    I * (⨆ i, J i) = ⨆ i, I * J i := by
  rw [mul_comm, iSup_mul]
  exact iSup_congr fun i ↦ mul_comm (J i) I

/-- Ideal-sheaf multiplication distributes on the right over arbitrary set suprema. -/
theorem sSup_mul (S : Set X.IdealSheafData) (J : X.IdealSheafData) :
    sSup S * J = ⨆ I ∈ S, I * J :=
  (gc_mul_colon J).l_sSup

/-- Ideal-sheaf multiplication distributes on the left over arbitrary set suprema. -/
theorem mul_sSup (I : X.IdealSheafData) (S : Set X.IdealSheafData) :
    I * sSup S = ⨆ J ∈ S, I * J := by
  rw [mul_comm, sSup_mul]
  exact iSup_congr fun J ↦ iSup_congr fun _ ↦ mul_comm J I

/-- Colon division preserves binary infima in its first argument. -/
@[simp, grind =]
theorem inf_colon (I₁ I₂ J : X.IdealSheafData) :
    (I₁ ⊓ I₂).colon J = I₁.colon J ⊓ I₂.colon J :=
  (gc_mul_colon J).u_inf

/-- Colon division preserves arbitrary indexed infima in its first argument. -/
@[simp, grind =]
theorem iInf_colon {ι : Sort*} (I : ι → X.IdealSheafData) (J : X.IdealSheafData) :
    (⨅ i, I i).colon J = ⨅ i, (I i).colon J :=
  (gc_mul_colon J).u_iInf

/-- Colon division converts binary suprema in its second argument into infima. -/
@[simp, grind =]
theorem colon_sup (I J₁ J₂ : X.IdealSheafData) :
    I.colon (J₁ ⊔ J₂) = I.colon J₁ ⊓ I.colon J₂ :=
  eq_of_forall_le_iff fun K ↦ by
    rw [le_colon_iff, mul_inf, sup_le_iff, le_inf_iff, le_colon_iff, le_colon_iff]

/-- Colon division converts arbitrary indexed suprema in its second argument into infima. -/
@[simp, grind =]
theorem colon_iSup {ι : Sort*} (I : X.IdealSheafData) (J : ι → X.IdealSheafData) :
    I.colon (⨆ i, J i) = ⨅ i, I.colon (J i) :=
  eq_of_forall_le_iff fun K ↦ by
    rw [le_colon_iff, mul_iSup, iSup_le_iff, le_iInf_iff]
    exact forall_congr' fun _ ↦ le_colon_iff.symm

/-- Iterated colon division equals colon division by the product:
`I.colon (J₁ * J₂) = (I.colon J₁).colon J₂`. -/
theorem colon_mul (I J₁ J₂ : X.IdealSheafData) :
    I.colon (J₁ * J₂) = (I.colon J₁).colon J₂ :=
  eq_of_forall_le_iff fun K ↦ by
    rw [le_colon_iff, le_colon_iff, le_colon_iff, mul_assoc, mul_comm J₁ J₂, ← mul_assoc]

/-- Right arguments of iterated colon division commute. -/
theorem colon_comm_right (I J₁ J₂ : X.IdealSheafData) :
    (I.colon J₁).colon J₂ = (I.colon J₂).colon J₁ := by
  rw [← colon_mul, mul_comm, colon_mul]

end DefsAndQuantale

section AffineAndOpen

variable {X : Scheme.{u}}

/-! ### Affine evaluation and open-immersion commutation for finite-type divisors -/

/-- When `J.sheaf` is of finite type on `X`, the colon ideal sheaf `I.colon J` evaluates
sectionwise on every affine open `U ⊆ X` as `(I.ideal U).colon (J.ideal U)`. -/
@[simp, grind =]
theorem ideal_colon_of_isFiniteType_sheaf (I J : X.IdealSheafData) [J.sheaf.IsFiniteType]
    (U : X.affineOpens) :
    (I.colon J).ideal U = (I.ideal U).colon (J.ideal U) := by
  let C : X.IdealSheafData :=
    { ideal := fun V ↦ (I.ideal V).colon (J.ideal V)
      map_ideal_basicOpen := fun V f ↦ by
        have := V.2.isLocalization_basicOpen f
        have hfg : (J.ideal V).FG := fg_ideal_of_isFiniteType_sheaf J V
        have halg : (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom =
            algebraMap Γ(X, V) Γ(X, X.basicOpen f) := rfl
        rw [← I.map_ideal_basicOpen V f, ← J.map_ideal_basicOpen V f, halg]
        exact (Ideal.map_colon_of_fg (.powers f) Γ(X, X.basicOpen f) hfg).symm }
  change (ofIdeals C.ideal).ideal U = C.ideal U
  rw [ofIdeals_ideal]

/-- When `I.sheaf` is of finite type on `X`, the annihilator ideal sheaf `I.annihilator` evaluates
sectionwise on every affine open `U ⊆ X` as `(I.ideal U).annihilator`. -/
@[simp, grind =]
theorem ideal_annihilator_of_isFiniteType_sheaf (I : X.IdealSheafData) [I.sheaf.IsFiniteType]
    (U : X.affineOpens) :
    I.annihilator.ideal U = (I.ideal U).annihilator := by
  rw [annihilator_def, ideal_colon_of_isFiniteType_sheaf, ideal_bot, Pi.bot_apply,
    Submodule.bot_colon]

private lemma ideal_top_ofIdealTop [IsAffine X] (K : Ideal Γ(X, ⊤)) :
    (ofIdealTop K).ideal ⟨⊤, isAffineOpen_top X⟩ = K :=
  equivOfIsAffine.apply_symm_apply K

/-- On an affine scheme `X`, `ofIdealTop` commutes with colon formation for arbitrary ideals
`I, J : Ideal Γ(X, ⊤)` of global sections. -/
theorem ofIdealTop_colon_of_isAffine [IsAffine X] (I J : Ideal Γ(X, ⊤)) :
    (ofIdealTop I).colon (ofIdealTop J) = ofIdealTop (I.colon (J : Set Γ(X, ⊤))) := by
  refine le_antisymm ?_ ?_
  · refine le_of_isAffine ((ideal_colon_le (ofIdealTop I) (ofIdealTop J)
      ⟨⊤, isAffineOpen_top X⟩).trans_eq ?_)
    rw [ideal_top_ofIdealTop, ideal_top_ofIdealTop, ideal_top_ofIdealTop]
  · rw [le_colon_iff, ← ofIdealTop_mul]
    refine le_of_isAffine ?_
    rw [ideal_top_ofIdealTop, ideal_top_ofIdealTop]
    exact ideal_le_colon_iff.mp le_rfl

/-- On an affine scheme `X`, `ofIdealTop` commutes with taking annihilators for any ideal `J` of
global sections. -/
theorem ofIdealTop_annihilator_of_isAffine [IsAffine X] (J : Ideal Γ(X, ⊤)) :
    (ofIdealTop J).annihilator = ofIdealTop J.annihilator := by
  have hbot : (⊥ : X.IdealSheafData) = ofIdealTop ⊥ :=
    ((ofIdealTop_eq_bot_iff ⊥).mpr rfl).symm
  rw [annihilator_def, hbot, ofIdealTop_colon_of_isAffine, Submodule.bot_colon]

/-- On `Spec R`, colon division of ideal sheaves associated to ideals `I, J : Ideal R` via
`(Scheme.ΓSpecIso R).inv.hom` corresponds to the colon ideal `I.colon (J : Set R)`. -/
theorem ofIdealTop_colon_map_ΓSpecIso_inv {R : CommRingCat.{u}} (I J : Ideal R) :
    (ofIdealTop (I.map (Scheme.ΓSpecIso R).inv.hom)).colon
        (ofIdealTop (J.map (Scheme.ΓSpecIso R).inv.hom)) =
      ofIdealTop ((I.colon (J : Set R)).map (Scheme.ΓSpecIso R).inv.hom) := by
  let e : R ≃+* Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  have he : (Scheme.ΓSpecIso R).inv.hom = e.toRingHom := rfl
  rw [he, ofIdealTop_colon_of_isAffine, ← map_ringEquiv_colon e I J]

/-- On `Spec R`, the annihilator of the ideal sheaf associated to `J : Ideal R` corresponds to the
ring-level annihilator `J.annihilator`. -/
theorem ofIdealTop_annihilator_map_ΓSpecIso_inv {R : CommRingCat.{u}} (J : Ideal R) :
    (ofIdealTop (J.map (Scheme.ΓSpecIso R).inv.hom)).annihilator =
      ofIdealTop (J.annihilator.map (Scheme.ΓSpecIso R).inv.hom) := by
  have hbot : (⊥ : (Spec R).IdealSheafData) =
      ofIdealTop ((⊥ : Ideal R).map (Scheme.ΓSpecIso R).inv.hom) := by
    rw [Ideal.map_bot, eq_comm, ofIdealTop_eq_bot_iff]
  rw [annihilator_def, hbot, ofIdealTop_colon_map_ΓSpecIso_inv, Submodule.bot_colon]

/-- Pulling back along an open immersion `j : V ⟶ X` commutes with colon division whenever
`J.sheaf` is of finite type on `X`. -/
theorem comap_colon_of_isOpenImmersion (I J : X.IdealSheafData) [J.sheaf.IsFiniteType]
    {V : Scheme.{u}} (j : V ⟶ X) [IsOpenImmersion j] :
    (I.colon J).comap j = (I.comap j).colon (J.comap j) := by
  have : (J.comap j).sheaf.IsFiniteType := isFiniteType_sheaf_comap J j
  ext W : 2
  rw [ideal_comap_of_isOpenImmersion, ideal_colon_of_isFiniteType_sheaf,
    ideal_colon_of_isFiniteType_sheaf, ideal_comap_of_isOpenImmersion,
    ideal_comap_of_isOpenImmersion]
  let e := (j.appIso W).commRingCatIsoToRingEquiv
  have h (K : Ideal Γ(X, j ''ᵁ W)) : K.comap (j.appIso W).inv.hom = K.map e.toRingHom :=
    Ideal.comap_symm e
  rw [h, h, h]
  exact map_ringEquiv_colon e _ _

end AffineAndOpen

section EffectiveCartier

variable {X : Scheme.{u}}

/-! ### Effective Cartier residual factorization and order reflection -/

/-- **Residual intersection formula for effective Cartier divisors.** For an effective Cartier
divisor ideal sheaf `D` and any ideal sheaf `I` on `X`, `I ⊓ D = D * I.colon D`. -/
theorem IsEffectiveCartier.inf_eq_mul_colon {D : X.IdealSheafData} (hD : D.IsEffectiveCartier)
    (I : X.IdealSheafData) :
    I ⊓ D = D * I.colon D := by
  have : D.sheaf.IsFiniteType := hD.isFiniteType_sheaf
  choose U hxU a _ hUa using (isEffectiveCartier_iff D).mp hD
  refine ext_of_iSup_eq_top U (eq_top_iff.mpr fun x _ ↦ Opens.mem_iSup.mpr ⟨x, hxU x⟩) fun x ↦ ?_
  rw [ideal_inf, Pi.inf_apply, ideal_mul, Pi.mul_apply, ideal_colon_of_isFiniteType_sheaf,
    hUa x, Ideal.colon_span, Ideal.inf_span_singleton_eq_span_singleton_mul_colon]

/-- For an effective Cartier divisor ideal sheaf `D` on `X`, an ideal sheaf `I` satisfies `I ≤ D`
if and only if `I = D * I.colon D`. -/
theorem IsEffectiveCartier.le_iff_eq_mul_colon {D : X.IdealSheafData} (hD : D.IsEffectiveCartier)
    {I : X.IdealSheafData} :
    I ≤ D ↔ I = D * I.colon D := by
  rw [← inf_eq_left, hD.inf_eq_mul_colon, eq_comm]

/-- Left multiplication by an effective Cartier divisor ideal sheaf `D` is left-invertible under
colon division: `(D * K).colon D = K`. -/
theorem IsEffectiveCartier.colon_mul_self_left {D : X.IdealSheafData} (hD : D.IsEffectiveCartier)
    (K : X.IdealSheafData) :
    (D * K).colon D = K := by
  have hle : D * K ≤ D := fun _ ↦ Ideal.mul_le_left
  exact hD.mul_left_cancel ((hD.inf_eq_mul_colon (D * K)).symm.trans (inf_eq_left.mpr hle))

/-- Right multiplication by an effective Cartier divisor ideal sheaf `D` is invertible under colon
division by `D`: `(K * D).colon D = K`. -/
theorem IsEffectiveCartier.colon_mul_self_right {D : X.IdealSheafData} (hD : D.IsEffectiveCartier)
    (K : X.IdealSheafData) :
    (K * D).colon D = K := by
  rw [mul_comm, hD.colon_mul_self_left]

/-- Left multiplication by an effective Cartier divisor ideal sheaf `D` reflects the partial order:
`D * K₁ ≤ D * K₂ ↔ K₁ ≤ K₂`. -/
theorem IsEffectiveCartier.mul_le_mul_iff_right {D : X.IdealSheafData} (hD : D.IsEffectiveCartier)
    {K₁ K₂ : X.IdealSheafData} :
    D * K₁ ≤ D * K₂ ↔ K₁ ≤ K₂ := by
  rw [mul_comm D K₁, ← le_colon_iff, hD.colon_mul_self_left]

/-- Right multiplication by an effective Cartier divisor ideal sheaf `D` reflects the partial
order: `K₁ * D ≤ K₂ * D ↔ K₁ ≤ K₂`. -/
theorem IsEffectiveCartier.mul_le_mul_iff_left {D : X.IdealSheafData} (hD : D.IsEffectiveCartier)
    {K₁ K₂ : X.IdealSheafData} :
    K₁ * D ≤ K₂ * D ↔ K₁ ≤ K₂ := by
  rw [← le_colon_iff, hD.colon_mul_self_right]

end EffectiveCartier

section Saturation

variable {X : Scheme.{u}}

/-! ### Saturation, idempotence, and the geometric schematic-closure identity -/

/-- The ascending sequence `n ↦ I.colon (J ^ n)` of iterated colon ideal sheaves is monotone on
`ℕ`. -/
theorem monotone_colon_pow (I J : X.IdealSheafData) :
    Monotone fun n : ℕ ↦ I.colon (J ^ n) :=
  fun _ _ hmn ↦ colon_anti_right I fun _ ↦ Ideal.pow_le_pow_right hmn

/-- Every stage `I.colon (J ^ n)` is contained in `I.saturation J`. -/
theorem colon_pow_le_saturation (I J : X.IdealSheafData) (n : ℕ) :
    I.colon (J ^ n) ≤ I.saturation J :=
  le_iSup (fun m : ℕ ↦ I.colon (J ^ m)) n

/-- Every ideal sheaf `I` is contained in its saturation `I.saturation J`. -/
theorem le_saturation (I J : X.IdealSheafData) : I ≤ I.saturation J := by
  calc
    I = I.colon (J ^ 0) := by rw [pow_zero, one_eq_top, colon_top]
    _ ≤ I.saturation J := colon_pow_le_saturation I J 0

/-- The single-step colon ideal sheaf `I.colon J` is contained in `I.saturation J`. -/
theorem colon_le_saturation (I J : X.IdealSheafData) : I.colon J ≤ I.saturation J := by
  calc
    I.colon J = I.colon (J ^ 1) := by rw [pow_one]
    _ ≤ I.saturation J := colon_pow_le_saturation I J 1

/-- Saturating an ideal sheaf by `⊤` leaves it unchanged. -/
@[simp, grind =]
theorem saturation_top (I : X.IdealSheafData) : I.saturation ⊤ = I := by
  rw [saturation_def]
  simp_rw [← one_eq_top, one_pow, one_eq_top, colon_top]
  exact iSup_const

/-- Saturating any ideal sheaf by `⊥` yields `⊤`. -/
@[simp, grind =]
theorem saturation_bot (I : X.IdealSheafData) : I.saturation ⊥ = ⊤ :=
  eq_top_iff.mpr ((colon_bot I).symm.trans_le (colon_le_saturation I ⊥))

/-- Saturating `⊤` by any ideal sheaf yields `⊤`. -/
@[simp, grind =]
theorem top_saturation (J : X.IdealSheafData) : (⊤ : X.IdealSheafData).saturation J = ⊤ :=
  eq_top_iff.mpr (le_saturation ⊤ J)

/-- When `J.sheaf` is of finite type on `X`, the saturation ideal sheaf `I.saturation J` evaluates
on each affine open `U ⊆ X` as `⨆ n : ℕ, (I.ideal U).colon (J.ideal U ^ n)`. -/
theorem ideal_saturation_of_isFiniteType_sheaf (I J : X.IdealSheafData) [J.sheaf.IsFiniteType]
    (U : X.affineOpens) :
    (I.saturation J).ideal U =
      ⨆ n : ℕ, (I.ideal U).colon ((J.ideal U ^ n : Ideal Γ(X, U)) : Set Γ(X, U)) := by
  have hFT (n : ℕ) : (J ^ n).sheaf.IsFiniteType := isFiniteType_sheaf_pow J n
  rw [saturation_def, ideal_iSup, iSup_apply]
  exact iSup_congr fun n ↦ by
    rw [ideal_colon_of_isFiniteType_sheaf, ideal_pow, Pi.pow_apply]

/-- When `J.sheaf` is of finite type on `X`, the carrier set of `(I.saturation J).ideal U` on any
affine open `U ⊆ X` equals the ascending set-theoretic union of
`(I.ideal U).colon (J.ideal U ^ n)`. -/
theorem coe_ideal_saturation_of_isFiniteType_sheaf (I J : X.IdealSheafData) [J.sheaf.IsFiniteType]
    (U : X.affineOpens) :
    ((I.saturation J).ideal U : Set Γ(X, U)) =
      ⋃ n : ℕ,
        ((I.ideal U).colon ((J.ideal U ^ n : Ideal Γ(X, U)) : Set Γ(X, U)) : Set Γ(X, U)) := by
  rw [ideal_saturation_of_isFiniteType_sheaf]
  have hmono : Monotone fun n : ℕ ↦
      (I.ideal U).colon ((J.ideal U ^ n : Ideal Γ(X, U)) : Set Γ(X, U)) :=
    fun _ _ hmn ↦ Submodule.colon_mono le_rfl (Ideal.pow_le_pow_right hmn)
  exact Submodule.coe_iSup_of_directed _ hmono.directed_le

/-- On an affine scheme `X`, `ofIdealTop` commutes with saturation for arbitrary ideals
`I, J : Ideal Γ(X, ⊤)` of global sections. -/
theorem ofIdealTop_saturation_of_isAffine [IsAffine X] (I J : Ideal Γ(X, ⊤)) :
    (ofIdealTop I).saturation (ofIdealTop J) =
      ofIdealTop (⨆ n : ℕ, I.colon ((J ^ n : Ideal Γ(X, ⊤)) : Set Γ(X, ⊤))) := by
  rw [saturation_def]
  simp_rw [← ofIdealTop_pow, ofIdealTop_colon_of_isAffine, ← equivOfIsAffine_symm_apply]
  exact (equivOfIsAffine.symm.toOrderIso.map_iSup _).symm

/-- On `Spec R`, saturation of ideal sheaves associated to ideals `I, J : Ideal R` via
`(Scheme.ΓSpecIso R).inv.hom` corresponds to the ring-level saturation ideal
`⨆ n : ℕ, I.colon (J ^ n)`. -/
theorem ofIdealTop_saturation_map_ΓSpecIso_inv {R : CommRingCat.{u}} (I J : Ideal R) :
    (ofIdealTop (I.map (Scheme.ΓSpecIso R).inv.hom)).saturation
        (ofIdealTop (J.map (Scheme.ΓSpecIso R).inv.hom)) =
      ofIdealTop ((⨆ n : ℕ, I.colon ((J ^ n : Ideal R) : Set R)).map
        (Scheme.ΓSpecIso R).inv.hom) := by
  let e : R ≃+* Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  have he : (Scheme.ΓSpecIso R).inv.hom = e.toRingHom := rfl
  rw [ofIdealTop_saturation_of_isAffine, he, Ideal.map_iSup]
  congr 1
  exact iSup_congr fun n ↦ by
    rw [← Ideal.map_pow, ← map_ringEquiv_colon e I (J ^ n)]

/-- On `Spec R`, saturating `⊥` with respect to the ideal sheaf associated to `J : Ideal R` yields
the ideal sheaf associated to `⨆ n : ℕ, (J ^ n).annihilator`. -/
theorem bot_saturation_ofIdealTop_map_ΓSpecIso_inv {R : CommRingCat.{u}} (J : Ideal R) :
    (⊥ : (Spec R).IdealSheafData).saturation (ofIdealTop (J.map (Scheme.ΓSpecIso R).inv.hom)) =
      ofIdealTop ((⨆ n : ℕ, (J ^ n).annihilator).map (Scheme.ΓSpecIso R).inv.hom) := by
  have hbot : (⊥ : (Spec R).IdealSheafData) =
      ofIdealTop ((⊥ : Ideal R).map (Scheme.ΓSpecIso R).inv.hom) := by
    rw [Ideal.map_bot, eq_comm, ofIdealTop_eq_bot_iff]
  rw [hbot, ofIdealTop_saturation_map_ΓSpecIso_inv]
  simp_rw [Submodule.bot_colon]

/-- When `J.sheaf` is of finite type on `X`, saturating `I` with respect to `J` stabilizes under
further colon division by `J`. -/
@[simp, grind =]
theorem saturation_colon_self_of_isFiniteType_sheaf (I J : X.IdealSheafData)
    [J.sheaf.IsFiniteType] :
    (I.saturation J).colon J = I.saturation J := by
  refine le_antisymm (fun U r hr ↦ ?_) (le_colon_self (I.saturation J) J)
  classical
  rw [ideal_colon_of_isFiniteType_sheaf] at hr
  obtain ⟨s, hs⟩ := fg_ideal_of_isFiniteType_sheaf J U
  have hgen (g : s) : ∃ n : ℕ,
      r * g.1 ∈ (I.ideal U).colon ((J.ideal U ^ n : Ideal Γ(X, U)) : Set Γ(X, U)) := by
    have hmem : r * g.1 ∈ ((I.saturation J).ideal U : Set Γ(X, U)) :=
      Submodule.mem_colon.mp hr g.1 (hs ▸ Ideal.subset_span g.2)
    rw [coe_ideal_saturation_of_isFiniteType_sheaf, Set.mem_iUnion] at hmem
    exact hmem
  choose n hn using hgen
  let N : ℕ := s.attach.sup n
  have hrN : r ∈ ((I.ideal U).colon ((J.ideal U ^ N : Ideal Γ(X, U)) : Set Γ(X, U))).colon
      (J.ideal U : Set Γ(X, U)) := by
    have hJspan : (J.ideal U : Set Γ(X, U)) = (Ideal.span (s : Set Γ(X, U)) : Set Γ(X, U)) :=
      congrArg SetLike.coe hs.symm
    rw [hJspan, Ideal.colon_span, Submodule.mem_colon]
    intro b hb
    let g : s := ⟨b, hb⟩
    have hle : n g ≤ N := Finset.le_sup (Finset.mem_attach s g)
    exact Submodule.colon_mono le_rfl (Ideal.pow_le_pow_right hle) (hn g)
  have hrN1 : r ∈ (I.ideal U).colon ((J.ideal U ^ (N + 1) : Ideal Γ(X, U)) : Set Γ(X, U)) := by
    have hspan : Ideal.span {r} * J.ideal U * J.ideal U ^ N ≤ I.ideal U :=
      ideal_le_colon_iff.mp (ideal_le_colon_iff.mp ((Ideal.span_singleton_le_iff_mem _).mpr hrN))
    rw [mul_assoc, ← pow_succ'] at hspan
    exact (Ideal.span_singleton_le_iff_mem _).mp (ideal_le_colon_iff.mpr hspan)
  rw [ideal_saturation_of_isFiniteType_sheaf]
  exact le_iSup
    (fun m : ℕ ↦ (I.ideal U).colon ((J.ideal U ^ m : Ideal Γ(X, U)) : Set Γ(X, U))) (N + 1) hrN1

/-- When `J.sheaf` is of finite type on `X`, saturation with respect to `J` is idempotent. -/
@[simp, grind =]
theorem saturation_idem_of_isFiniteType_sheaf (I J : X.IdealSheafData) [J.sheaf.IsFiniteType] :
    (I.saturation J).saturation J = I.saturation J := by
  have hpow (n : ℕ) : (I.saturation J).colon (J ^ n) = I.saturation J := by
    induction n with
    | zero => rw [pow_zero, one_eq_top, colon_top]
    | succ n ih => rw [pow_succ, colon_mul, ih, saturation_colon_self_of_isFiniteType_sheaf]
  rw [saturation_def]
  simp_rw [hpow]
  exact iSup_const

private lemma ideal_le_of_comap_ι_le {K L : X.IdealSheafData} (B : X.affineOpens)
    (h : K.comap B.1.ι ≤ L.comap B.1.ι) :
    K.ideal B ≤ L.ideal B := by
  rw [comap_ι_eq_ofIdealTop, comap_ι_eq_ofIdealTop, ← equivOfIsAffine_symm_apply,
    ← equivOfIsAffine_symm_apply, map_le_map_iff, Ideal.map_le_iff_le_comap,
    Ideal.comap_map_of_bijective _ (ConcreteCategory.bijective_of_isIso B.1.topIso.inv)] at h
  exact h

/-- **Geometric schematic-closure identity for saturation.** When `J.sheaf` is of finite type on
`X`, pushing forward the restriction of any ideal sheaf `I` along the open complement immersion
`Scheme.Opens.ι J.support.compl : X \ Supp(J) ⟶ X` yields the saturation `I.saturation J`. -/
theorem map_comap_compl_ι_eq_saturation (I J : X.IdealSheafData) [J.sheaf.IsFiniteType] :
    (I.comap (Scheme.Opens.ι J.support.compl)).map (Scheme.Opens.ι J.support.compl) =
      I.saturation J := by
  let j := Scheme.Opens.ι J.support.compl
  refine le_antisymm (fun U s hs ↦ ?_) ?_
  · have hrad : J.ideal U ≤ ((I.ideal U).colon {s}).radical := by
      intro f hf
      let B : X.affineOpens := X.affineBasicOpen f
      have hbf : B.1 ≤ J.support.compl := by
        intro x hx
        have hx' : x ∈ X.basicOpen f := hx
        have hxU : x ∈ U.1 := X.basicOpen_le f hx'
        change x ∉ J.support
        rw [J.mem_support_iff_of_mem hxU, X.mem_zeroLocus_iff]
        exact fun hall ↦ hall f hf hx'
      have hcomap : ((I.comap j).map j).comap B.1.ι ≤ I.comap B.1.ι := by
        calc
          ((I.comap j).map j).comap B.1.ι
              = ((I.comap j).map j).comap (X.homOfLE hbf ≫ j) := by rw [X.homOfLE_ι hbf]
          _ = (((I.comap j).map j).comap j).comap (X.homOfLE hbf) := comap_comp _ _ _
          _ ≤ (I.comap j).comap (X.homOfLE hbf) := comap_mono _ (comap_map_le _ _)
          _ = I.comap (X.homOfLE hbf ≫ j) := (comap_comp _ _ _).symm
          _ = I.comap B.1.ι := by rw [X.homOfLE_ι hbf]
      have hideal : ((I.comap j).map j).ideal B ≤ I.ideal B :=
        ideal_le_of_comap_ι_le B hcomap
      have hsB : algebraMap Γ(X, U) Γ(X, X.basicOpen f) s ∈
          (I.ideal U).map (algebraMap Γ(X, U) Γ(X, X.basicOpen f)) := by
        have halg : (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom =
            algebraMap Γ(X, U) Γ(X, X.basicOpen f) := rfl
        rw [← halg, I.map_ideal_basicOpen U f]
        exact hideal ((((I.comap j).map j).map_ideal_basicOpen U f).symm ▸
          Ideal.mem_map_of_mem _ hs)
      have := U.2.isLocalization_basicOpen f
      rw [← IsLocalization.mk'_one (M := .powers f) Γ(X, X.basicOpen f) s,
        IsLocalization.mk'_mem_map_algebraMap_iff (.powers f) Γ(X, X.basicOpen f)] at hsB
      obtain ⟨_, ⟨n, rfl⟩, hmn⟩ := hsB
      exact ⟨n, Submodule.mem_colon_singleton.mpr hmn⟩
    obtain ⟨M, hM⟩ :=
      Ideal.exists_pow_le_of_le_radical_of_fg hrad (fg_ideal_of_isFiniteType_sheaf J U)
    have hsM : s ∈ (I.ideal U).colon ((J.ideal U ^ M : Ideal Γ(X, U)) : Set Γ(X, U)) :=
      Submodule.mem_colon.mpr fun y hy ↦ by
        change s * y ∈ I.ideal U
        rw [mul_comm]
        exact Submodule.mem_colon_singleton.mp (hM hy)
    rw [ideal_saturation_of_isFiniteType_sheaf]
    exact le_iSup
      (fun m : ℕ ↦ (I.ideal U).colon ((J.ideal U ^ m : Ideal Γ(X, U)) : Set Γ(X, U))) M hsM
  · have hJtop : J.comap j = ⊤ :=
      (comap_eq_top_iff J j).mpr (Opens.ext (Set.eq_univ_of_forall fun x ↦ x.2))
    rw [saturation_def]
    refine iSup_le fun n ↦ le_map_iff_comap_le.mpr ?_
    calc
      (I.colon (J ^ n)).comap j
          = (I.colon (J ^ n)).comap j * ⊤ := (mul_top _).symm
      _ = (I.colon (J ^ n)).comap j * (J.comap j) ^ n := by rw [hJtop, ← one_eq_top, one_pow]
      _ = (I.colon (J ^ n)).comap j * (J ^ n).comap j := by rw [comap_pow]
      _ = (I.colon (J ^ n) * J ^ n).comap j := (comap_mul _ _ j).symm
      _ ≤ I.comap j := comap_mono j (colon_mul_le I (J ^ n))

/-- When `J.sheaf` is of finite type on `X`, the kernel ideal sheaf of the open complement
immersion `Scheme.Opens.ι J.support.compl` equals `(⊥ : X.IdealSheafData).saturation J`. -/
theorem ker_compl_ι_eq_bot_saturation (J : X.IdealSheafData) [J.sheaf.IsFiniteType] :
    (Scheme.Opens.ι J.support.compl).ker = (⊥ : X.IdealSheafData).saturation J := by
  rw [← map_bot, ← comap_bot (Scheme.Opens.ι J.support.compl), map_comap_compl_ι_eq_saturation]

/-- When `J.sheaf` is of finite type on `X`, the kernel ideal sheaf of
`Scheme.Opens.ι J.support.compl` equals the ascending supremum `⨆ n : ℕ, (J ^ n).annihilator`. -/
theorem ker_compl_ι_eq_iSup_annihilator_pow (J : X.IdealSheafData) [J.sheaf.IsFiniteType] :
    (Scheme.Opens.ι J.support.compl).ker = ⨆ n : ℕ, (J ^ n).annihilator := by
  rw [ker_compl_ι_eq_bot_saturation, saturation_def]
  rfl

/-- Convenience transport of `ker_compl_ι_eq_bot_saturation` to any open subscheme `W : X.Opens`
equal to `J.support.compl`. -/
theorem ker_opens_ι_eq_bot_saturation_of_eq_compl {W : X.Opens} (J : X.IdealSheafData)
    [J.sheaf.IsFiniteType] (hW : W = J.support.compl) :
    W.ι.ker = (⊥ : X.IdealSheafData).saturation J := by
  subst hW
  exact ker_compl_ι_eq_bot_saturation J

end Saturation

section IntWitnesses

/-! ### Explicit arithmetic witnesses on `Spec (.of ℤ)` -/

private lemma bijective_ΓSpecIso_inv_int :
    Function.Bijective (Scheme.ΓSpecIso (.of ℤ)).inv.hom :=
  ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℤ)).inv

private lemma ofIdealTop_map_ΓSpecIso_inv_le_iff_int {I J : Ideal ℤ} :
    ofIdealTop (I.map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) ≤
      ofIdealTop (J.map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) ↔ I ≤ J := by
  rw [← equivOfIsAffine_symm_apply, ← equivOfIsAffine_symm_apply, map_le_map_iff,
    Ideal.map_le_iff_le_comap, Ideal.comap_map_of_bijective _ bijective_ΓSpecIso_inv_int]

private lemma colon_span_twelve_span_two_int :
    (Ideal.span {(12 : ℤ)}).colon (Ideal.span {(2 : ℤ)} : Set ℤ) = Ideal.span {(6 : ℤ)} := by
  rw [Ideal.colon_span]
  refine le_antisymm (fun r hr ↦ ?_) ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
  · rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton] at hr
    obtain ⟨k, hk⟩ := hr
    exact Ideal.mem_span_singleton.mpr ⟨k, by omega⟩
  · rw [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton]
    exact ⟨1, by norm_num⟩

private lemma iSup_colon_span_twelve_span_two_pow_int :
    (⨆ n : ℕ, (Ideal.span {(12 : ℤ)}).colon ((Ideal.span {(2 : ℤ)} ^ n : Ideal ℤ) : Set ℤ)) =
      Ideal.span {(3 : ℤ)} := by
  refine le_antisymm (iSup_le fun n r hr ↦ ?_) ?_
  · have hmem : r * (2 : ℤ) ^ n ∈ Ideal.span {(12 : ℤ)} :=
      Submodule.mem_colon.mp hr ((2 : ℤ) ^ n)
        (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self (2 : ℤ)) n)
    obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp hmem
    have hdvd : (3 : ℤ) ∣ r * (2 : ℤ) ^ n := ⟨4 * k, by linarith⟩
    have hcop0 : IsCoprime (3 : ℤ) 2 := ⟨1, -1, by norm_num⟩
    have hcop : IsCoprime (3 : ℤ) ((2 : ℤ) ^ n) := hcop0.pow_right
    exact Ideal.mem_span_singleton.mpr (hcop.dvd_of_dvd_mul_right hdvd)
  · refine le_trans ?_
      (le_iSup (fun n : ℕ ↦ (Ideal.span {(12 : ℤ)}).colon
        ((Ideal.span {(2 : ℤ)} ^ n : Ideal ℤ) : Set ℤ)) 2)
    rw [Ideal.span_singleton_pow, Ideal.colon_span, Ideal.span_singleton_le_iff_mem,
      Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_span_singleton]
    exact ⟨1, by norm_num⟩

/-- On `Spec (.of ℤ)`, the colon ideal sheaf `((12) : (2))` equals `(6)`. -/
theorem colon_ofIdealTop_span_twelve_span_two_int :
    (ofIdealTop ((Ideal.span {(12 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)).colon
        (ofIdealTop ((Ideal.span {(2 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)) =
      ofIdealTop ((Ideal.span {(6 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) := by
  rw [ofIdealTop_colon_map_ΓSpecIso_inv, colon_span_twelve_span_two_int]

/-- On `Spec (.of ℤ)`, the saturation ideal sheaf `((12) : (2)^∞)` equals `(3)`. -/
theorem saturation_ofIdealTop_span_twelve_span_two_int :
    (ofIdealTop ((Ideal.span {(12 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)).saturation
        (ofIdealTop ((Ideal.span {(2 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)) =
      ofIdealTop ((Ideal.span {(3 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) := by
  rw [ofIdealTop_saturation_map_ΓSpecIso_inv, iSup_colon_span_twelve_span_two_pow_int]

/-- On `Spec (.of ℤ)`, `(12)` is strictly contained in `((12) : (2))`. -/
theorem ofIdealTop_span_twelve_lt_colon_span_two_int :
    ofIdealTop ((Ideal.span {(12 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) <
      (ofIdealTop ((Ideal.span {(12 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)).colon
        (ofIdealTop ((Ideal.span {(2 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)) := by
  rw [colon_ofIdealTop_span_twelve_span_two_int, lt_iff_le_not_ge,
    ofIdealTop_map_ΓSpecIso_inv_le_iff_int, ofIdealTop_map_ΓSpecIso_inv_le_iff_int]
  refine ⟨(Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩),
    fun h ↦ ?_⟩
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp ((Ideal.span_singleton_le_iff_mem _).mp h)
  omega

/-- On `Spec (.of ℤ)`, `((12) : (2))` is strictly contained in `((12) : (2)^∞)`. -/
theorem colon_lt_saturation_ofIdealTop_span_twelve_span_two_int :
    (ofIdealTop ((Ideal.span {(12 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)).colon
        (ofIdealTop ((Ideal.span {(2 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)) <
      (ofIdealTop ((Ideal.span {(12 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)).saturation
        (ofIdealTop ((Ideal.span {(2 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)) := by
  rw [colon_ofIdealTop_span_twelve_span_two_int, saturation_ofIdealTop_span_twelve_span_two_int,
    lt_iff_le_not_ge, ofIdealTop_map_ΓSpecIso_inv_le_iff_int,
    ofIdealTop_map_ΓSpecIso_inv_le_iff_int]
  refine ⟨(Ideal.span_singleton_le_iff_mem _).mpr (Ideal.mem_span_singleton.mpr ⟨2, by norm_num⟩),
    fun h ↦ ?_⟩
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp ((Ideal.span_singleton_le_iff_mem _).mp h)
  omega

/-- On `Spec (.of ℤ)`, the saturation `((12) : (2)^∞)` is strictly contained in `⊤`. -/
theorem saturation_ofIdealTop_span_twelve_span_two_lt_top_int :
    (ofIdealTop ((Ideal.span {(12 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)).saturation
        (ofIdealTop ((Ideal.span {(2 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)) < ⊤ := by
  rw [saturation_ofIdealTop_span_twelve_span_two_int, lt_top_iff_ne_top]
  intro htop
  have hle : ofIdealTop ((Ideal.span {(1 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) ≤
      ofIdealTop ((Ideal.span {(3 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom) :=
    htop.symm ▸ le_top
  have h1 : (1 : ℤ) ∈ Ideal.span {(3 : ℤ)} :=
    (Ideal.span_singleton_le_iff_mem _).mp (ofIdealTop_map_ΓSpecIso_inv_le_iff_int.mp hle)
  obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp h1
  omega

/-- Complete strict four-step chain `(12) < ((12) : (2)) = (6) < ((12) : (2)^∞) = (3) < ⊤` of
quasi-coherent ideal sheaves on `Spec (.of ℤ)`. -/
theorem strict_chain_colon_saturation_span_twelve_span_two_int :
    let I₁₂ : (Spec (.of ℤ)).IdealSheafData :=
      ofIdealTop ((Ideal.span {(12 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)
    let J₂ : (Spec (.of ℤ)).IdealSheafData :=
      ofIdealTop ((Ideal.span {(2 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)
    let I₆ : (Spec (.of ℤ)).IdealSheafData :=
      ofIdealTop ((Ideal.span {(6 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)
    let I₃ : (Spec (.of ℤ)).IdealSheafData :=
      ofIdealTop ((Ideal.span {(3 : ℤ)}).map (Scheme.ΓSpecIso (.of ℤ)).inv.hom)
    I₁₂ < I₁₂.colon J₂ ∧ I₁₂.colon J₂ = I₆ ∧ I₁₂.colon J₂ < I₁₂.saturation J₂ ∧
      I₁₂.saturation J₂ = I₃ ∧ I₁₂.saturation J₂ < ⊤ :=
  ⟨ofIdealTop_span_twelve_lt_colon_span_two_int,
    colon_ofIdealTop_span_twelve_span_two_int,
    colon_lt_saturation_ofIdealTop_span_twelve_span_two_int,
    saturation_ofIdealTop_span_twelve_span_two_int,
    saturation_ofIdealTop_span_twelve_span_two_lt_top_int⟩

/-- The complete lattice `(Spec (.of ℤ)).IdealSheafData` of quasi-coherent ideal sheaves on
`Spec (.of ℤ)` is nontrivial. -/
instance instNontrivialIdealSheafDataSpecInt : Nontrivial (Spec (.of ℤ)).IdealSheafData :=
  ⟨_, _, ofIdealTop_span_twelve_lt_colon_span_two_int.ne⟩

end IntWitnesses

end AlgebraicGeometry.Scheme.IdealSheafData
