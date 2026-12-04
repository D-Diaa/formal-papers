module

public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Averaging
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Basic
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Contragredient
public import Mathlib.NumberTheory.Padics.LocalField
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Reciprocity
public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Transfer
public import TauCeti.NumberTheory.LocalField.UnitsDecomposition
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import TauCeti.GroupTheory.QuotientGroup.KerEquiv
import TauCeti.NumberTheory.LocalField.Padic

/-!
# Local Langlands Reciprocity for $\mathrm{GL}_1$, Unramified Characters, and Weil Scale Transfers

Continuous characters of a topological group $G$ into any commutative $T_1$ topological group $A$
factor uniquely through $G^{\mathrm{ab}}_{\mathrm{top}} = G / \overline{[G, G]}$. For a
nonarchimedean local field $K$ of characteristic zero, combining this duality with local Weil
reciprocity $\mathrm{Art}_K : K^\times \xrightarrow{\sim} W_K^{\mathrm{ab}}$ gives the rank-one
Local Langlands Correspondence
$(K^\times \to_{\mathrm{cts}} A) \xrightarrow{\sim} (W_K \to_{\mathrm{cts}} A)$,
matching Artin symbols, unramified characters, and valuation/degree characters. Without
characteristic restrictions on $K$, the $q$-scaled Weil norm character
$\omega_{K, q}(w) = q^{-\deg_K(w)}$ is unramified with open kernel in $W_K$, defines a smooth
rank-one representation, and satisfies $\omega_{K, q} \circ \tau_{L/K} = \omega_{L, q^f}$ along
finite extensions $L/K$ of residue degree $f = f(L/K)$.

## Main declarations

* `TopologicalAbelianization.continuousMonoidHomMulEquiv`: group isomorphism
  `(TopologicalAbelianization G →ₜ* A) ≃* (G →ₜ* A)` with inverse `TopologicalAbelianization.lift`.
* `Representation.stabilizerSubgroup_ofLinearCharacter_one`,
  `Representation.isSmooth_ofLinearCharacter_of_isOpen_ker`,
  `Representation.isSmooth_ofLinearCharacter_iff`,
  `Representation.isSmooth_ofLinearCharacter_iff_continuous`,
  `Representation.isAdmissible_ofLinearCharacter_iff`: open-kernel and discrete-continuity criteria
  for smoothness and admissibility of `Representation.ofLinearCharacter`.
* `TauCeti.ClassFieldTheory.localLanglandsGL1`, `TauCeti.ClassFieldTheory.IsUnramifiedLocalChar`,
  `TauCeti.ClassFieldTheory.IsUnramifiedWeilChar`, `TauCeti.ClassFieldTheory.weilNormChar`:
  rank-one Local Langlands Correspondence, unramifiedness predicates, and scaled Weil norm
  characters, together with `isUnramifiedWeilChar_localLanglandsGL1_iff`,
  `localLanglandsGL1_comp_normalizedValuation`, and `weilNormChar_comp_weilTransfer`.
* `TauCeti.ClassFieldTheory.padicThreeUnramifiedSignChar`,
  `TauCeti.ClassFieldTheory.padicThreeRamifiedQuadChar`,
  `TauCeti.ClassFieldTheory.exists_nontrivial_unramified_local_and_weil_char`,
  `TauCeti.ClassFieldTheory.exists_nontrivial_ramified_local_and_weil_char`,
  `TauCeti.ClassFieldTheory.not_isSmooth_ofLinearCharacter_id_padicThreeUnits`: domain-authentic
  nontrivial unramified, ramified, and non-smooth witnesses over `ℚ_[3]`.
-/

public section

open ValuativeRel TauCeti

/-! ### Topological abelianization character duality -/

namespace TopologicalAbelianization

section LiftNaturality

variable {G H A : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CommGroup A] [TopologicalSpace A] [T1Space A]

/-- Functoriality of `TopologicalAbelianization.lift` under precomposition with `f : H →ₜ* G`. -/
theorem lift_comp_continuousMonoidHom (ψ : G →ₜ* A) (f : H →ₜ* G) :
    TopologicalAbelianization.lift (ψ.comp f) =
      (TopologicalAbelianization.lift ψ).comp
        ⟨TopologicalAbelianization.map f.toMonoidHom f.continuous,
          TopologicalAbelianization.continuous_map f.toMonoidHom f.continuous⟩ := by ext h; simp

end LiftNaturality

section Duality

variable (G A : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CommGroup A] [TopologicalSpace A] [ContinuousMul A] [T1Space A]

/-- Precomposition with the topological abelianization projection
`G →ₜ* TopologicalAbelianization G` defines a multiplicative isomorphism between continuous
homomorphisms `TopologicalAbelianization G →ₜ* A` and continuous homomorphisms `G →ₜ* A` into any
commutative `T₁` group `A` with continuous multiplication, with inverse
`TopologicalAbelianization.lift`. -/
noncomputable def continuousMonoidHomMulEquiv :
    (TopologicalAbelianization G →ₜ* A) ≃* (G →ₜ* A) where
  toFun φ := φ.comp (Subgroup.quotientMkContinuousMonoidHom (commutator G).topologicalClosure)
  invFun ψ := TopologicalAbelianization.lift ψ
  left_inv φ := (TopologicalAbelianization.lift_unique _ φ fun x ↦ by simp).symm
  right_inv ψ := TopologicalAbelianization.lift_comp_quotientMk ψ
  map_mul' _ _ := ContinuousMonoidHom.ext fun _ ↦ rfl

theorem continuousMonoidHomMulEquiv_def (φ : TopologicalAbelianization G →ₜ* A) :
    continuousMonoidHomMulEquiv G A φ =
      φ.comp (Subgroup.quotientMkContinuousMonoidHom (commutator G).topologicalClosure) := (rfl)

@[simp, grind =]
theorem continuousMonoidHomMulEquiv_apply (φ : TopologicalAbelianization G →ₜ* A) (g : G) :
    continuousMonoidHomMulEquiv G A φ g = φ (g : TopologicalAbelianization G) := by
  simp [continuousMonoidHomMulEquiv_def]

@[simp, grind =]
theorem continuousMonoidHomMulEquiv_symm_apply (ψ : G →ₜ* A) :
    (continuousMonoidHomMulEquiv G A).symm ψ = TopologicalAbelianization.lift ψ := (rfl)

variable {G A}

@[simp]
theorem lift_comp_quotientMkContinuousMonoidHom (φ : TopologicalAbelianization G →ₜ* A) :
    TopologicalAbelianization.lift
        (φ.comp (Subgroup.quotientMkContinuousMonoidHom (commutator G).topologicalClosure)) =
      φ := by
  rw [← continuousMonoidHomMulEquiv_def, ← continuousMonoidHomMulEquiv_symm_apply]
  exact (continuousMonoidHomMulEquiv G A).symm_apply_apply φ

/-- Naturality of `continuousMonoidHomMulEquiv` under precomposition with `f : H →ₜ* G`. -/
theorem continuousMonoidHomMulEquiv_comp_map {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (φ : TopologicalAbelianization G →ₜ* A) (f : H →ₜ* G) :
    continuousMonoidHomMulEquiv H A
        (φ.comp ⟨TopologicalAbelianization.map f.toMonoidHom f.continuous,
          TopologicalAbelianization.continuous_map f.toMonoidHom f.continuous⟩) =
      (continuousMonoidHomMulEquiv G A φ).comp f := by ext h; simp

/-- Naturality of `continuousMonoidHomMulEquiv` under postcomposition with `α : A →ₜ* B`. -/
theorem comp_continuousMonoidHomMulEquiv {B : Type*} [CommGroup B] [TopologicalSpace B]
    [ContinuousMul B] [T1Space B] (α : A →ₜ* B) (φ : TopologicalAbelianization G →ₜ* A) :
    α.comp (continuousMonoidHomMulEquiv G A φ) =
      continuousMonoidHomMulEquiv G B (α.comp φ) := by ext g; simp

end Duality

end TopologicalAbelianization

/-! ### Smoothness and admissibility of rank-one linear characters -/

namespace Representation

section Stabilizer

variable {k G : Type*} [CommSemiring k] [Group G]

/-- The point stabilizer of `1 : k` in `ofLinearCharacter χ` equals `χ.ker`. -/
@[simp]
theorem stabilizerSubgroup_ofLinearCharacter_one (χ : G →* kˣ) :
    (ofLinearCharacter χ).stabilizerSubgroup (1 : k) = χ.ker := by
  ext g
  rw [mem_stabilizerSubgroup_iff, ofLinearCharacter_apply, mul_one, MonoidHom.mem_ker,
    Units.ext_iff, Units.val_one]

/-- Every element in `χ.ker` stabilizes every vector in `ofLinearCharacter χ`. -/
theorem ker_le_stabilizerSubgroup_ofLinearCharacter (χ : G →* kˣ) (x : k) :
    χ.ker ≤ (ofLinearCharacter χ).stabilizerSubgroup x := fun g hg ↦ by
  rw [mem_stabilizerSubgroup_iff, ofLinearCharacter_apply, MonoidHom.mem_ker.mp hg,
    Units.val_one, one_mul]

end Stabilizer

section Smooth

variable {k G : Type*} [CommSemiring k] [Group G] [TopologicalSpace G]

/-- If `χ : G →* kˣ` has open kernel in `G`, then `ofLinearCharacter χ` is smooth. -/
theorem isSmooth_ofLinearCharacter_of_isOpen_ker {χ : G →* kˣ} (hχ : IsOpen (χ.ker : Set G)) :
    (ofLinearCharacter χ).IsSmooth := by
  rw [isSmooth_iff]
  refine fun x ↦ ⟨⟨χ.ker, hχ⟩, fun g hg ↦ ?_⟩
  rw [ofLinearCharacter_apply, MonoidHom.mem_ker.mp hg, Units.val_one, one_mul]

variable [IsTopologicalGroup G]

/-- The identity element `1 : k` is smooth in `ofLinearCharacter χ` iff `χ.ker` is open. -/
theorem one_mem_smoothSubmodule_ofLinearCharacter_iff (χ : G →* kˣ) :
    (1 : k) ∈ (ofLinearCharacter χ).smoothSubmodule ↔ IsOpen (χ.ker : Set G) := by
  rw [mem_smoothSubmodule_iff_isOpen_stabilizer, stabilizerSubgroup_ofLinearCharacter_one]

/-- `ofLinearCharacter χ` is smooth on a topological group `G` if and only if `χ.ker` is open. -/
@[grind =]
theorem isSmooth_ofLinearCharacter_iff (χ : G →* kˣ) :
    (ofLinearCharacter χ).IsSmooth ↔ IsOpen (χ.ker : Set G) :=
  ⟨fun h ↦ (one_mem_smoothSubmodule_ofLinearCharacter_iff χ).mp
      (mem_smoothSubmodule_iff.mpr (isSmooth_iff.mp h 1)),
    isSmooth_ofLinearCharacter_of_isOpen_ker⟩

/-- When `kˣ` carries the discrete topology, `ofLinearCharacter χ` is smooth iff `χ` is
continuous. -/
theorem isSmooth_ofLinearCharacter_iff_continuous [TopologicalSpace kˣ] [DiscreteTopology kˣ]
    (χ : G →* kˣ) :
    (ofLinearCharacter χ).IsSmooth ↔ Continuous χ := by
  rw [isSmooth_ofLinearCharacter_iff, χ.continuous_iff_isOpen_ker]

/-- Every continuous character `χ : G →ₜ* kˣ` into discrete `kˣ` defines a smooth rank-one
representation `ofLinearCharacter χ.toMonoidHom`. -/
theorem isSmooth_ofLinearCharacter_continuousMonoidHom [TopologicalSpace kˣ] [DiscreteTopology kˣ]
    (χ : G →ₜ* kˣ) :
    (ofLinearCharacter χ.toMonoidHom).IsSmooth :=
  (isSmooth_ofLinearCharacter_iff_continuous χ.toMonoidHom).mpr χ.continuous

end Smooth

section Admissible

variable {k G : Type*} [CommRing k] [IsNoetherianRing k] [Group G] [TopologicalSpace G]

/-- Over a Noetherian commutative ring `k`, `ofLinearCharacter χ` is admissible whenever `χ.ker` is
open in `G`. -/
theorem isAdmissible_ofLinearCharacter_of_isOpen_ker {χ : G →* kˣ} (hχ : IsOpen (χ.ker : Set G)) :
    (ofLinearCharacter χ).IsAdmissible := by
  rw [isAdmissible_iff]
  exact ⟨isSmooth_ofLinearCharacter_of_isOpen_ker hχ, fun _ _ ↦ inferInstance⟩

/-- Over a Noetherian commutative ring `k`, `ofLinearCharacter χ` is admissible on a topological
group `G` if and only if `χ.ker` is open in `G`. -/
theorem isAdmissible_ofLinearCharacter_iff [IsTopologicalGroup G] (χ : G →* kˣ) :
    (ofLinearCharacter χ).IsAdmissible ↔ IsOpen (χ.ker : Set G) :=
  ⟨fun h ↦ (isSmooth_ofLinearCharacter_iff χ).mp h.isSmooth,
    isAdmissible_ofLinearCharacter_of_isOpen_ker⟩

end Admissible

end Representation

/-! ### Local Langlands reciprocity for $\mathrm{GL}_1$ and norm scales -/

namespace TauCeti.ClassFieldTheory

noncomputable section

universe u v

/-! #### Unramified local and Weil characters -/

section Unramified

private theorem exists_comp_eq_iff_ker_le {G H B : Type*} [Group G] [Group H] [Monoid B]
    {p : G →* H} (hp : Function.Surjective p) {χ : G →* B} :
    (∃ α : H →* B, α.comp p = χ) ↔ p.ker ≤ χ.ker := by
  refine ⟨fun ⟨α, hα⟩ _ hx ↦ by
      rw [← hα, MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one],
    fun hker ↦ ?_⟩
  refine ⟨(QuotientGroup.lift p.ker χ hker).comp
    (QuotientGroup.quotientKerEquivOfSurjective p hp).symm.toMonoidHom, ?_⟩
  ext x
  simp [TauCeti.QuotientGroup.quotientKerEquivOfSurjective_symm_apply]

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- A homomorphism `χ : Kˣ →* B` on a nonarchimedean local field `K` is *unramified* if its kernel
contains `(normalizedValuation K).ker`. -/
def IsUnramifiedLocalChar {B : Type*} [Monoid B] (χ : Kˣ →* B) : Prop :=
  (normalizedValuation K).ker ≤ χ.ker

@[simp, grind =]
theorem isUnramifiedLocalChar_iff {B : Type*} [Monoid B] {χ : Kˣ →* B} :
    IsUnramifiedLocalChar K χ ↔ (normalizedValuation K).ker ≤ χ.ker :=
  Iff.rfl

/-- `χ : Kˣ →* B` is unramified iff its kernel contains `unitFiltration K 0 = 𝒪[K]ˣ`. -/
theorem isUnramifiedLocalChar_iff_unitFiltration_zero_le_ker {B : Type*} [Monoid B]
    {χ : Kˣ →* B} :
    IsUnramifiedLocalChar K χ ↔ unitFiltration K 0 ≤ χ.ker := by
  rw [isUnramifiedLocalChar_iff, ker_normalizedValuation]

/-- `χ : Kˣ →* B` is unramified iff `χ u = 1` for every integral unit `u ∈ unitFiltration K 0`. -/
theorem isUnramifiedLocalChar_iff_forall_mem_unitFiltration_zero {B : Type*} [Monoid B]
    {χ : Kˣ →* B} :
    IsUnramifiedLocalChar K χ ↔ ∀ u ∈ unitFiltration K 0, χ u = 1 := by
  rw [isUnramifiedLocalChar_iff_unitFiltration_zero_le_ker]
  exact ⟨fun h u hu ↦ MonoidHom.mem_ker.mp (h hu), fun h u hu ↦ MonoidHom.mem_ker.mpr (h u hu)⟩

/-- Every homomorphism pulled back along `normalizedValuation K` is unramified. -/
theorem isUnramifiedLocalChar_comp_normalizedValuation {B : Type*} [Monoid B]
    (α : Multiplicative ℤ →* B) :
    IsUnramifiedLocalChar K (α.comp (normalizedValuation K)) := fun _ hx ↦ by
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]

/-- `χ : Kˣ →* B` is unramified iff it factors through `normalizedValuation K`. -/
theorem isUnramifiedLocalChar_iff_exists_comp_normalizedValuation {B : Type*} [Monoid B]
    {χ : Kˣ →* B} :
    IsUnramifiedLocalChar K χ ↔
      ∃ α : Multiplicative ℤ →* B, α.comp (normalizedValuation K) = χ :=
  (exists_comp_eq_iff_ker_le (normalizedValuation_surjective (K := K))).symm

variable {K} in
/-- Every unramified character `χ : Kˣ →* B` has open kernel in `Kˣ`. -/
theorem IsUnramifiedLocalChar.isOpen_ker {B : Type*} [Monoid B] {χ : Kˣ →* B}
    (hχ : IsUnramifiedLocalChar K χ) :
    IsOpen (χ.ker : Set Kˣ) :=
  (normalizedValuation K).ker.isOpen_mono hχ <|
    (normalizedValuation K).continuous_iff_isOpen_ker.mp (continuous_normalizedValuation K)

variable {K} in
/-- Every unramified character `χ : Kˣ →* B` into any topological monoid `B` is continuous. -/
theorem IsUnramifiedLocalChar.continuous {B : Type*} [Monoid B] [TopologicalSpace B] {χ : Kˣ →* B}
    (hχ : IsUnramifiedLocalChar K χ) :
    Continuous χ :=
  χ.continuous_of_isOpen_ker hχ.isOpen_ker

/-- A homomorphism `φ : WeilGroup K →* B` on the local Weil group is *unramified* if its kernel
contains `(inertiaToWeil K).range`. -/
def IsUnramifiedWeilChar {B : Type*} [Monoid B] (φ : WeilGroup K →* B) : Prop :=
  (inertiaToWeil K).range ≤ φ.ker

@[simp, grind =]
theorem isUnramifiedWeilChar_iff {B : Type*} [Monoid B] {φ : WeilGroup K →* B} :
    IsUnramifiedWeilChar K φ ↔ (inertiaToWeil K).range ≤ φ.ker :=
  Iff.rfl

/-- `φ : WeilGroup K →* B` is unramified iff `φ ∘ inertiaToWeil K = 1`. -/
theorem isUnramifiedWeilChar_iff_comp_inertiaToWeil_eq_one {B : Type*} [Monoid B]
    {φ : WeilGroup K →* B} :
    IsUnramifiedWeilChar K φ ↔ φ.comp (inertiaToWeil K) = 1 := by
  rw [isUnramifiedWeilChar_iff, MonoidHom.ext_iff]
  exact ⟨fun h σ ↦ MonoidHom.mem_ker.mp (h ⟨σ, rfl⟩),
    fun h _ ⟨σ, hσ⟩ ↦ hσ ▸ MonoidHom.mem_ker.mpr (h σ)⟩

/-- `φ : WeilGroup K →* B` is unramified iff `φ (inertiaToWeil K σ) = 1` for all `σ ∈ I_K`. -/
theorem isUnramifiedWeilChar_iff_forall_inertiaToWeil {B : Type*} [Monoid B]
    {φ : WeilGroup K →* B} :
    IsUnramifiedWeilChar K φ ↔ ∀ σ : inertiaSubgroup K, φ (inertiaToWeil K σ) = 1 := by
  rw [isUnramifiedWeilChar_iff_comp_inertiaToWeil_eq_one, MonoidHom.ext_iff]
  simp

/-- `φ : WeilGroup K →* B` is unramified iff `(weilDegree K).ker ≤ φ.ker`. -/
theorem isUnramifiedWeilChar_iff_ker_weilDegree_le_ker {B : Type*} [Monoid B]
    {φ : WeilGroup K →* B} :
    IsUnramifiedWeilChar K φ ↔ (weilDegree K).ker ≤ φ.ker := by
  rw [isUnramifiedWeilChar_iff, range_inertiaToWeil, ker_weilDegree]

/-- Every homomorphism pulled back along `weilDegree K` is unramified. -/
theorem isUnramifiedWeilChar_comp_weilDegree {B : Type*} [Monoid B]
    (α : Multiplicative ℤ →* B) :
    IsUnramifiedWeilChar K (α.comp (weilDegree K)) := by
  rw [isUnramifiedWeilChar_iff_ker_weilDegree_le_ker]
  intro _ hw
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hw, map_one]

/-- `φ : WeilGroup K →* B` is unramified iff it factors through `weilDegree K`. -/
theorem isUnramifiedWeilChar_iff_exists_comp_weilDegree {B : Type*} [Monoid B]
    {φ : WeilGroup K →* B} :
    IsUnramifiedWeilChar K φ ↔
      ∃ α : Multiplicative ℤ →* B, α.comp (weilDegree K) = φ :=
  (isUnramifiedWeilChar_iff_ker_weilDegree_le_ker K).trans
    (exists_comp_eq_iff_ker_le (surjective_weilDegree K)).symm

variable {K} in
/-- Every unramified Weil character has open kernel in the Weil topology on `WeilGroup K`. -/
theorem IsUnramifiedWeilChar.isOpen_ker {B : Type*} [Monoid B] {φ : WeilGroup K →* B}
    (hφ : IsUnramifiedWeilChar K φ) :
    IsOpen (φ.ker : Set (WeilGroup K)) := by
  have hle : (inertiaSubgroup K).comap (weilToAbsolute K) ≤ φ.ker := by
    rwa [← range_inertiaToWeil]
  exact ((inertiaSubgroup K).comap (weilToAbsolute K)).isOpen_mono hle (isOpen_inertia_weil K)

variable {K} in
/-- Every unramified Weil character into any topological monoid `B` is continuous. -/
theorem IsUnramifiedWeilChar.continuous {B : Type*} [Monoid B] [TopologicalSpace B]
    {φ : WeilGroup K →* B} (hφ : IsUnramifiedWeilChar K φ) :
    Continuous φ :=
  φ.continuous_of_isOpen_ker hφ.isOpen_ker

variable {K} in
/-- Pulling back an unramified Weil character along `weilTransfer K L ι` yields an unramified Weil
character of `L`. -/
theorem IsUnramifiedWeilChar.comp_weilTransfer {L : Type v} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [FiniteDimensional K L] (ι : L →ₐ[K] SeparableClosure K) {B : Type*} [Monoid B]
    {φ : WeilGroup K →* B} (hφ : IsUnramifiedWeilChar K φ) :
    IsUnramifiedWeilChar L (φ.comp (weilTransfer K L ι)) := by
  rw [isUnramifiedWeilChar_iff_forall_inertiaToWeil] at hφ ⊢
  intro σ
  rw [MonoidHom.comp_apply, weilTransfer_inertiaToWeil, hφ]

end Unramified

/-! #### Rank-one Local Langlands Correspondence and Artin reciprocity compatibility -/

section LocalLanglandsGL1

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K]
  (A : Type*) [CommGroup A] [TopologicalSpace A] [ContinuousMul A] [T1Space A]

/-- **Rank-one Local Langlands Correspondence (`GL₁`).** For a nonarchimedean local field `K` of
characteristic zero and any commutative `T₁` group `A` with continuous multiplication, local Weil
reciprocity `localWeilArtinEquiv K : Kˣ ≃ₜ* TopologicalAbelianization (WeilGroup K)` induces a
canonical multiplicative isomorphism `(Kˣ →ₜ* A) ≃* (WeilGroup K →ₜ* A)`, sending `χ` to
`χ ∘ (localWeilArtinEquiv K).symm ∘ quotientMk` and with inverse sending `φ` to
`TopologicalAbelianization.lift φ ∘ localWeilArtinEquiv K`. -/
def localLanglandsGL1 : (Kˣ →ₜ* A) ≃* (WeilGroup K →ₜ* A) :=
  (MulEquiv.mk
    ⟨fun χ ↦ χ.comp ((localWeilArtinEquiv K).symm :
        TopologicalAbelianization (WeilGroup K) →ₜ* Kˣ),
     fun φ ↦ φ.comp (localWeilArtinEquiv K : Kˣ →ₜ* TopologicalAbelianization (WeilGroup K)),
     fun χ ↦ by ext x; simp [-localWeilArtinEquiv_apply],
     fun φ ↦ by ext y; simp⟩
    fun _ _ ↦ ContinuousMonoidHom.ext fun _ ↦ rfl).trans
    (TopologicalAbelianization.continuousMonoidHomMulEquiv (WeilGroup K) A)

theorem localLanglandsGL1_def (χ : Kˣ →ₜ* A) :
    localLanglandsGL1 K A χ =
      (χ.comp ((localWeilArtinEquiv K).symm :
        TopologicalAbelianization (WeilGroup K) →ₜ* Kˣ)).comp
        (Subgroup.quotientMkContinuousMonoidHom
          (commutator (WeilGroup K)).topologicalClosure) := (rfl)

@[simp, grind =]
theorem localLanglandsGL1_apply (χ : Kˣ →ₜ* A) (w : WeilGroup K) :
    localLanglandsGL1 K A χ w =
      χ ((localWeilArtinEquiv K).symm (w : TopologicalAbelianization (WeilGroup K))) := by
  simp [localLanglandsGL1_def]

@[simp, grind =]
theorem localLanglandsGL1_symm_apply (φ : WeilGroup K →ₜ* A) :
    (localLanglandsGL1 K A).symm φ =
      (TopologicalAbelianization.lift φ).comp
        (localWeilArtinEquiv K : Kˣ →ₜ* TopologicalAbelianization (WeilGroup K)) := (rfl)

/-- **Artin reciprocity compatibility (forward).** If `(QuotientGroup.mk w) = weilArtinMap K x` in
`TopologicalAbelianization (WeilGroup K)`, then `localLanglandsGL1 K A χ w = χ x`. -/
theorem localLanglandsGL1_apply_of_mk_eq {χ : Kˣ →ₜ* A} {x : Kˣ} {w : WeilGroup K}
    (hw : (QuotientGroup.mk w : TopologicalAbelianization (WeilGroup K)) = weilArtinMap K x) :
    localLanglandsGL1 K A χ w = χ x := by
  rw [localLanglandsGL1_apply, hw, ← localWeilArtinEquiv_apply,
    (localWeilArtinEquiv K).symm_apply_apply]

/-- **Artin reciprocity compatibility (inverse).** `(localLanglandsGL1 K A).symm φ x` equals the
abelianized lift `TopologicalAbelianization.lift φ` evaluated at `weilArtinMap K x`. -/
theorem localLanglandsGL1_symm_apply_eq_lift_weilArtinMap (φ : WeilGroup K →ₜ* A) (x : Kˣ) :
    (localLanglandsGL1 K A).symm φ x = TopologicalAbelianization.lift φ (weilArtinMap K x) := by
  simp [localLanglandsGL1_symm_apply]

@[simp]
theorem lift_localLanglandsGL1_weilArtinMap (χ : Kˣ →ₜ* A) (x : Kˣ) :
    TopologicalAbelianization.lift (localLanglandsGL1 K A χ) (weilArtinMap K x) = χ x := by
  rw [← localLanglandsGL1_symm_apply_eq_lift_weilArtinMap, MulEquiv.symm_apply_apply]

/-- Naturality of `localLanglandsGL1` under postcomposition with `f : A →ₜ* A'`. -/
theorem comp_localLanglandsGL1 {A' : Type*} [CommGroup A'] [TopologicalSpace A']
    [ContinuousMul A'] [T1Space A'] (f : A →ₜ* A') (χ : Kˣ →ₜ* A) :
    f.comp (localLanglandsGL1 K A χ) = localLanglandsGL1 K A' (f.comp χ) := by ext w; simp

@[simp]
theorem normalizedValuation_localWeilArtinEquiv_symm_mk (w : WeilGroup K) :
    normalizedValuation K
        ((localWeilArtinEquiv K).symm (w : TopologicalAbelianization (WeilGroup K))) =
      weilDegree K w := by
  rw [← weilDegreeAbelianization_weilArtinMap, ← localWeilArtinEquiv_apply,
    (localWeilArtinEquiv K).apply_symm_apply, weilDegreeAbelianization_mk]

/-- **Unramified matching under `localLanglandsGL1`.** `localLanglandsGL1 K A χ` is unramified on
`WeilGroup K` if and only if `χ` is unramified on `Kˣ`. -/
theorem isUnramifiedWeilChar_localLanglandsGL1_iff (χ : Kˣ →ₜ* A) :
    IsUnramifiedWeilChar K (localLanglandsGL1 K A χ).toMonoidHom ↔
      IsUnramifiedLocalChar K χ.toMonoidHom := by
  rw [isUnramifiedWeilChar_iff_forall_inertiaToWeil, isUnramifiedLocalChar_iff]
  refine ⟨fun hφ x hx ↦ ?_, fun hχ σ ↦ ?_⟩
  · have hdeg : weilArtinMap K x ∈ (weilDegreeAbelianization K).toMonoidHom.ker := by
      rw [MonoidHom.mem_ker]
      exact (weilDegreeAbelianization_weilArtinMap K x).trans (MonoidHom.mem_ker.mp hx)
    rw [ker_weilDegreeAbelianization] at hdeg
    obtain ⟨σ, hσ⟩ := hdeg
    have hsymm :
        (localWeilArtinEquiv K).symm
            (inertiaToWeil K σ : TopologicalAbelianization (WeilGroup K)) = x := by
      apply (localWeilArtinEquiv K).injective
      rw [(localWeilArtinEquiv K).apply_symm_apply, localWeilArtinEquiv_apply]
      exact hσ
    rw [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom, ← hsymm]
    simpa [localLanglandsGL1_apply] using hφ σ
  · have hmem :
        (localWeilArtinEquiv K).symm
            (inertiaToWeil K σ : TopologicalAbelianization (WeilGroup K)) ∈
          (normalizedValuation K).ker := by
      rw [MonoidHom.mem_ker, normalizedValuation_localWeilArtinEquiv_symm_mk,
        weilDegree_inertiaToWeil]
    simpa [localLanglandsGL1_apply] using MonoidHom.mem_ker.mp (hχ hmem)

/-- **Symmetric unramified matching under `(localLanglandsGL1 K A).symm`.** -/
theorem isUnramifiedLocalChar_localLanglandsGL1_symm_iff (φ : WeilGroup K →ₜ* A) :
    IsUnramifiedLocalChar K ((localLanglandsGL1 K A).symm φ).toMonoidHom ↔
      IsUnramifiedWeilChar K φ.toMonoidHom := by
  rw [← isUnramifiedWeilChar_localLanglandsGL1_iff K A ((localLanglandsGL1 K A).symm φ),
    MulEquiv.apply_symm_apply]

/-- **Valuation-degree matching (forward).** `localLanglandsGL1 K A` carries
`α ∘ normalizedValuation K` on `Kˣ` to `α ∘ weilDegree K` on `WeilGroup K`. -/
@[simp]
theorem localLanglandsGL1_comp_normalizedValuation (α : Multiplicative ℤ →ₜ* A) :
    localLanglandsGL1 K A (α.comp ⟨normalizedValuation K, continuous_normalizedValuation K⟩) =
      α.comp ⟨weilDegree K, continuous_weilDegree K⟩ := by ext w; simp [localLanglandsGL1_apply]

/-- **Valuation-degree matching (inverse).** `(localLanglandsGL1 K A).symm` carries
`α ∘ weilDegree K` on `WeilGroup K` to `α ∘ normalizedValuation K` on `Kˣ`. -/
theorem localLanglandsGL1_symm_comp_weilDegree (α : Multiplicative ℤ →ₜ* A) :
    (localLanglandsGL1 K A).symm (α.comp ⟨weilDegree K, continuous_weilDegree K⟩) =
      α.comp ⟨normalizedValuation K, continuous_normalizedValuation K⟩ := by
  apply (localLanglandsGL1 K A).injective
  rw [MulEquiv.apply_symm_apply, localLanglandsGL1_comp_normalizedValuation]

end LocalLanglandsGL1

/-! #### Scaled Weil norm characters and finite-extension transfer -/

section WeilNormChar

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **The $q$-scaled Weil norm character** `ω_{K, q} : WeilGroup K →* kˣ`, sending `w` to
`q ^ (-(weilDegree K w).toAdd)`. -/
def weilNormChar {k : Type*} [Monoid k] (q : kˣ) : WeilGroup K →* kˣ :=
  (zpowersHom kˣ q⁻¹).comp (weilDegree K)

@[simp, grind =]
theorem weilNormChar_apply {k : Type*} [Monoid k] (q : kˣ) (w : WeilGroup K) :
    weilNormChar K q w = q ^ (-(weilDegree K w).toAdd) := by
  simp [weilNormChar, zpow_neg]

@[simp]
theorem weilNormChar_one {k : Type*} [Monoid k] :
    weilNormChar K (1 : kˣ) = 1 := by ext w; simp

/-- Over a commutative monoid `k`, `q ↦ weilNormChar K q` is multiplicative in `q`. -/
theorem weilNormChar_mul {k : Type*} [CommMonoid k] (q₁ q₂ : kˣ) :
    weilNormChar K (q₁ * q₂) = weilNormChar K q₁ * weilNormChar K q₂ := by
  ext w; simp [mul_zpow, mul_comm]

/-- Over a commutative monoid `k`, `weilNormChar K q⁻¹ = (weilNormChar K q)⁻¹`. -/
theorem weilNormChar_inv {k : Type*} [CommMonoid k] (q : kˣ) :
    weilNormChar K q⁻¹ = (weilNormChar K q)⁻¹ := by ext w; simp

/-- Every inertia element lies in the kernel of `weilNormChar K q`. -/
@[simp]
theorem weilNormChar_comp_inertiaToWeil {k : Type*} [Monoid k] (q : kˣ) :
    (weilNormChar K q).comp (inertiaToWeil K) = 1 := by ext σ; simp

/-- `weilNormChar K q` is unramified on `WeilGroup K`. -/
theorem isUnramifiedWeilChar_weilNormChar {k : Type*} [Monoid k] (q : kˣ) :
    IsUnramifiedWeilChar K (weilNormChar K q) :=
  isUnramifiedWeilChar_comp_weilDegree K (zpowersHom kˣ q⁻¹)

/-- The kernel of `weilNormChar K q` is an open subgroup of `WeilGroup K`. -/
theorem isOpen_ker_weilNormChar {k : Type*} [Monoid k] (q : kˣ) :
    IsOpen ((weilNormChar K q).ker : Set (WeilGroup K)) :=
  (isUnramifiedWeilChar_weilNormChar K q).isOpen_ker

/-- `weilNormChar K q` is continuous for every topology on `kˣ`. -/
@[fun_prop]
theorem continuous_weilNormChar {k : Type*} [Monoid k] [TopologicalSpace kˣ] (q : kˣ) :
    Continuous (weilNormChar K q) :=
  (weilNormChar K q).continuous_of_isOpen_ker (isOpen_ker_weilNormChar K q)

/-- Over any commutative semiring `k`, `Representation.ofLinearCharacter (weilNormChar K q)` is
smooth. -/
theorem isSmooth_ofLinearCharacter_weilNormChar {k : Type*} [CommSemiring k] (q : kˣ) :
    (Representation.ofLinearCharacter (weilNormChar K q)).IsSmooth :=
  Representation.isSmooth_ofLinearCharacter_of_isOpen_ker (isOpen_ker_weilNormChar K q)

/-- Over any Noetherian commutative ring `k`, `Representation.ofLinearCharacter (weilNormChar K q)`
is admissible. -/
theorem isAdmissible_ofLinearCharacter_weilNormChar {k : Type*} [CommRing k] [IsNoetherianRing k]
    (q : kˣ) :
    (Representation.ofLinearCharacter (weilNormChar K q)).IsAdmissible :=
  Representation.isAdmissible_ofLinearCharacter_of_isOpen_ker (isOpen_ker_weilNormChar K q)

/-- **Finite-extension scale transfer.** Pulling `weilNormChar K q` back along
`weilTransfer K L ι : WeilGroup L →* WeilGroup K` yields
`weilNormChar L (q ^ inertiaDegree K L)`. -/
@[simp]
theorem weilNormChar_comp_weilTransfer (L : Type v) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [FiniteDimensional K L] (ι : L →ₐ[K] SeparableClosure K) {k : Type*} [Monoid k] (q : kˣ) :
    (weilNormChar K q).comp (weilTransfer K L ι) = weilNormChar L (q ^ inertiaDegree K L) := by
  ext w
  rw [MonoidHom.comp_apply, weilNormChar_apply, weilDegree_weilTransfer, toAdd_pow, nsmul_eq_mul,
    weilNormChar_apply, ← zpow_natCast, ← zpow_mul, mul_neg]

end WeilNormChar

/-- In characteristic zero, `(localLanglandsGL1 K kˣ).symm` sends `weilNormChar K q` to the local
valuation scale character `x ↦ q ^ (-(normalizedValuation K x).toAdd)`. -/
theorem localLanglandsGL1_symm_weilNormChar_apply {K : Type} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] {k : Type*} [CommMonoid k]
    [TopologicalSpace kˣ] [ContinuousMul kˣ] [T1Space kˣ] (q : kˣ) (x : Kˣ) :
    (localLanglandsGL1 K kˣ).symm ⟨weilNormChar K q, continuous_weilNormChar K q⟩ x =
      q ^ (-(normalizedValuation K x).toAdd) :=
  (DFunLike.congr_fun (localLanglandsGL1_symm_comp_weilDegree K kˣ
    ⟨zpowersHom kˣ q⁻¹, continuous_of_discreteTopology⟩) x).trans (by simp [zpow_neg])

/-! ### Domain-authentic `[Nontrivial]` witnesses over `ℚ_[3]` -/

section PadicThreeWitnesses

/-- The residue prime `3` as a uniformizer in `ℚ_[3]ˣ`. -/
def padicThreeUniformizer : ℚ_[3]ˣ :=
  Units.mk0 (3 : ℚ_[3]) (Nat.cast_ne_zero.mpr (by decide))

@[simp]
theorem normalizedValuation_padicThreeUniformizer :
    normalizedValuation ℚ_[3] padicThreeUniformizer = Multiplicative.ofAdd 1 :=
  (TauCeti.isUniformizer_def _).mp (TauCeti.Padic.isUniformizer_natCast_self 3)

/-- Nontrivial unramified continuous character `ℚ_[3]ˣ →ₜ* ℤˣ` sending `x` to
`(-1) ^ (normalizedValuation ℚ_[3] x).toAdd`. -/
def padicThreeUnramifiedSignChar : ℚ_[3]ˣ →ₜ* ℤˣ :=
  (⟨zpowersHom ℤˣ (-1 : ℤˣ), continuous_of_discreteTopology⟩ : Multiplicative ℤ →ₜ* ℤˣ).comp
    ⟨normalizedValuation ℚ_[3], continuous_normalizedValuation ℚ_[3]⟩

@[simp]
theorem padicThreeUnramifiedSignChar_apply (x : ℚ_[3]ˣ) :
    padicThreeUnramifiedSignChar x = (-1 : ℤˣ) ^ (normalizedValuation ℚ_[3] x).toAdd := (rfl)

/-- `padicThreeUnramifiedSignChar` evaluates to `-1` at `3 ∈ ℚ_[3]ˣ`, hence is nontrivial. -/
theorem padicThreeUnramifiedSignChar_ne_one : padicThreeUnramifiedSignChar ≠ 1 := by
  intro h
  have hval := DFunLike.congr_fun h padicThreeUniformizer
  simp [padicThreeUnramifiedSignChar_apply] at hval

/-- `padicThreeUnramifiedSignChar` is an unramified local character of `ℚ_[3]ˣ`. -/
theorem isUnramifiedLocalChar_padicThreeUnramifiedSignChar :
    IsUnramifiedLocalChar ℚ_[3] padicThreeUnramifiedSignChar.toMonoidHom :=
  isUnramifiedLocalChar_comp_normalizedValuation ℚ_[3] (zpowersHom ℤˣ (-1 : ℤˣ))

/-- Under `localLanglandsGL1 ℚ_[3] ℤˣ`, `padicThreeUnramifiedSignChar` corresponds to
`weilNormChar ℚ_[3] (-1)`. -/
theorem localLanglandsGL1_padicThreeUnramifiedSignChar :
    (localLanglandsGL1 ℚ_[3] ℤˣ padicThreeUnramifiedSignChar).toMonoidHom =
      weilNormChar ℚ_[3] (-1 : ℤˣ) := by
  rw [padicThreeUnramifiedSignChar, localLanglandsGL1_comp_normalizedValuation]
  simp [weilNormChar]
  rfl

private def zmodThreeUnitsToIntUnits : (ZMod 3)ˣ →* ℤˣ where
  toFun u := if u = 1 then 1 else -1
  map_one' := rfl
  map_mul' := by decide

private def padicThreeResidueUnitsEquiv :
    rootsOfUnity (Nat.card 𝓀[ℚ_[3]] - 1) ℚ_[3] ≃* (ZMod 3)ˣ :=
  (TauCeti.rootsOfUnityAlgebraMulEquivUnitsResidueField 𝒪[ℚ_[3]] ℚ_[3]).trans <|
    Units.mapEquiv
      ((IsLocalRing.ResidueField.mapEquiv (Padic.integerRingEquiv 3)).trans
        PadicInt.residueField).toMulEquiv

private def padicThreeUnitZeroQuadChar : unitFiltration ℚ_[3] 0 →ₜ* ℤˣ := by
  have : Finite (rootsOfUnity (Nat.card 𝓀[ℚ_[3]] - 1) ℚ_[3]) :=
    Finite.of_equiv _ padicThreeResidueUnitsEquiv.toEquiv.symm
  have : DiscreteTopology (rootsOfUnity (Nat.card 𝓀[ℚ_[3]] - 1) ℚ_[3]) :=
    Finite.instDiscreteTopology
  exact
    (ContinuousMonoidHom.mk
        (zmodThreeUnitsToIntUnits.comp padicThreeResidueUnitsEquiv.toMonoidHom)
        continuous_of_discreteTopology).comp
      ((ContinuousMonoidHom.fst _ _).comp
        (TauCeti.unitFiltrationZeroEquivProd ℚ_[3] :
          unitFiltration ℚ_[3] 0 →ₜ*
            rootsOfUnity (Nat.card 𝓀[ℚ_[3]] - 1) ℚ_[3] × unitFiltration ℚ_[3] 1))

/-- Nontrivial ramified continuous character `ℚ_[3]ˣ →ₜ* ℤˣ` projecting onto
`unitFiltration ℚ_[3] 0` (relative to `3`) followed by the mod-`3` residue quadratic character. -/
def padicThreeRamifiedQuadChar : ℚ_[3]ˣ →ₜ* ℤˣ :=
  padicThreeUnitZeroQuadChar.comp
    ((ContinuousMonoidHom.snd _ _).comp
      (TauCeti.unitsEquivIntProd ℚ_[3] padicThreeUniformizer
        normalizedValuation_padicThreeUniformizer :
        ℚ_[3]ˣ →ₜ* Multiplicative ℤ × unitFiltration ℚ_[3] 0))

/-- There exists an integral unit `u ∈ unitFiltration ℚ_[3] 0` with
`padicThreeRamifiedQuadChar u = -1`. -/
theorem exists_mem_unitFiltration_zero_padicThreeRamifiedQuadChar_eq_neg_one :
    ∃ u ∈ unitFiltration ℚ_[3] 0, padicThreeRamifiedQuadChar u = -1 := by
  let ζ := padicThreeResidueUnitsEquiv.symm (-1 : (ZMod 3)ˣ)
  let u : unitFiltration ℚ_[3] 0 := (TauCeti.unitFiltrationZeroEquivProd ℚ_[3]).symm (ζ, 1)
  refine ⟨(u : ℚ_[3]ˣ), u.2, ?_⟩
  have he1 :
      TauCeti.unitsEquivIntProd ℚ_[3] padicThreeUniformizer
          normalizedValuation_padicThreeUniformizer (u : ℚ_[3]ˣ) = (1, u) := by
    rw [← (TauCeti.unitsEquivIntProd ℚ_[3] padicThreeUniformizer
      normalizedValuation_padicThreeUniformizer).eq_symm_apply]
    simp
  change padicThreeUnitZeroQuadChar
      (TauCeti.unitsEquivIntProd ℚ_[3] padicThreeUniformizer
        normalizedValuation_padicThreeUniformizer (u : ℚ_[3]ˣ)).2 = -1
  rw [he1]
  change zmodThreeUnitsToIntUnits
      (padicThreeResidueUnitsEquiv ((TauCeti.unitFiltrationZeroEquivProd ℚ_[3] u).1)) = -1
  rw [show TauCeti.unitFiltrationZeroEquivProd ℚ_[3] u = (ζ, 1) from
    (TauCeti.unitFiltrationZeroEquivProd ℚ_[3]).apply_symm_apply (ζ, 1)]
  change zmodThreeUnitsToIntUnits (padicThreeResidueUnitsEquiv ζ) = -1
  rw [padicThreeResidueUnitsEquiv.apply_symm_apply]
  decide

/-- `padicThreeRamifiedQuadChar` is nontrivial. -/
theorem padicThreeRamifiedQuadChar_ne_one : padicThreeRamifiedQuadChar ≠ 1 := by
  obtain ⟨u, -, hu⟩ := exists_mem_unitFiltration_zero_padicThreeRamifiedQuadChar_eq_neg_one
  intro h
  have h1 : padicThreeRamifiedQuadChar u = 1 := DFunLike.congr_fun h u
  rw [hu] at h1
  exact absurd h1 (by decide)

/-- `padicThreeRamifiedQuadChar` is ramified (`¬ IsUnramifiedLocalChar`) on `ℚ_[3]ˣ`. -/
theorem not_isUnramifiedLocalChar_padicThreeRamifiedQuadChar :
    ¬ IsUnramifiedLocalChar ℚ_[3] padicThreeRamifiedQuadChar.toMonoidHom := by
  rw [isUnramifiedLocalChar_iff_forall_mem_unitFiltration_zero]
  push Not
  obtain ⟨u, hu, hval⟩ := exists_mem_unitFiltration_zero_padicThreeRamifiedQuadChar_eq_neg_one
  refine ⟨u, hu, ?_⟩
  change padicThreeRamifiedQuadChar u ≠ 1
  rw [hval]
  decide

/-- **Domain-authentic nontrivial unramified witness over `ℚ_[3]`.** -/
theorem exists_nontrivial_unramified_local_and_weil_char :
    ∃ χ : ℚ_[3]ˣ →ₜ* ℤˣ,
      χ ≠ 1 ∧ IsUnramifiedLocalChar ℚ_[3] χ.toMonoidHom ∧
      localLanglandsGL1 ℚ_[3] ℤˣ χ ≠ 1 ∧
      IsUnramifiedWeilChar ℚ_[3] (localLanglandsGL1 ℚ_[3] ℤˣ χ).toMonoidHom ∧
      (Representation.ofLinearCharacter
        (localLanglandsGL1 ℚ_[3] ℤˣ χ).toMonoidHom).IsSmooth :=
  ⟨padicThreeUnramifiedSignChar, padicThreeUnramifiedSignChar_ne_one,
    isUnramifiedLocalChar_padicThreeUnramifiedSignChar,
    (map_ne_one_iff (localLanglandsGL1 ℚ_[3] ℤˣ)
      (localLanglandsGL1 ℚ_[3] ℤˣ).injective).mpr padicThreeUnramifiedSignChar_ne_one,
    (isUnramifiedWeilChar_localLanglandsGL1_iff ℚ_[3] ℤˣ _).mpr
      isUnramifiedLocalChar_padicThreeUnramifiedSignChar,
    Representation.isSmooth_ofLinearCharacter_continuousMonoidHom _⟩

/-- **Domain-authentic nontrivial ramified witness over `ℚ_[3]`.** -/
theorem exists_nontrivial_ramified_local_and_weil_char :
    ∃ χ : ℚ_[3]ˣ →ₜ* ℤˣ,
      χ ≠ 1 ∧ ¬ IsUnramifiedLocalChar ℚ_[3] χ.toMonoidHom ∧
      localLanglandsGL1 ℚ_[3] ℤˣ χ ≠ 1 ∧
      ¬ IsUnramifiedWeilChar ℚ_[3] (localLanglandsGL1 ℚ_[3] ℤˣ χ).toMonoidHom ∧
      (Representation.ofLinearCharacter
        (localLanglandsGL1 ℚ_[3] ℤˣ χ).toMonoidHom).IsSmooth :=
  ⟨padicThreeRamifiedQuadChar, padicThreeRamifiedQuadChar_ne_one,
    not_isUnramifiedLocalChar_padicThreeRamifiedQuadChar,
    (map_ne_one_iff (localLanglandsGL1 ℚ_[3] ℤˣ)
      (localLanglandsGL1 ℚ_[3] ℤˣ).injective).mpr padicThreeRamifiedQuadChar_ne_one,
    mt (isUnramifiedWeilChar_localLanglandsGL1_iff ℚ_[3] ℤˣ _).mp
      not_isUnramifiedLocalChar_padicThreeRamifiedQuadChar,
    Representation.isSmooth_ofLinearCharacter_continuousMonoidHom _⟩

/-- The trivial subgroup `⊥` of `ℚ_[3]ˣ` is not open, as `unitFiltration ℚ_[3] 0` is compact and
infinite. -/
theorem not_isOpen_bot_padicThreeUnits :
    ¬ IsOpen ((⊥ : Subgroup ℚ_[3]ˣ) : Set ℚ_[3]ˣ) := by
  intro hopen
  have hdisc : DiscreteTopology ℚ_[3]ˣ :=
    discreteTopology_iff_isOpen_singleton_one.mpr (by simpa using hopen)
  have : Finite (unitFiltration ℚ_[3] 0) :=
    (isCompact_unitFiltration (K := ℚ_[3]) 0).finite_of_discrete.to_subtype
  let f : ℕ → unitFiltration ℚ_[3] 0 := fun n ↦ by
    have hu : IsUnit ((3 * (n : ℤ) + 1 : ℤ) : 𝒪[ℚ_[3]]) :=
      Padic.isUnit_intCast_integerRing (by omega)
    exact ⟨Units.map (Subring.subtype 𝒪[ℚ_[3]]).toMonoidHom hu.unit,
      mem_unitFiltration_iff_exists.mpr ⟨hu.unit, by simp, rfl⟩⟩
  refine not_injective_infinite_finite f fun m n hmn ↦ ?_
  have hval : ((f m : ℚ_[3]ˣ) : ℚ_[3]) = ((f n : ℚ_[3]ˣ) : ℚ_[3]) :=
    congrArg (fun u : unitFiltration ℚ_[3] 0 ↦ ((u : ℚ_[3]ˣ) : ℚ_[3])) hmn
  change (((3 * (m : ℤ) + 1 : ℤ) : 𝒪[ℚ_[3]]) : ℚ_[3]) =
    (((3 * (n : ℤ) + 1 : ℤ) : 𝒪[ℚ_[3]]) : ℚ_[3]) at hval
  have hint : (3 * (m : ℤ) + 1 : ℤ) = 3 * (n : ℤ) + 1 :=
    Int.cast_injective (α := ℚ_[3]) (by simpa using hval)
  omega

/-- **Non-smooth rank-one linear character witness over `ℚ_[3]`.** The tautological `3`-adic
character `MonoidHom.id ℚ_[3]ˣ : ℚ_[3]ˣ →* ℚ_[3]ˣ` defines an algebraic rank-one `ℚ_[3]`-linear
representation that is *not* smooth. -/
theorem not_isSmooth_ofLinearCharacter_id_padicThreeUnits :
    ¬ (Representation.ofLinearCharacter (MonoidHom.id ℚ_[3]ˣ)).IsSmooth := by
  rw [Representation.isSmooth_ofLinearCharacter_iff, MonoidHom.ker_id]
  exact not_isOpen_bot_padicThreeUnits

end PadicThreeWitnesses

end

end TauCeti.ClassFieldTheory
