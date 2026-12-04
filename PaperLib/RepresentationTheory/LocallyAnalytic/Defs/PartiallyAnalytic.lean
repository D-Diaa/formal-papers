module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RepresentationTheory.Intertwining

/-!
# Partially Locally Analytic Representations and Functorial Operations

This module develops the core theory of partially locally analytic representations over a
commutative coefficient ring `E`:

1. **Partially locally analytic representations**: `Representation.PartiallyAnalytic E G 𝔤 ι V`
   bundles an `E`-linear `G`-representation, pairwise commuting directional Lie algebra actions
   `ι → (𝔤 →ₗ⁅E⁆ Module.End E V)`, and a monotone `G`- and `𝔤`-stable analyticity filtration
   `Set ι → Submodule E V` annihilated outside `J`.
2. **Constructions and morphisms**: defines `IsLocallyAnalyticAt`, Lie annihilators
   `lieAnnihilatorSubmodule`, principal supported representations `ofSupported`, restrictions
   `restrict`, quotients `quotient`, bundled analytic intertwining morphisms `Hom`, canonical
   inclusions `subtypeHom`, the universal corestriction isomorphism `homRestrictLinearEquiv`, and
   tensor products `tprod`.

## Main declarations

* `Representation.PartiallyAnalytic`, `Representation.PartiallyAnalytic.IsLocallyAnalyticAt`,
  `Representation.PartiallyAnalytic.lieAnnihilatorSubmodule`,
  `Representation.PartiallyAnalytic.ofSupported`, `Representation.PartiallyAnalytic.restrict`,
  `Representation.PartiallyAnalytic.quotient`, `Representation.PartiallyAnalytic.Hom`,
  `Representation.PartiallyAnalytic.subtypeHom`,
  `Representation.PartiallyAnalytic.homRestrictLinearEquiv`,
  `Representation.PartiallyAnalytic.tprod`.
-/

public section

open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Partially locally analytic representations -/

namespace Representation

/-- A partially locally analytic representation of `(G, 𝔤, ι)` over `E` on `V`, bundling an
`E`-linear `G`-representation `rep`, pairwise commuting `E`-Lie algebra homomorphisms `lieAct`, and
a monotone `G`- and `𝔤`-stable filtration `anSubmodule` annihilated by `lieAct σ` for `σ ∉ J`. -/
@[ext]
structure PartiallyAnalytic (E G 𝔤 ι V : Type*) [CommRing E] [Group G]
    [LieRing 𝔤] [LieAlgebra E 𝔤] [AddCommGroup V] [Module E V] where
  /-- The underlying `E`-linear representation of `G` on `V`. -/
  rep : Representation E G V
  /-- The `ι`-indexed family of directional `E`-Lie algebra homomorphisms `𝔤 →ₗ⁅E⁆ End_E(V)`. -/
  lieAct : ι → (𝔤 →ₗ⁅E⁆ Module.End E V)
  /-- The analyticity filtration `J ↦ V_{J-an} ≤ V`. -/
  anSubmodule : Set ι → Submodule E V
  /-- Directional Lie actions at distinct indices `σ ≠ τ` commute. -/
  lieAct_comm : ∀ {σ τ : ι}, σ ≠ τ → ∀ (X Y : 𝔤), Commute (lieAct σ X) (lieAct τ Y)
  /-- Monotonicity of the `J`-analytic filtration in `J ⊆ ι`. -/
  anSubmodule_mono : Monotone anSubmodule
  /-- Stability of `anSubmodule J` under the group action `rep`. -/
  rep_mem_anSubmodule : ∀ (J : Set ι) (g : G) {v : V}, v ∈ anSubmodule J → rep g v ∈ anSubmodule J
  /-- Stability of `anSubmodule J` under all directional Lie actions `lieAct σ X`. -/
  lieAct_mem_anSubmodule :
    ∀ (J : Set ι) (σ : ι) (X : 𝔤) {v : V}, v ∈ anSubmodule J → lieAct σ X v ∈ anSubmodule J
  /-- Vanishing of `lieAct σ X` on `anSubmodule J` for every index `σ ∉ J`. -/
  lieAct_eq_zero_of_notMem :
    ∀ {J : Set ι} {σ : ι}, σ ∉ J → ∀ (X : 𝔤) {v : V}, v ∈ anSubmodule J → lieAct σ X v = 0

namespace PartiallyAnalytic

section Basic

variable {E G 𝔤 ι V W U V₁ V₂ : Type*} [CommRing E] [Group G] [LieRing 𝔤] [LieAlgebra E 𝔤]
  [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W] [AddCommGroup U] [Module E U]
  [AddCommGroup V₁] [Module E V₁] [AddCommGroup V₂] [Module E V₂]

/-- `P` is locally `J`-analytic if `P.anSubmodule J = ⊤`. -/
def IsLocallyAnalyticAt (P : PartiallyAnalytic E G 𝔤 ι V) (J : Set ι) : Prop :=
  P.anSubmodule J = ⊤

@[simp, grind =]
theorem isLocallyAnalyticAt_iff {P : PartiallyAnalytic E G 𝔤 ι V} {J : Set ι} :
    P.IsLocallyAnalyticAt J ↔ P.anSubmodule J = ⊤ := Iff.rfl

/-- Local analyticity is monotone in the index set: if `P` is locally `J₁`-analytic and
`J₁ ⊆ J₂`, then `P` is locally `J₂`-analytic. -/
theorem IsLocallyAnalyticAt.mono {P : PartiallyAnalytic E G 𝔤 ι V} {J₁ J₂ : Set ι}
    (h : P.IsLocallyAnalyticAt J₁) (hJ : J₁ ⊆ J₂) : P.IsLocallyAnalyticAt J₂ :=
  top_unique (h.symm ▸ P.anSubmodule_mono hJ)

/-- The `𝔟_J`-annihilated submodule `V^{𝔟_J = 0} = {v ∈ V | ∀ σ ∈ J, ∀ X ∈ 𝔟, α_σ(X)(v) = 0}`. -/
def lieAnnihilatorSubmodule (P : PartiallyAnalytic E G 𝔤 ι V)
    (𝔟 : LieSubalgebra E 𝔤) (J : Set ι) : Submodule E V where
  carrier := {v : V | ∀ σ ∈ J, ∀ X ∈ 𝔟, P.lieAct σ X v = 0}
  zero_mem' σ _ X _ := map_zero (P.lieAct σ X)
  add_mem' {v₁ v₂} hv₁ hv₂ σ hσ X hX := by rw [map_add, hv₁ σ hσ X hX, hv₂ σ hσ X hX, add_zero]
  smul_mem' c {v} hv σ hσ X hX := by rw [map_smul, hv σ hσ X hX, smul_zero]

theorem lieAnnihilatorSubmodule_def (P : PartiallyAnalytic E G 𝔤 ι V)
    (𝔟 : LieSubalgebra E 𝔤) (J : Set ι) :
    (P.lieAnnihilatorSubmodule 𝔟 J : Set V) =
      {v : V | ∀ σ ∈ J, ∀ X ∈ 𝔟, P.lieAct σ X v = 0} := (rfl)

@[simp, grind =]
theorem mem_lieAnnihilatorSubmodule_iff {P : PartiallyAnalytic E G 𝔤 ι V}
    {𝔟 : LieSubalgebra E 𝔤} {J : Set ι} {v : V} :
    v ∈ P.lieAnnihilatorSubmodule 𝔟 J ↔ ∀ σ ∈ J, ∀ X ∈ 𝔟, P.lieAct σ X v = 0 := Iff.rfl

/-- Every `J`-analytic vector lies in the `𝔟_{Jᶜ}`-annihilated submodule for any `𝔟 ≤ 𝔤`. -/
theorem anSubmodule_le_lieAnnihilatorSubmodule_compl (P : PartiallyAnalytic E G 𝔤 ι V)
    (𝔟 : LieSubalgebra E 𝔤) (J : Set ι) :
    P.anSubmodule J ≤ P.lieAnnihilatorSubmodule 𝔟 Jᶜ :=
  fun _ hv _ hσ X _ ↦ P.lieAct_eq_zero_of_notMem hσ X hv

private noncomputable def principalSubmodule {α : Type*} (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] (S J : Set α) : Submodule R M :=
  @ite _ (S ⊆ J) (Classical.propDecidable (S ⊆ J)) ⊤ ⊥

private theorem principalSubmodule_mono {α : Type*} (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] (S : Set α) : Monotone (principalSubmodule R M S) := by
  intro J₁ J₂ hJ; classical
  change @ite _ (S ⊆ J₁) _ (⊤ : Submodule R M) ⊥ ≤ @ite _ (S ⊆ J₂) _ ⊤ ⊥
  by_cases h₁ : S ⊆ J₁
  · simp [h₁, h₁.trans hJ]
  · simp [h₁]

private theorem map_mem_principalSubmodule {α R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {S J : Set α} (f : M →ₗ[R] M) {v : M}
    (hv : v ∈ principalSubmodule R M S J) : f v ∈ principalSubmodule R M S J := by
  classical
  change v ∈ @ite _ (S ⊆ J) _ (⊤ : Submodule R M) ⊥ at hv
  change f v ∈ @ite _ (S ⊆ J) _ (⊤ : Submodule R M) ⊥
  by_cases h : S ⊆ J
  · simp [h]
  · simp only [h, ↓reduceIte, Submodule.mem_bot] at hv ⊢; rw [hv, map_zero]

/-- Partially locally analytic representation attached to `ρ` and commuting Lie actions `α`
supported on `S ⊆ ι`, equipped with the principal filtration `ℱ_S(J) = if S ⊆ J then ⊤ else ⊥`. -/
noncomputable def ofSupported (ρ : Representation E G V)
    (α : ι → (𝔤 →ₗ⁅E⁆ Module.End E V)) (S : Set ι)
    (hcomm : ∀ {σ τ : ι}, σ ≠ τ → ∀ (X Y : 𝔤), Commute (α σ X) (α τ Y))
    (hsupp : ∀ {σ : ι}, σ ∉ S → α σ = 0) :
    PartiallyAnalytic E G 𝔤 ι V where
  rep := ρ
  lieAct := α
  anSubmodule := principalSubmodule E V S
  lieAct_comm := hcomm
  anSubmodule_mono := principalSubmodule_mono E V S
  rep_mem_anSubmodule _ g {_} hv := map_mem_principalSubmodule (ρ g) hv
  lieAct_mem_anSubmodule _ σ X {_} hv := map_mem_principalSubmodule (α σ X) hv
  lieAct_eq_zero_of_notMem {J σ} hσ X {v} hv := by
    classical
    change v ∈ @ite _ (S ⊆ J) _ (⊤ : Submodule E V) ⊥ at hv
    by_cases h : S ⊆ J
    · rw [hsupp fun hs ↦ hσ (h hs)]; rfl
    · simp only [h, ↓reduceIte, Submodule.mem_bot] at hv; rw [hv, map_zero]

theorem ofSupported_def (ρ : Representation E G V) (α : ι → (𝔤 →ₗ⁅E⁆ Module.End E V)) (S : Set ι)
    (hcomm : ∀ {σ τ : ι}, σ ≠ τ → ∀ (X Y : 𝔤), Commute (α σ X) (α τ Y))
    (hsupp : ∀ {σ : ι}, σ ∉ S → α σ = 0) :
    (ofSupported ρ α S hcomm hsupp).rep = ρ ∧ (ofSupported ρ α S hcomm hsupp).lieAct = α ∧
      ∀ J : Set ι, (ofSupported ρ α S hcomm hsupp).anSubmodule J =
        @ite _ (S ⊆ J) (Classical.propDecidable (S ⊆ J)) ⊤ ⊥ := ⟨rfl, rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem ofSupported_rep (ρ : Representation E G V) (α : ι → (𝔤 →ₗ⁅E⁆ Module.End E V)) (S : Set ι)
    (hcomm : ∀ {σ τ : ι}, σ ≠ τ → ∀ (X Y : 𝔤), Commute (α σ X) (α τ Y))
    (hsupp : ∀ {σ : ι}, σ ∉ S → α σ = 0) : (ofSupported ρ α S hcomm hsupp).rep = ρ := (rfl)

@[simp, grind =]
theorem ofSupported_lieAct (ρ : Representation E G V) (α : ι → (𝔤 →ₗ⁅E⁆ Module.End E V)) (S : Set ι)
    (hcomm : ∀ {σ τ : ι}, σ ≠ τ → ∀ (X Y : 𝔤), Commute (α σ X) (α τ Y))
    (hsupp : ∀ {σ : ι}, σ ∉ S → α σ = 0) : (ofSupported ρ α S hcomm hsupp).lieAct = α := (rfl)

@[simp, grind =]
theorem ofSupported_anSubmodule_of_subset (ρ : Representation E G V)
    (α : ι → (𝔤 →ₗ⁅E⁆ Module.End E V)) {S J : Set ι}
    (hcomm : ∀ {σ τ : ι}, σ ≠ τ → ∀ (X Y : 𝔤), Commute (α σ X) (α τ Y))
    (hsupp : ∀ {σ : ι}, σ ∉ S → α σ = 0) (h : S ⊆ J) :
    (ofSupported ρ α S hcomm hsupp).anSubmodule J = ⊤ := by
  classical
  change @ite _ (S ⊆ J) (Classical.propDecidable (S ⊆ J)) ⊤ ⊥ = ⊤
  exact ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

@[simp, grind =]
theorem ofSupported_anSubmodule_of_not_subset (ρ : Representation E G V)
    (α : ι → (𝔤 →ₗ⁅E⁆ Module.End E V)) {S J : Set ι}
    (hcomm : ∀ {σ τ : ι}, σ ≠ τ → ∀ (X Y : 𝔤), Commute (α σ X) (α τ Y))
    (hsupp : ∀ {σ : ι}, σ ∉ S → α σ = 0) (h : ¬ S ⊆ J) :
    (ofSupported ρ α S hcomm hsupp).anSubmodule J = ⊥ := by
  classical
  change @ite _ (S ⊆ J) (Classical.propDecidable (S ⊆ J)) ⊤ ⊥ = ⊥
  exact ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

/-- The principal supported representation `ofSupported ρ α S hcomm hsupp` is locally
`S`-analytic. -/
theorem isLocallyAnalyticAt_ofSupported (ρ : Representation E G V)
    (α : ι → (𝔤 →ₗ⁅E⁆ Module.End E V)) (S : Set ι)
    (hcomm : ∀ {σ τ : ι}, σ ≠ τ → ∀ (X Y : 𝔤), Commute (α σ X) (α τ Y))
    (hsupp : ∀ {σ : ι}, σ ∉ S → α σ = 0) :
    (ofSupported ρ α S hcomm hsupp).IsLocallyAnalyticAt S :=
  ofSupported_anSubmodule_of_subset ρ α hcomm hsupp Set.Subset.rfl

private def restrictLieAct (P : PartiallyAnalytic E G 𝔤 ι V) (J : Set ι) (σ : ι) :
    𝔤 →ₗ⁅E⁆ Module.End E (P.anSubmodule J) where
  toFun X := (P.lieAct σ X).restrict (fun _ hv ↦ P.lieAct_mem_anSubmodule J σ X hv)
  map_add' X Y := by ext v; exact LinearMap.congr_fun (map_add (P.lieAct σ) X Y) v.1
  map_smul' c X := by ext v; exact LinearMap.congr_fun (map_smul (P.lieAct σ) c X) v.1
  map_lie' {X Y} := by ext v; exact LinearMap.congr_fun ((P.lieAct σ).map_lie (x := X) (y := Y)) v.1

/-- Restricted partially locally analytic representation on `P.anSubmodule J`, equipped with the
intersection filtration `J' ↦ (P.anSubmodule J').comap (P.anSubmodule J).subtype`. -/
def restrict (P : PartiallyAnalytic E G 𝔤 ι V) (J : Set ι) :
    PartiallyAnalytic E G 𝔤 ι (P.anSubmodule J) where
  rep := P.rep.subrepresentation (P.anSubmodule J) (fun g _ hv ↦ P.rep_mem_anSubmodule J g hv)
  lieAct := restrictLieAct P J
  anSubmodule J' := (P.anSubmodule J').comap (P.anSubmodule J).subtype
  lieAct_comm {σ τ} hne X Y := by
    rw [commute_iff_eq]; ext v; exact LinearMap.congr_fun (P.lieAct_comm hne X Y).eq v.1
  anSubmodule_mono _ _ hJ _ hv := P.anSubmodule_mono hJ hv
  rep_mem_anSubmodule J' g {_} hv := P.rep_mem_anSubmodule J' g hv
  lieAct_mem_anSubmodule J' σ X {_} hv := P.lieAct_mem_anSubmodule J' σ X hv
  lieAct_eq_zero_of_notMem {_ _} hσ X {_} hv := Subtype.ext (P.lieAct_eq_zero_of_notMem hσ X hv)

theorem restrict_anSubmodule_def (P : PartiallyAnalytic E G 𝔤 ι V) (J J' : Set ι) :
    (P.restrict J).anSubmodule J' = (P.anSubmodule J').comap (P.anSubmodule J).subtype := (rfl)

@[simp, grind =]
theorem coe_restrict_rep_apply (P : PartiallyAnalytic E G 𝔤 ι V) (J : Set ι)
    (g : G) (v : P.anSubmodule J) : ((P.restrict J).rep g v : V) = P.rep g v.1 := (rfl)

@[simp, grind =]
theorem coe_restrict_lieAct_apply (P : PartiallyAnalytic E G 𝔤 ι V) (J : Set ι)
    (σ : ι) (X : 𝔤) (v : P.anSubmodule J) :
    ((P.restrict J).lieAct σ X v : V) = P.lieAct σ X v.1 := (rfl)

@[simp, grind =]
theorem mem_restrict_anSubmodule_iff (P : PartiallyAnalytic E G 𝔤 ι V)
    (J J' : Set ι) (v : P.anSubmodule J) :
    v ∈ (P.restrict J).anSubmodule J' ↔ v.1 ∈ P.anSubmodule J' := Iff.rfl

/-- Restricting `P` to `P.anSubmodule J` produces a locally `J`-analytic representation. -/
theorem isLocallyAnalyticAt_restrict (P : PartiallyAnalytic E G 𝔤 ι V) (J : Set ι) :
    (P.restrict J).IsLocallyAnalyticAt J := by
  rw [isLocallyAnalyticAt_iff, eq_top_iff]; exact fun v _ ↦ v.2

private def quotientLieAct (P : PartiallyAnalytic E G 𝔤 ι V) (W : Submodule E V)
    (h𝔤 : ∀ (σ : ι) (X : 𝔤) {v : V}, v ∈ W → P.lieAct σ X v ∈ W) (σ : ι) :
    𝔤 →ₗ⁅E⁆ Module.End E (V ⧸ W) where
  toFun X := Submodule.mapQ W W (P.lieAct σ X) (fun _ hv ↦ h𝔤 σ X hv)
  map_add' _ _ := LinearMap.ext fun q ↦ Submodule.Quotient.induction_on W q fun _ ↦ by
    simp [map_add (P.lieAct σ)]
  map_smul' _ _ := LinearMap.ext fun q ↦ Submodule.Quotient.induction_on W q fun _ ↦ by
    simp [map_smul (P.lieAct σ)]
  map_lie' {_ _} := LinearMap.ext fun q ↦ Submodule.Quotient.induction_on W q fun _ ↦ by
    simp [LieRing.of_associative_ring_bracket, mul_apply_eq_comp]

/-- Quotient partially locally analytic representation on `V ⧸ W` modulo a `G`- and `𝔤`-stable
submodule `W ≤ V`, carrying the image filtration `J ↦ (P.anSubmodule J).map W.mkQ`. -/
def quotient (P : PartiallyAnalytic E G 𝔤 ι V) (W : Submodule E V)
    (hG : ∀ (g : G) {v : V}, v ∈ W → P.rep g v ∈ W)
    (h𝔤 : ∀ (σ : ι) (X : 𝔤) {v : V}, v ∈ W → P.lieAct σ X v ∈ W) :
    PartiallyAnalytic E G 𝔤 ι (V ⧸ W) where
  rep := P.rep.quotient W (fun g _ hv ↦ hG g hv)
  lieAct := quotientLieAct P W h𝔤
  anSubmodule J := (P.anSubmodule J).map W.mkQ
  lieAct_comm {σ τ} hne X Y := by
    rw [commute_iff_eq]
    refine LinearMap.ext fun q ↦ Submodule.Quotient.induction_on W q fun v ↦ ?_
    exact congrArg Submodule.Quotient.mk (LinearMap.congr_fun (P.lieAct_comm hne X Y).eq v)
  anSubmodule_mono _ _ hJ := Submodule.map_mono (P.anSubmodule_mono hJ)
  rep_mem_anSubmodule J g := by
    rintro _ ⟨v, hv, rfl⟩; exact ⟨P.rep g v, P.rep_mem_anSubmodule J g hv, rfl⟩
  lieAct_mem_anSubmodule J σ X := by
    rintro _ ⟨v, hv, rfl⟩; exact ⟨P.lieAct σ X v, P.lieAct_mem_anSubmodule J σ X hv, rfl⟩
  lieAct_eq_zero_of_notMem {J σ} hσ X := by
    rintro _ ⟨v, hv, rfl⟩; change Submodule.Quotient.mk (P.lieAct σ X v) = 0
    rw [P.lieAct_eq_zero_of_notMem hσ X hv, Submodule.Quotient.mk_zero]

@[simp, grind =]
theorem quotient_rep_mk (P : PartiallyAnalytic E G 𝔤 ι V) (W : Submodule E V)
    (hG : ∀ (g : G) {v : V}, v ∈ W → P.rep g v ∈ W)
    (h𝔤 : ∀ (σ : ι) (X : 𝔤) {v : V}, v ∈ W → P.lieAct σ X v ∈ W) (g : G) (v : V) :
    (P.quotient W hG h𝔤).rep g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (P.rep g v) :=
  (rfl)

@[simp, grind =]
theorem quotient_lieAct_mk (P : PartiallyAnalytic E G 𝔤 ι V) (W : Submodule E V)
    (hG : ∀ (g : G) {v : V}, v ∈ W → P.rep g v ∈ W)
    (h𝔤 : ∀ (σ : ι) (X : 𝔤) {v : V}, v ∈ W → P.lieAct σ X v ∈ W) (σ : ι) (X : 𝔤) (v : V) :
    (P.quotient W hG h𝔤).lieAct σ X (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (P.lieAct σ X v) := (rfl)

@[simp, grind =]
theorem quotient_anSubmodule (P : PartiallyAnalytic E G 𝔤 ι V) (W : Submodule E V)
    (hG : ∀ (g : G) {v : V}, v ∈ W → P.rep g v ∈ W)
    (h𝔤 : ∀ (σ : ι) (X : 𝔤) {v : V}, v ∈ W → P.lieAct σ X v ∈ W) (J : Set ι) :
    (P.quotient W hG h𝔤).anSubmodule J = (P.anSubmodule J).map W.mkQ := (rfl)

/-- If `P` is locally `J`-analytic, then any `G`- and `𝔤`-stable quotient is locally
`J`-analytic. -/
theorem IsLocallyAnalyticAt.quotient {P : PartiallyAnalytic E G 𝔤 ι V} {J : Set ι}
    (hJ : P.IsLocallyAnalyticAt J) (W : Submodule E V)
    (hG : ∀ (g : G) {v : V}, v ∈ W → P.rep g v ∈ W)
    (h𝔤 : ∀ (σ : ι) (X : 𝔤) {v : V}, v ∈ W → P.lieAct σ X v ∈ W) :
    (P.quotient W hG h𝔤).IsLocallyAnalyticAt J := by
  rw [isLocallyAnalyticAt_iff, quotient_anSubmodule, isLocallyAnalyticAt_iff.mp hJ,
    Submodule.map_top, W.range_mkQ]

/-- Bundled analytic intertwining morphism `Hom_an(P, Q)` between partially locally analytic
representations: an `E`-linear map `V →ₗ[E] W` commuting with `G` and all directional `𝔤`-actions
and preserving `J`-analytic submodules for all `J ⊆ ι`. -/
structure Hom (P : PartiallyAnalytic E G 𝔤 ι V) (Q : PartiallyAnalytic E G 𝔤 ι W) where
  /-- Underlying `E`-linear map `V →ₗ[E] W`. -/
  toLinearMap : V →ₗ[E] W
  /-- Equivariance for the `G`-representations. -/
  map_rep' : ∀ (g : G) (v : V), toLinearMap (P.rep g v) = Q.rep g (toLinearMap v)
  /-- Compatibility with all directional Lie algebra actions. -/
  map_lieAct' : ∀ (σ : ι) (X : 𝔤) (v : V),
    toLinearMap (P.lieAct σ X v) = Q.lieAct σ X (toLinearMap v)
  /-- Preservation of `J`-analytic submodules for every `J ⊆ ι`. -/
  map_mem_anSubmodule' :
    ∀ (J : Set ι) {v : V}, v ∈ P.anSubmodule J → toLinearMap v ∈ Q.anSubmodule J

namespace Hom

/-- Coercion of an analytic intertwining morphism to a function `V → W`. -/
instance instFunLike (P : PartiallyAnalytic E G 𝔤 ι V) (Q : PartiallyAnalytic E G 𝔤 ι W) :
    FunLike (P.Hom Q) V W where
  coe f := f.toLinearMap
  coe_injective f g h := by cases f; cases g; congr; exact LinearMap.ext (congrFun h)

/-- `E`-linear map class instance for `PartiallyAnalytic.Hom`. -/
instance instLinearMapClass (P : PartiallyAnalytic E G 𝔤 ι V) (Q : PartiallyAnalytic E G 𝔤 ι W) :
    LinearMapClass (P.Hom Q) E V W where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

/-- The forgetful map `Hom.toLinearMap` from analytic intertwining morphisms to `E`-linear maps
is injective. -/
theorem toLinearMap_injective {P : PartiallyAnalytic E G 𝔤 ι V} {Q : PartiallyAnalytic E G 𝔤 ι W} :
    Function.Injective (toLinearMap : P.Hom Q → V →ₗ[E] W) :=
  fun f g h ↦ DFunLike.ext f g (LinearMap.congr_fun h)

@[ext]
theorem ext {P : PartiallyAnalytic E G 𝔤 ι V} {Q : PartiallyAnalytic E G 𝔤 ι W}
    {f g : P.Hom Q} (h : ∀ v : V, f v = g v) : f = g := DFunLike.ext f g h

@[simp, grind =]
theorem coe_toLinearMap {P : PartiallyAnalytic E G 𝔤 ι V} {Q : PartiallyAnalytic E G 𝔤 ι W}
    (f : P.Hom Q) : ⇑f.toLinearMap = f := (rfl)

/-- Underlying `G`-intertwining map of an analytic intertwining morphism. -/
def toIntertwiningMap {P : PartiallyAnalytic E G 𝔤 ι V} {Q : PartiallyAnalytic E G 𝔤 ι W}
    (f : P.Hom Q) : P.rep.IntertwiningMap Q.rep where
  toLinearMap := f.toLinearMap
  isIntertwining' g := LinearMap.ext (f.map_rep' g)

theorem toIntertwiningMap_def {P : PartiallyAnalytic E G 𝔤 ι V} {Q : PartiallyAnalytic E G 𝔤 ι W}
    (f : P.Hom Q) : (f.toIntertwiningMap).toLinearMap = f.toLinearMap := (rfl)

@[simp, grind =]
theorem coe_toIntertwiningMap {P : PartiallyAnalytic E G 𝔤 ι V} {Q : PartiallyAnalytic E G 𝔤 ι W}
    (f : P.Hom Q) : ⇑f.toIntertwiningMap = f := (rfl)

@[simp, grind =]
theorem map_rep {P : PartiallyAnalytic E G 𝔤 ι V} {Q : PartiallyAnalytic E G 𝔤 ι W}
    (f : P.Hom Q) (g : G) (v : V) : f (P.rep g v) = Q.rep g (f v) := f.map_rep' g v

@[simp, grind =]
theorem map_lieAct {P : PartiallyAnalytic E G 𝔤 ι V} {Q : PartiallyAnalytic E G 𝔤 ι W}
    (f : P.Hom Q) (σ : ι) (X : 𝔤) (v : V) : f (P.lieAct σ X v) = Q.lieAct σ X (f v) :=
  f.map_lieAct' σ X v

/-- Every analytic intertwining morphism preserves the `J`-analytic submodule for every
`J ⊆ ι`. -/
theorem map_mem_anSubmodule {P : PartiallyAnalytic E G 𝔤 ι V} {Q : PartiallyAnalytic E G 𝔤 ι W}
    (f : P.Hom Q) (J : Set ι) {v : V} (hv : v ∈ P.anSubmodule J) : f v ∈ Q.anSubmodule J :=
  f.map_mem_anSubmodule' J hv

/-- Every analytic intertwining morphism maps `V^{𝔟_J = 0}` into `W^{𝔟_J = 0}`. -/
theorem map_mem_lieAnnihilatorSubmodule
    {P : PartiallyAnalytic E G 𝔤 ι V} {Q : PartiallyAnalytic E G 𝔤 ι W}
    (f : P.Hom Q) (𝔟 : LieSubalgebra E 𝔤) {J : Set ι} {v : V}
    (hv : v ∈ P.lieAnnihilatorSubmodule 𝔟 J) : f v ∈ Q.lieAnnihilatorSubmodule 𝔟 J := by
  intro σ hσ X hX; rw [← f.map_lieAct σ X v, hv σ hσ X hX, map_zero]

/-- Zero analytic intertwining morphism. -/
instance instZero (P : PartiallyAnalytic E G 𝔤 ι V) (Q : PartiallyAnalytic E G 𝔤 ι W) :
    Zero (P.Hom Q) where
  zero := ⟨0, fun _ _ ↦ (map_zero _).symm, fun _ _ _ ↦ (map_zero _).symm,
    fun _ {_} _ ↦ Submodule.zero_mem _⟩

/-- Pointwise addition of analytic intertwining morphisms. -/
instance instAdd (P : PartiallyAnalytic E G 𝔤 ι V) (Q : PartiallyAnalytic E G 𝔤 ι W) :
    Add (P.Hom Q) where
  add f g := ⟨f.toLinearMap + g.toLinearMap,
    fun x v ↦ by simp [LinearMap.add_apply, f.map_rep, g.map_rep],
    fun σ X v ↦ by simp [LinearMap.add_apply, f.map_lieAct, g.map_lieAct],
    fun J {_} hv ↦ add_mem (f.map_mem_anSubmodule J hv) (g.map_mem_anSubmodule J hv)⟩

/-- Pointwise negation of analytic intertwining morphisms. -/
instance instNeg (P : PartiallyAnalytic E G 𝔤 ι V) (Q : PartiallyAnalytic E G 𝔤 ι W) :
    Neg (P.Hom Q) where
  neg f := ⟨-f.toLinearMap, fun x v ↦ by simp [f.map_rep], fun σ X v ↦ by simp [f.map_lieAct],
    fun J {_} hv ↦ neg_mem (f.map_mem_anSubmodule J hv)⟩

/-- Pointwise subtraction of analytic intertwining morphisms. -/
instance instSub (P : PartiallyAnalytic E G 𝔤 ι V) (Q : PartiallyAnalytic E G 𝔤 ι W) :
    Sub (P.Hom Q) where
  sub f g := ⟨f.toLinearMap - g.toLinearMap,
    fun x v ↦ by simp [LinearMap.sub_apply, f.map_rep, g.map_rep],
    fun σ X v ↦ by simp [LinearMap.sub_apply, f.map_lieAct, g.map_lieAct],
    fun J {_} hv ↦ sub_mem (f.map_mem_anSubmodule J hv) (g.map_mem_anSubmodule J hv)⟩

/-- Natural-number scalar multiplication on analytic intertwining morphisms. -/
instance instSMulNat (P : PartiallyAnalytic E G 𝔤 ι V) (Q : PartiallyAnalytic E G 𝔤 ι W) :
    SMul ℕ (P.Hom Q) where
  smul n f := ⟨n • f.toLinearMap, fun g v ↦ by simp [f.map_rep],
    fun σ X v ↦ by simp [f.map_lieAct], fun J {_} hv ↦ nsmul_mem (f.map_mem_anSubmodule J hv) n⟩

/-- Integer scalar multiplication on analytic intertwining morphisms. -/
instance instSMulInt (P : PartiallyAnalytic E G 𝔤 ι V) (Q : PartiallyAnalytic E G 𝔤 ι W) :
    SMul ℤ (P.Hom Q) where
  smul z f := ⟨z • f.toLinearMap, fun g v ↦ by simp [f.map_rep],
    fun σ X v ↦ by simp [f.map_lieAct], fun J {_} hv ↦ zsmul_mem (f.map_mem_anSubmodule J hv) z⟩

/-- `E`-scalar multiplication on analytic intertwining morphisms. -/
instance instSMul (P : PartiallyAnalytic E G 𝔤 ι V) (Q : PartiallyAnalytic E G 𝔤 ι W) :
    SMul E (P.Hom Q) where
  smul c f := ⟨c • f.toLinearMap, fun g v ↦ by simp [f.map_rep],
    fun σ X v ↦ by simp [f.map_lieAct],
    fun J {_} hv ↦ Submodule.smul_mem _ c (f.map_mem_anSubmodule J hv)⟩

@[simp, grind =]
theorem zero_apply {P : PartiallyAnalytic E G 𝔤 ι V} {Q : PartiallyAnalytic E G 𝔤 ι W} (v : V) :
    (0 : P.Hom Q) v = 0 := (rfl)

@[simp, grind =]
theorem add_apply {P : PartiallyAnalytic E G 𝔤 ι V} {Q : PartiallyAnalytic E G 𝔤 ι W}
    (f g : P.Hom Q) (v : V) : (f + g) v = f v + g v := (rfl)

@[simp, grind =]
theorem neg_apply {P : PartiallyAnalytic E G 𝔤 ι V} {Q : PartiallyAnalytic E G 𝔤 ι W}
    (f : P.Hom Q) (v : V) : (-f) v = -f v := (rfl)

@[simp, grind =]
theorem sub_apply {P : PartiallyAnalytic E G 𝔤 ι V} {Q : PartiallyAnalytic E G 𝔤 ι W}
    (f g : P.Hom Q) (v : V) : (f - g) v = f v - g v := (rfl)

@[simp, grind =]
theorem smul_apply {P : PartiallyAnalytic E G 𝔤 ι V} {Q : PartiallyAnalytic E G 𝔤 ι W}
    (c : E) (f : P.Hom Q) (v : V) : (c • f) v = c • f v := (rfl)

/-- Additive commutative group structure on `PartiallyAnalytic.Hom P Q`. -/
instance instAddCommGroup (P : PartiallyAnalytic E G 𝔤 ι V) (Q : PartiallyAnalytic E G 𝔤 ι W) :
    AddCommGroup (P.Hom Q) :=
  toLinearMap_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `E`-module structure on `PartiallyAnalytic.Hom P Q`. -/
instance instModule (P : PartiallyAnalytic E G 𝔤 ι V) (Q : PartiallyAnalytic E G 𝔤 ι W) :
    Module E (P.Hom Q) :=
  toLinearMap_injective.module E
    { toFun := toLinearMap, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (fun _ _ ↦ rfl)

/-- Identity analytic intertwining morphism on `P`. -/
def id (P : PartiallyAnalytic E G 𝔤 ι V) : P.Hom P :=
  ⟨LinearMap.id, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ {_} hv ↦ hv⟩

theorem id_def (P : PartiallyAnalytic E G 𝔤 ι V) : (Hom.id P).toLinearMap = LinearMap.id := (rfl)

@[simp, grind =]
theorem id_apply {P : PartiallyAnalytic E G 𝔤 ι V} (v : V) : Hom.id P v = v := (rfl)

/-- Composition of analytic intertwining morphisms. -/
def comp {P : PartiallyAnalytic E G 𝔤 ι V} {Q : PartiallyAnalytic E G 𝔤 ι W}
    {R : PartiallyAnalytic E G 𝔤 ι U} (g : Q.Hom R) (f : P.Hom Q) : P.Hom R where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_rep' x v := by change g (f (P.rep x v)) = R.rep x (g (f v)); rw [f.map_rep, g.map_rep]
  map_lieAct' σ X v := by
    change g (f (P.lieAct σ X v)) = R.lieAct σ X (g (f v)); rw [f.map_lieAct, g.map_lieAct]
  map_mem_anSubmodule' J {_} hv := g.map_mem_anSubmodule J (f.map_mem_anSubmodule J hv)

theorem comp_def {P : PartiallyAnalytic E G 𝔤 ι V} {Q : PartiallyAnalytic E G 𝔤 ι W}
    {R : PartiallyAnalytic E G 𝔤 ι U} (g : Q.Hom R) (f : P.Hom Q) :
    (g.comp f).toLinearMap = g.toLinearMap.comp f.toLinearMap := (rfl)

@[simp, grind =]
theorem comp_apply {P : PartiallyAnalytic E G 𝔤 ι V} {Q : PartiallyAnalytic E G 𝔤 ι W}
    {R : PartiallyAnalytic E G 𝔤 ι U} (g : Q.Hom R) (f : P.Hom Q) (v : V) :
    (g.comp f) v = g (f v) := (rfl)

@[simp]
theorem id_comp {P : PartiallyAnalytic E G 𝔤 ι V} {Q : PartiallyAnalytic E G 𝔤 ι W}
    (f : P.Hom Q) : (Hom.id Q).comp f = f := by ext; rfl

@[simp]
theorem comp_id {P : PartiallyAnalytic E G 𝔤 ι V} {Q : PartiallyAnalytic E G 𝔤 ι W}
    (f : P.Hom Q) : f.comp (Hom.id P) = f := by ext; rfl

end Hom

/-- The canonical inclusion `V_{J-an} ↪ V` as an analytic intertwining morphism. -/
def subtypeHom (P : PartiallyAnalytic E G 𝔤 ι V) (J : Set ι) : (P.restrict J).Hom P :=
  ⟨(P.anSubmodule J).subtype, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ {_} hv ↦ hv⟩

theorem subtypeHom_def (P : PartiallyAnalytic E G 𝔤 ι V) (J : Set ι) :
    (P.subtypeHom J).toLinearMap = (P.anSubmodule J).subtype := (rfl)

@[simp, grind =]
theorem subtypeHom_apply (P : PartiallyAnalytic E G 𝔤 ι V) (J : Set ι) (v : P.anSubmodule J) :
    P.subtypeHom J v = v.1 := (rfl)

/-- Universal restriction `E`-linear isomorphism `Hom_an(P, Q|_{W_{J-an}}) ≃ₗ[E] Hom_an(P, Q)`
given by post-composition with `Q.subtypeHom J` whenever `P` is locally `J`-analytic. -/
def homRestrictLinearEquiv {P : PartiallyAnalytic E G 𝔤 ι V} {Q : PartiallyAnalytic E G 𝔤 ι W}
    {J : Set ι} (hJ : P.IsLocallyAnalyticAt J) : (P.Hom (Q.restrict J)) ≃ₗ[E] (P.Hom Q) where
  toFun φ := (Q.subtypeHom J).comp φ
  invFun f := ⟨f.toLinearMap.codRestrict (Q.anSubmodule J) fun v ↦
      f.map_mem_anSubmodule J ((isLocallyAnalyticAt_iff.mp hJ).symm ▸ Submodule.mem_top),
    fun g v ↦ Subtype.ext (f.map_rep g v), fun σ X v ↦ Subtype.ext (f.map_lieAct σ X v),
    fun J' {_} hv ↦ f.map_mem_anSubmodule J' hv⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem homRestrictLinearEquiv_def {P : PartiallyAnalytic E G 𝔤 ι V}
    {Q : PartiallyAnalytic E G 𝔤 ι W} {J : Set ι} (hJ : P.IsLocallyAnalyticAt J)
    (φ : P.Hom (Q.restrict J)) : homRestrictLinearEquiv hJ φ = (Q.subtypeHom J).comp φ := (rfl)

@[simp, grind =]
theorem homRestrictLinearEquiv_apply {P : PartiallyAnalytic E G 𝔤 ι V}
    {Q : PartiallyAnalytic E G 𝔤 ι W} {J : Set ι} (hJ : P.IsLocallyAnalyticAt J)
    (φ : P.Hom (Q.restrict J)) (v : V) : homRestrictLinearEquiv hJ φ v = (φ v).1 := (rfl)

@[simp, grind =]
theorem coe_homRestrictLinearEquiv_symm_apply {P : PartiallyAnalytic E G 𝔤 ι V}
    {Q : PartiallyAnalytic E G 𝔤 ι W} {J : Set ι} (hJ : P.IsLocallyAnalyticAt J)
    (f : P.Hom Q) (v : V) :
    (((homRestrictLinearEquiv hJ).symm f v : Q.anSubmodule J) : W) = f v := (rfl)

private noncomputable def tprodLieAct
    (P₁ : PartiallyAnalytic E G 𝔤 ι V₁) (P₂ : PartiallyAnalytic E G 𝔤 ι V₂) (σ : ι) :
    𝔤 →ₗ⁅E⁆ Module.End E (V₁ ⊗[E] V₂) where
  toFun X :=
    (TensorProduct.mapBilinear (RingHom.id E) V₁ V₂ V₁ V₂).flip LinearMap.id (P₁.lieAct σ X) +
      TensorProduct.mapBilinear (RingHom.id E) V₁ V₂ V₁ V₂ LinearMap.id (P₂.lieAct σ X)
  map_add' _ _ := by simp only [map_add]; abel
  map_smul' _ _ := by simp only [map_smul, RingHom.id_apply, smul_add]
  map_lie' {X Y} := by
    apply TensorProduct.ext'; intro v₁ v₂
    simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.add_apply,
      LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.flip_apply,
      TensorProduct.mapBilinear_apply, TensorProduct.map_tmul, LinearMap.id_apply, map_add,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    abel

/-- Tensor product `V₁ ⊗[E] V₂` of two partially locally analytic representations, carrying the
diagonal `G`-action, derivation Lie actions `α_{1,σ}(X) ⊗ id + id ⊗ α_{2,σ}(X)`, and image
filtration `Submodule.map₂ (TensorProduct.mk E V₁ V₂) (P₁.anSubmodule J) (P₂.anSubmodule J)`. -/
noncomputable def tprod (P₁ : PartiallyAnalytic E G 𝔤 ι V₁) (P₂ : PartiallyAnalytic E G 𝔤 ι V₂) :
    PartiallyAnalytic E G 𝔤 ι (V₁ ⊗[E] V₂) where
  rep := P₁.rep.tprod P₂.rep
  lieAct := tprodLieAct P₁ P₂
  anSubmodule J := Submodule.map₂ (TensorProduct.mk E V₁ V₂) (P₁.anSubmodule J) (P₂.anSubmodule J)
  lieAct_comm {σ τ} hne X Y := by
    rw [commute_iff_eq]; apply TensorProduct.ext'; intro v₁ v₂
    have hc₁ : P₁.lieAct σ X (P₁.lieAct τ Y v₁) = P₁.lieAct τ Y (P₁.lieAct σ X v₁) :=
      LinearMap.congr_fun (P₁.lieAct_comm hne X Y).eq v₁
    have hc₂ : P₂.lieAct σ X (P₂.lieAct τ Y v₂) = P₂.lieAct τ Y (P₂.lieAct σ X v₂) :=
      LinearMap.congr_fun (P₂.lieAct_comm hne X Y).eq v₂
    change tprodLieAct P₁ P₂ σ X (tprodLieAct P₁ P₂ τ Y (v₁ ⊗ₜ[E] v₂)) =
      tprodLieAct P₁ P₂ τ Y (tprodLieAct P₁ P₂ σ X (v₁ ⊗ₜ[E] v₂))
    simp only [tprodLieAct, LieHom.coe_mk, LinearMap.add_apply, LinearMap.flip_apply,
      TensorProduct.mapBilinear_apply, TensorProduct.map_tmul, LinearMap.id_apply, map_add,
      hc₁, hc₂]
    abel
  anSubmodule_mono _ _ hJ :=
    Submodule.map₂_le_map₂ (P₁.anSubmodule_mono hJ) (P₂.anSubmodule_mono hJ)
  rep_mem_anSubmodule J g {_} hz := by
    have hle : Submodule.map₂ (TensorProduct.mk E V₁ V₂) (P₁.anSubmodule J) (P₂.anSubmodule J) ≤
        (Submodule.map₂ (TensorProduct.mk E V₁ V₂) (P₁.anSubmodule J) (P₂.anSubmodule J)).comap
          ((P₁.rep.tprod P₂.rep) g) := Submodule.map₂_le.mpr fun _ hv₁ _ hv₂ ↦
      Submodule.apply_mem_map₂ _ (P₁.rep_mem_anSubmodule J g hv₁) (P₂.rep_mem_anSubmodule J g hv₂)
    exact hle hz
  lieAct_mem_anSubmodule J σ X {_} hz := by
    have hle : Submodule.map₂ (TensorProduct.mk E V₁ V₂) (P₁.anSubmodule J) (P₂.anSubmodule J) ≤
        (Submodule.map₂ (TensorProduct.mk E V₁ V₂) (P₁.anSubmodule J) (P₂.anSubmodule J)).comap
          (tprodLieAct P₁ P₂ σ X) := Submodule.map₂_le.mpr fun _ hv₁ _ hv₂ ↦
      add_mem (Submodule.apply_mem_map₂ _ (P₁.lieAct_mem_anSubmodule J σ X hv₁) hv₂)
        (Submodule.apply_mem_map₂ _ hv₁ (P₂.lieAct_mem_anSubmodule J σ X hv₂))
    exact hle hz
  lieAct_eq_zero_of_notMem {J σ} hσ X {_} hz := by
    have hle : Submodule.map₂ (TensorProduct.mk E V₁ V₂) (P₁.anSubmodule J) (P₂.anSubmodule J) ≤
        LinearMap.ker (tprodLieAct P₁ P₂ σ X) := Submodule.map₂_le.mpr fun v₁ hv₁ v₂ hv₂ ↦ by
      change P₁.lieAct σ X v₁ ⊗ₜ[E] v₂ + v₁ ⊗ₜ[E] P₂.lieAct σ X v₂ = 0
      rw [P₁.lieAct_eq_zero_of_notMem hσ X hv₁, P₂.lieAct_eq_zero_of_notMem hσ X hv₂,
        TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
    exact hle hz

theorem tprod_def (P₁ : PartiallyAnalytic E G 𝔤 ι V₁) (P₂ : PartiallyAnalytic E G 𝔤 ι V₂) :
    (P₁.tprod P₂).rep = P₁.rep.tprod P₂.rep ∧
      ∀ J : Set ι, (P₁.tprod P₂).anSubmodule J =
        Submodule.map₂ (TensorProduct.mk E V₁ V₂) (P₁.anSubmodule J) (P₂.anSubmodule J) :=
  ⟨rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem tprod_rep (P₁ : PartiallyAnalytic E G 𝔤 ι V₁) (P₂ : PartiallyAnalytic E G 𝔤 ι V₂) :
    (P₁.tprod P₂).rep = P₁.rep.tprod P₂.rep := (rfl)

@[simp, grind =]
theorem tprod_lieAct_tmul (P₁ : PartiallyAnalytic E G 𝔤 ι V₁) (P₂ : PartiallyAnalytic E G 𝔤 ι V₂)
    (σ : ι) (X : 𝔤) (v₁ : V₁) (v₂ : V₂) :
    (P₁.tprod P₂).lieAct σ X (v₁ ⊗ₜ[E] v₂) =
      P₁.lieAct σ X v₁ ⊗ₜ[E] v₂ + v₁ ⊗ₜ[E] P₂.lieAct σ X v₂ := (rfl)

@[simp, grind =]
theorem tprod_anSubmodule (P₁ : PartiallyAnalytic E G 𝔤 ι V₁) (P₂ : PartiallyAnalytic E G 𝔤 ι V₂)
    (J : Set ι) :
    (P₁.tprod P₂).anSubmodule J =
      Submodule.map₂ (TensorProduct.mk E V₁ V₂) (P₁.anSubmodule J) (P₂.anSubmodule J) := (rfl)

/-- If both `P₁` and `P₂` are locally `J`-analytic, then `P₁.tprod P₂` is locally `J`-analytic. -/
theorem IsLocallyAnalyticAt.tprod
    {P₁ : PartiallyAnalytic E G 𝔤 ι V₁} {P₂ : PartiallyAnalytic E G 𝔤 ι V₂} {J : Set ι}
    (h₁ : P₁.IsLocallyAnalyticAt J) (h₂ : P₂.IsLocallyAnalyticAt J) :
    (P₁.tprod P₂).IsLocallyAnalyticAt J := by
  rw [isLocallyAnalyticAt_iff] at h₁ h₂ ⊢
  rw [tprod_anSubmodule, h₁, h₂, eq_top_iff]; intro z _
  exact TensorProduct.inductionOn
    (motive := fun x ↦ x ∈ Submodule.map₂ (TensorProduct.mk E V₁ V₂) ⊤ ⊤) z
    (fun _ _ ↦ Submodule.apply_mem_map₂ _ Submodule.mem_top Submodule.mem_top)
    (fun _ _ hx hy ↦ add_mem hx hy)

end Basic

end PartiallyAnalytic

end Representation
