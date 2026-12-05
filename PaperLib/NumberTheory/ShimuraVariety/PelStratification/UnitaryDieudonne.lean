module

public import PaperLib.NumberTheory.ShimuraVariety.PelStratification.EkedahlOort
public import PaperLib.NumberTheory.ShimuraVariety.PelStratification.PolarizedDieudonne
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Mod-`p` Unitary Dieudonné Modules, Final Filtrations, Oort Modules, and Integral Lattices

Exact modulo-`p` and `ℤ/2`-graded unitary Dieudonné modules, final and self-dual final filtrations
with jump function `etaFun`, Oort's elementary modules `M_{m, n}` and word submodules, integer
matrix semilinear operators with Zink's slope-`1/2` periodicity, and concrete nontrivial witnesses.

## Main declarations

- `PaperLib.DieudonneModule.IsModPDieudonnePair`, `IsModPDieudonnePair.toIsFrobVerschiebungPair`,
  `instIsModPDieudonnePairProd`, `IsZ2GradedDieudonnePair`, `IsZ2GradedDieudonnePair.swap`,
  `instIsZ2GradedDieudonnePairProd`, `IsUnitaryModPDieudonne`,
  `IsUnitaryModPDieudonne.{swap,prod,map_equiv}`
- `PaperLib.DieudonneModule.finrank_map_add_finrank_inf_ker_semilinear`,
  `PaperLib.DieudonneModule.IsFinalFiltration`, `IsSelfDualFinalFiltration`, `etaFun`,
  `etaFun_{zero,mono,step_le_one}`, `isElementarySeq_etaFun_half`, `etaFun_symplectic_duality`,
  `isNilpotent_frob_iff_etaFun_one`
- `PaperLib.DieudonneModule.{oortF,oortV,oortFiltration,oortWordDim,oortWordSubmodule}`,
  `instIsModPDieudonnePairOort`, `oortFiltration_{map_frob,comap_verschiebung,ker_frob}`,
  `isFinalFiltration_oortFiltration`, `oortWordSubmodule_oortModule`
- `PaperLib.DieudonneModule.{ringHomIterate,semilinearIterate,matrixSemilinearMap}`,
  `matrixSemilinearMap_int_{comp,iterate}`, `isFrobVerschiebungPair_matrixSemilinearMap_int`,
  `PaperLib.Matrix.isAlt_toBilin'_of_transpose_eq_neg`,
  `isPelPolarizationPairing_matrixSemilinearMap_int`, `pSubmodule_pow_le_iff_fin`,
  `zink_slope_half_{iterate,map_top,frob_map_top}`,
  `zink_slope_half_{mem_map_top_fin_iff,le_pSubmodule_iff,strictAnti_fin}`
-/

public section

open scoped Matrix

namespace PaperLib.DieudonneModule

/-- Every `RingEquiv.toRingHom` is surjective, enabling `Submodule.map` and `LinearMap.range`. -/
scoped instance instRingHomSurjectiveToRingHom {R₁ R₂ : Type*} [Semiring R₁] [Semiring R₂]
    (σ : R₁ ≃+* R₂) : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩

/-! ### 1. Truncated mod-`p` and `ℤ/2`-graded unitary Dieudonné modules -/

section ModPDieudonne
variable {R : Type*} [CommRing R] {σ : R ≃+* R}
  {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
/-- An exact modulo-`p` Dieudonné pair `(F, V)` satisfies `ker F = im V` and `ker V = im F`. -/
class IsModPDieudonnePair (F : M →ₛₗ[σ.toRingHom] M) (V : M →ₛₗ[σ.symm.toRingHom] M) : Prop where
  /-- Exactness at Frobenius: `ker F = im V`. -/
  ker_frob_eq_range_verschiebung : LinearMap.ker F = LinearMap.range V
  /-- Exactness at Verschiebung: `ker V = im F`. -/
  ker_verschiebung_eq_range_frob : LinearMap.ker V = LinearMap.range F

/-- A `ℤ/2`-graded Dieudonné pair on `M = M₁ ⊕ M₂` has complementary summands swapped by `F, V`. -/
class IsZ2GradedDieudonnePair (M₁ M₂ : Submodule R M)
    (F : M →ₛₗ[σ.toRingHom] M) (V : M →ₛₗ[σ.symm.toRingHom] M) : Prop where
  /-- Direct-sum decomposition `M = M₁ ⊕ M₂`. -/
  isCompl : IsCompl M₁ M₂
  /-- `F` maps the first graded piece into the second. -/
  map_frob_left : Submodule.map F M₁ ≤ M₂
  /-- `F` maps the second graded piece into the first. -/
  map_frob_right : Submodule.map F M₂ ≤ M₁
  /-- `V` maps the first graded piece into the second. -/
  map_verschiebung_left : Submodule.map V M₁ ≤ M₂
  /-- `V` maps the second graded piece into the first. -/
  map_verschiebung_right : Submodule.map V M₂ ≤ M₁
section PairLemmas
variable {M₁ M₂ : Submodule R M} {F : M →ₛₗ[σ.toRingHom] M} {V : M →ₛₗ[σ.symm.toRingHom] M}
/-- Characterization of `PaperLib.DieudonneModule.IsModPDieudonnePair`. -/
@[grind =] theorem isModPDieudonnePair_iff :
    IsModPDieudonnePair F V ↔
      LinearMap.ker F = LinearMap.range V ∧ LinearMap.ker V = LinearMap.range F :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Every exact mod-`p` Dieudonné pair is a Frobenius–Verschiebung pair at parameter `0 : R`. -/
theorem IsModPDieudonnePair.toIsFrobVerschiebungPair [h : IsModPDieudonnePair F V] :
    IsFrobVerschiebungPair (0 : R) F V :=
  ⟨map_zero σ, fun x ↦ (LinearMap.mem_ker.mp (h.1 ▸ ⟨x, rfl⟩)).trans (zero_smul R x).symm,
    fun x ↦ (LinearMap.mem_ker.mp (h.2 ▸ ⟨x, rfl⟩)).trans (zero_smul R x).symm⟩

/-- Characterization of `PaperLib.DieudonneModule.IsZ2GradedDieudonnePair`. -/
@[grind =] theorem isZ2GradedDieudonnePair_iff :
    IsZ2GradedDieudonnePair M₁ M₂ F V ↔
      IsCompl M₁ M₂ ∧ Submodule.map F M₁ ≤ M₂ ∧ Submodule.map F M₂ ≤ M₁ ∧
        Submodule.map V M₁ ≤ M₂ ∧ Submodule.map V M₂ ≤ M₁ :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- Swapping `(M₁, M₂) ↦ (M₂, M₁)` preserves `IsZ2GradedDieudonnePair`. -/
theorem IsZ2GradedDieudonnePair.swap (h : IsZ2GradedDieudonnePair M₁ M₂ F V) :
    IsZ2GradedDieudonnePair M₂ M₁ F V := ⟨h.1.symm, h.3, h.2, h.5, h.4⟩
end PairLemmas
private lemma ker_semilinearProdMap {τ : R →+* R} (f : M →ₛₗ[τ] M) (g : N →ₛₗ[τ] N) :
    LinearMap.ker (semilinearProdMap f g) = (LinearMap.ker f).prod (LinearMap.ker g) := by
  ext ⟨x, y⟩; simp [LinearMap.mem_ker, Prod.ext_iff]

private lemma range_semilinearProdMap {τ : R →+* R} [RingHomSurjective τ]
    (f : M →ₛₗ[τ] M) (g : N →ₛₗ[τ] N) :
    LinearMap.range (semilinearProdMap f g) = (LinearMap.range f).prod (LinearMap.range g) := by
  ext ⟨x, y⟩; simp only [LinearMap.mem_range, Submodule.mem_prod, semilinearProdMap_apply,
    Prod.ext_iff]
  exact ⟨fun ⟨⟨a, b⟩, ha, hb⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨(a, b), ha, hb⟩⟩

/-- Direct products of exact mod-`p` Dieudonné pairs inherit an exact mod-`p` pair structure. -/
instance instIsModPDieudonnePairProd {F₁ : M →ₛₗ[σ.toRingHom] M} {V₁ : M →ₛₗ[σ.symm.toRingHom] M}
    {F₂ : N →ₛₗ[σ.toRingHom] N} {V₂ : N →ₛₗ[σ.symm.toRingHom] N}
    [h₁ : IsModPDieudonnePair F₁ V₁] [h₂ : IsModPDieudonnePair F₂ V₂] :
    IsModPDieudonnePair (semilinearProdMap F₁ F₂) (semilinearProdMap V₁ V₂) :=
  ⟨by rw [ker_semilinearProdMap, range_semilinearProdMap, h₁.1, h₂.1],
   by rw [ker_semilinearProdMap, range_semilinearProdMap, h₁.2, h₂.2]⟩

private lemma isCompl_prod_submodule {M₁ M₂ : Submodule R M} {N₁ N₂ : Submodule R N}
    (hM : IsCompl M₁ M₂) (hN : IsCompl N₁ N₂) : IsCompl (M₁.prod N₁) (M₂.prod N₂) :=
  ⟨by rw [disjoint_iff, Submodule.eq_bot_iff]; rintro ⟨x, y⟩ ⟨⟨hx₁, hy₁⟩, ⟨hx₂, hy₂⟩⟩
      exact Prod.ext (hM.disjoint.le_bot ⟨hx₁, hx₂⟩) (hN.disjoint.le_bot ⟨hy₁, hy₂⟩),
   by rw [codisjoint_iff, Submodule.eq_top_iff']; rintro ⟨x, y⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (show x ∈ M₁ ⊔ M₂ by simp [hM.2.eq_top])
      obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp (show y ∈ N₁ ⊔ N₂ by simp [hN.2.eq_top])
      exact Submodule.mem_sup.mpr ⟨(a, c), ⟨ha, hc⟩, (b, d), ⟨hb, hd⟩, rfl⟩⟩

private lemma map_semilinearProdMap_le {τ : R →+* R} [RingHomSurjective τ]
    {f : M →ₛₗ[τ] M} {g : N →ₛₗ[τ] N} {A₁ A₂ : Submodule R M} {B₁ B₂ : Submodule R N}
    (hf : Submodule.map f A₁ ≤ A₂) (hg : Submodule.map g B₁ ≤ B₂) :
    Submodule.map (semilinearProdMap f g) (A₁.prod B₁) ≤ A₂.prod B₂ := by
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩; exact ⟨hf ⟨x, hx, rfl⟩, hg ⟨y, hy, rfl⟩⟩

/-- Direct products of `ℤ/2`-graded Dieudonné pairs inherit a componentwise `ℤ/2`-grading. -/
instance instIsZ2GradedDieudonnePairProd {M₁ M₂ : Submodule R M} {N₁ N₂ : Submodule R N}
    {F₁ : M →ₛₗ[σ.toRingHom] M} {V₁ : M →ₛₗ[σ.symm.toRingHom] M}
    {F₂ : N →ₛₗ[σ.toRingHom] N} {V₂ : N →ₛₗ[σ.symm.toRingHom] N}
    [h₁ : IsZ2GradedDieudonnePair M₁ M₂ F₁ V₁] [h₂ : IsZ2GradedDieudonnePair N₁ N₂ F₂ V₂] :
    IsZ2GradedDieudonnePair (M₁.prod N₁) (M₂.prod N₂)
      (semilinearProdMap F₁ F₂) (semilinearProdMap V₁ V₂) :=
  ⟨isCompl_prod_submodule h₁.1 h₂.1, map_semilinearProdMap_le h₁.2 h₂.2,
    map_semilinearProdMap_le h₁.3 h₂.3, map_semilinearProdMap_le h₁.4 h₂.4,
    map_semilinearProdMap_le h₁.5 h₂.5⟩
end ModPDieudonne

section UnitaryModPDieudonne
variable {k : Type*} [Field k] {σ : k ≃+* k}
  {M N : Type*} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
/-- A `ℤ/2`-graded unitary mod-`p` Dieudonné module of signature `(a, b)` over `(k, σ)` has
`dim M₁ = dim M₂ = a + b`, `dim (M₁ ∩ ker F) = b`, and `dim (M₂ ∩ ker F) = a`. -/
@[expose] def IsUnitaryModPDieudonne (a b : ℕ) (M₁ M₂ : Submodule k M)
    (F : M →ₛₗ[σ.toRingHom] M) (V : M →ₛₗ[σ.symm.toRingHom] M) : Prop :=
  IsModPDieudonnePair F V ∧ IsZ2GradedDieudonnePair M₁ M₂ F V ∧
    Module.finrank k M₁ = a + b ∧ Module.finrank k M₂ = a + b ∧
    Module.finrank k (M₁ ⊓ LinearMap.ker F : Submodule k M) = b ∧
    Module.finrank k (M₂ ⊓ LinearMap.ker F : Submodule k M) = a
section UnitaryBasic
variable {a b : ℕ} {M₁ M₂ : Submodule k M}
  {F : M →ₛₗ[σ.toRingHom] M} {V : M →ₛₗ[σ.symm.toRingHom] M}
/-- Characterization of `PaperLib.DieudonneModule.IsUnitaryModPDieudonne`. -/
@[grind =] theorem isUnitaryModPDieudonne_iff :
    IsUnitaryModPDieudonne a b M₁ M₂ F V ↔
      IsModPDieudonnePair F V ∧ IsZ2GradedDieudonnePair M₁ M₂ F V ∧
        Module.finrank k M₁ = a + b ∧ Module.finrank k M₂ = a + b ∧
        Module.finrank k (M₁ ⊓ LinearMap.ker F : Submodule k M) = b ∧
        Module.finrank k (M₂ ⊓ LinearMap.ker F : Submodule k M) = a := Iff.rfl

/-- Conjugate swapping `(M₁, M₂) ↦ (M₂, M₁)` swaps signature `(a, b) ↦ (b, a)`. -/
theorem IsUnitaryModPDieudonne.swap (h : IsUnitaryModPDieudonne a b M₁ M₂ F V) :
    IsUnitaryModPDieudonne b a M₂ M₁ F V :=
  ⟨h.1, h.2.1.swap, by rw [add_comm]; exact h.2.2.2.1, by rw [add_comm]; exact h.2.2.1,
    h.2.2.2.2.2, h.2.2.2.2.1⟩
end UnitaryBasic
private lemma finrank_prod_submodule [FiniteDimensional k M] [FiniteDimensional k N]
    (A : Submodule k M) (B : Submodule k N) :
    Module.finrank k (A.prod B) = Module.finrank k A + Module.finrank k B :=
  (LinearEquiv.finrank_eq
    { toFun := fun x : A.prod B ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩),
      invFun := fun y : A × B ↦ ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }).trans Module.finrank_prod

/-- Direct products of finite-dimensional unitary mod-`p` Dieudonné modules add signatures. -/
theorem IsUnitaryModPDieudonne.prod [FiniteDimensional k M] [FiniteDimensional k N]
    {a₁ b₁ a₂ b₂ : ℕ} {M₁ M₂ : Submodule k M} {N₁ N₂ : Submodule k N}
    {F₁ : M →ₛₗ[σ.toRingHom] M} {V₁ : M →ₛₗ[σ.symm.toRingHom] M}
    {F₂ : N →ₛₗ[σ.toRingHom] N} {V₂ : N →ₛₗ[σ.symm.toRingHom] N}
    (h₁ : IsUnitaryModPDieudonne a₁ b₁ M₁ M₂ F₁ V₁)
    (h₂ : IsUnitaryModPDieudonne a₂ b₂ N₁ N₂ F₂ V₂) :
    IsUnitaryModPDieudonne (a₁ + a₂) (b₁ + b₂) (M₁.prod N₁) (M₂.prod N₂)
      (semilinearProdMap F₁ F₂) (semilinearProdMap V₁ V₂) := by
  have hinf : ∀ (A : Submodule k M) (B : Submodule k N),
      (A.prod B) ⊓ LinearMap.ker (semilinearProdMap F₁ F₂) =
        (A ⊓ LinearMap.ker F₁).prod (B ⊓ LinearMap.ker F₂) := fun A B ↦ by
    rw [ker_semilinearProdMap]; ext ⟨x, y⟩; simp [and_assoc, and_left_comm]
  exact ⟨instIsModPDieudonnePairProd (h₁ := h₁.1) (h₂ := h₂.1),
    instIsZ2GradedDieudonnePairProd (h₁ := h₁.2.1) (h₂ := h₂.2.1),
    by rw [finrank_prod_submodule, h₁.2.2.1, h₂.2.2.1]; omega,
    by rw [finrank_prod_submodule, h₁.2.2.2.1, h₂.2.2.2.1]; omega,
    by rw [hinf, finrank_prod_submodule, h₁.2.2.2.2.1, h₂.2.2.2.2.1],
    by rw [hinf, finrank_prod_submodule, h₁.2.2.2.2.2, h₂.2.2.2.2.2]⟩

private lemma ker_eq_range_map_equiv {τ₁ τ₂ : k →+* k} [RingHomSurjective τ₂]
    {A_M : M →ₛₗ[τ₁] M} {B_M : M →ₛₗ[τ₂] M} {A_N : N →ₛₗ[τ₁] N} {B_N : N →ₛₗ[τ₂] N}
    (e : M ≃ₗ[k] N) (hA : ∀ x, e (A_M x) = A_N (e x)) (hB : ∀ x, e (B_M x) = B_N (e x))
    (hker : LinearMap.ker A_M = LinearMap.range B_M) : LinearMap.ker A_N = LinearMap.range B_N := by
  have hsymm : ∀ {τ : k →+* k} {f : M →ₛₗ[τ] M} {g : N →ₛₗ[τ] N},
      (∀ x, e (f x) = g (e x)) → ∀ y, e.symm (g y) = f (e.symm y) :=
    fun hf y ↦ e.injective (by simpa using (hf (e.symm y)).symm)
  ext y; refine ⟨fun hy ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · rcases hker ▸ (show e.symm y ∈ LinearMap.ker A_M by
      rw [LinearMap.mem_ker, ← hsymm hA, LinearMap.mem_ker.mp hy, map_zero]) with ⟨x, hx⟩
    exact ⟨e x, by rw [← hB x, hx, e.apply_symm_apply]⟩
  · rw [LinearMap.mem_ker, ← hz, ← e.symm.map_eq_zero_iff, hsymm hA, hsymm hB]
    exact LinearMap.mem_ker.mp (hker ▸ ⟨e.symm z, rfl⟩)

/-- Transport of `IsUnitaryModPDieudonne` along a graded intertwining linear equivalence. -/
theorem IsUnitaryModPDieudonne.map_equiv {a b : ℕ} {M₁ M₂ : Submodule k M} {N₁ N₂ : Submodule k N}
    {F_M : M →ₛₗ[σ.toRingHom] M} {V_M : M →ₛₗ[σ.symm.toRingHom] M}
    {F_N : N →ₛₗ[σ.toRingHom] N} {V_N : N →ₛₗ[σ.symm.toRingHom] N}
    (e : M ≃ₗ[k] N) (he : IsIntertwiningMap F_M V_M F_N V_N e.toLinearMap)
    (he₁ : M₁.map e.toLinearMap = N₁) (he₂ : M₂.map e.toLinearMap = N₂)
    (h : IsUnitaryModPDieudonne a b M₁ M₂ F_M V_M) : IsUnitaryModPDieudonne a b N₁ N₂ F_N V_N := by
  subst he₁ he₂
  have hmap : ∀ {τ : k →+* k} [RingHomSurjective τ] {f : M →ₛₗ[τ] M} {g : N →ₛₗ[τ] N}
      {A B : Submodule k M}, (∀ x, e (f x) = g (e x)) → Submodule.map f A ≤ B →
      Submodule.map g (A.map e.toLinearMap) ≤ B.map e.toLinearMap := by
    rintro τ _ f g A B hc hle _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨f x, hle ⟨x, hx, rfl⟩, hc x⟩
  have hker : ∀ A : Submodule k M,
      (A ⊓ LinearMap.ker F_M).map e.toLinearMap = A.map e.toLinearMap ⊓ LinearMap.ker F_N :=
    fun A ↦ by
      ext y; simp only [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker]
      exact ⟨fun ⟨x, ⟨hxA, hxK⟩, hxy⟩ ↦ ⟨⟨x, hxA, hxy⟩, by rw [← hxy, ← he.1 x, hxK, map_zero]⟩,
        fun ⟨⟨x, hxA, hxy⟩, hyK⟩ ↦ ⟨x, ⟨hxA, e.injective <| by
          rw [show e (F_M x) = F_N y from hxy ▸ he.1 x, hyK, map_zero]⟩, hxy⟩⟩
  exact ⟨⟨ker_eq_range_map_equiv e he.1 he.2 h.1.1, ker_eq_range_map_equiv e he.2 he.1 h.1.2⟩,
    ⟨(Submodule.orderIsoMapComap e).isCompl_iff.mp h.2.1.isCompl,
      hmap he.1 h.2.1.2, hmap he.1 h.2.1.3, hmap he.2 h.2.1.4, hmap he.2 h.2.1.5⟩,
    by rw [e.finrank_map_eq, h.2.2.1], by rw [e.finrank_map_eq, h.2.2.2.1],
    by rw [← hker, e.finrank_map_eq, h.2.2.2.2.1], by rw [← hker, e.finrank_map_eq, h.2.2.2.2.2]⟩
end UnitaryModPDieudonne

/-! ### 2. Final filtrations, jump function `etaFun`, symplectic duality, and `F`-nilpotency -/

section FinalFiltration
variable {k : Type*} [Field k] {σ : k ≃+* k} {M : Type*} [AddCommGroup M] [Module k M]
/-- Semilinear rank-nullity on a subspace: `dim f(W) + dim (W ∩ ker f) = dim W`. -/
theorem finrank_map_add_finrank_inf_ker_semilinear [FiniteDimensional k M]
    (f : M →ₛₗ[σ.toRingHom] M) (W : Submodule k M) :
    Module.finrank k (Submodule.map f W) +
      Module.finrank k (W ⊓ LinearMap.ker f : Submodule k M) = Module.finrank k W := by
  let g : W →ₛₗ[σ.toRingHom] Submodule.map f W :=
    { toFun := fun x ↦ ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩,
      map_add' := fun x y ↦ Subtype.ext (map_add f x.1 y.1),
      map_smul' := fun r x ↦ Subtype.ext (map_smulₛₗ f r x.1) }
  let liftG := (LinearMap.ker g).liftQ g le_rfl
  let j : (W ⧸ LinearMap.ker g) ≃+ Submodule.map f W := AddEquiv.ofBijective liftG.toAddMonoidHom
    ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
     fun ⟨_, x, hx, hy⟩ ↦ ⟨Submodule.Quotient.mk ⟨x, hx⟩, Subtype.ext hy⟩⟩
  have hfin_q : Module.finrank k (W ⧸ LinearMap.ker g) = Module.finrank k (Submodule.map f W) :=
    congrArg Cardinal.toNat (rank_eq_of_equiv_equiv σ j σ.bijective (map_smulₛₗ liftG))
  have hker_eq : (LinearMap.ker g).map W.subtype = W ⊓ LinearMap.ker f := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
      Submodule.mem_inf]
    exact ⟨fun ⟨⟨_, hy⟩, hgy, hxy⟩ ↦ hxy ▸ ⟨hy, congrArg Subtype.val hgy⟩,
      fun ⟨hxW, hfx⟩ ↦ ⟨⟨x, hxW⟩, Subtype.ext hfx, rfl⟩⟩
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.ker g)
  rwa [hfin_q, ← Submodule.finrank_map_subtype_eq W (LinearMap.ker g), hker_eq] at hquot

/-- A **final filtration** of length `d`: complete flag closed under `F`-image and `V`-preimage. -/
@[expose] def IsFinalFiltration {d : ℕ} (F : M →ₛₗ[σ.toRingHom] M) (V : M →ₛₗ[σ.symm.toRingHom] M)
    (W : Fin (d + 1) → Submodule k M) : Prop :=
  W 0 = ⊥ ∧ W (Fin.last d) = ⊤ ∧ StrictMono W ∧ (∀ i, Module.finrank k (W i) = i.val) ∧
    (∀ i, ∃ j, Submodule.map F (W i) = W j) ∧ (∀ i, ∃ j, Submodule.comap V (W i) = W j)

/-- A **self-dual final filtration** relative to `B` satisfies `W_i^⊥ = W_{2q - i}`. -/
@[expose] def IsSelfDualFinalFiltration {q : ℕ} (B : LinearMap.BilinForm k M)
    (F : M →ₛₗ[σ.toRingHom] M) (V : M →ₛₗ[σ.symm.toRingHom] M)
    (W : Fin (2 * q + 1) → Submodule k M) : Prop :=
  IsFinalFiltration F V W ∧ ∀ i : Fin (2 * q + 1), B.orthogonal (W i) = W (Fin.rev i)
section EtaFun
variable {d : ℕ} (F : M →ₛₗ[σ.toRingHom] M)
/-- Jump function `η_W(i) = dim (W_i ∩ ker F)` attached to a filtration `W` and Frobenius `F`. -/
@[expose] noncomputable def etaFun (W : Fin (d + 1) → Submodule k M) (i : Fin (d + 1)) : ℕ :=
  Module.finrank k (W i ⊓ LinearMap.ker F : Submodule k M)

/-- Definitional unfolding of `PaperLib.DieudonneModule.etaFun`. -/
theorem etaFun_def (W : Fin (d + 1) → Submodule k M) (i : Fin (d + 1)) :
    etaFun F W i = Module.finrank k (W i ⊓ LinearMap.ker F : Submodule k M) := rfl

/-- When `W 0 = ⊥`, the jump function vanishes at `0`. -/
theorem etaFun_zero {W : Fin (d + 1) → Submodule k M} (h0 : W 0 = ⊥) : etaFun F W 0 = 0 := by
  rw [etaFun_def, h0, bot_inf_eq, finrank_bot]

/-- On a finite-dimensional space, any monotone filtration induces a monotone jump function. -/
theorem etaFun_mono [FiniteDimensional k M] {W : Fin (d + 1) → Submodule k M} (hW : Monotone W) :
    Monotone (etaFun F W) := fun _ _ hij ↦ Submodule.finrank_mono (inf_le_inf_right _ (hW hij))
end EtaFun
section FinalFiltrationProps
variable {d q : ℕ} {F : M →ₛₗ[σ.toRingHom] M} {V : M →ₛₗ[σ.symm.toRingHom] M}
/-- Characterization of `PaperLib.DieudonneModule.IsFinalFiltration`. -/
@[grind =] theorem isFinalFiltration_iff {W : Fin (d + 1) → Submodule k M} :
    IsFinalFiltration F V W ↔
      W 0 = ⊥ ∧ W (Fin.last d) = ⊤ ∧ StrictMono W ∧ (∀ i, Module.finrank k (W i) = i.val) ∧
        (∀ i, ∃ j, Submodule.map F (W i) = W j) ∧ (∀ i, ∃ j, Submodule.comap V (W i) = W j) :=
  Iff.rfl

/-- Characterization of `PaperLib.DieudonneModule.IsSelfDualFinalFiltration`. -/
@[grind =] theorem isSelfDualFinalFiltration_iff {B : LinearMap.BilinForm k M}
    {W : Fin (2 * q + 1) → Submodule k M} :
    IsSelfDualFinalFiltration B F V W ↔
      IsFinalFiltration F V W ∧ ∀ i : Fin (2 * q + 1), B.orthogonal (W i) = W (Fin.rev i) :=
  Iff.rfl

/-- Across any unit-dimension step of a final filtration, `etaFun` increases by at most `1`. -/
theorem etaFun_step_le_one [FiniteDimensional k M] {W : Fin (d + 1) → Submodule k M}
    (hW : IsFinalFiltration F V W) (i : Fin d) :
    etaFun F W i.succ ≤ etaFun F W i.castSucc + 1 := by
  have hle : W i.castSucc ≤ W i.succ := hW.2.2.1.monotone (Fin.castSucc_le_succ i)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (W i.castSucc) (W i.succ ⊓ LinearMap.ker F)
  have hsup := Submodule.finrank_mono (sup_le hle (inf_le_left : W i.succ ⊓ LinearMap.ker F ≤ _))
  rw [← inf_assoc, inf_eq_left.mpr hle, hW.2.2.2.1 i.castSucc, Fin.val_castSucc] at hmod
  rw [hW.2.2.2.1 i.succ, Fin.val_succ] at hsup; rw [etaFun_def, etaFun_def]; omega

/-- Restricting `etaFun` of a length-`2q` final filtration to `Fin (q + 1)` gives an Oort
elementary sequence (`PaperLib.EkedahlOort.IsElementarySeq`). -/
theorem isElementarySeq_etaFun_half [FiniteDimensional k M]
    {W : Fin (2 * q + 1) → Submodule k M} (hW : IsFinalFiltration F V W) :
    EkedahlOort.IsElementarySeq (fun i : Fin (q + 1) ↦ etaFun F W ⟨i.val, by omega⟩) := by
  refine ⟨etaFun_zero F hW.1, fun i ↦ ?_⟩; dsimp only; let i' : Fin (2 * q) := ⟨i.val, by omega⟩
  rw [show (⟨i.castSucc.val, by omega⟩ : Fin (2 * q + 1)) = i'.castSucc from Fin.ext rfl,
    show (⟨i.succ.val, by omega⟩ : Fin (2 * q + 1)) = i'.succ from Fin.ext rfl]
  exact ⟨etaFun_mono F hW.2.2.1.monotone (Fin.castSucc_le_succ i'), etaFun_step_le_one hW i'⟩

/-- **Symplectic duality of `etaFun`:** for a `2q`-dimensional polarized exact mod-`p` Dieudonné
module with nondegenerate `B` and self-dual final filtration `W`, `η_W(2q - i) + i = η_W(i) + q`. -/
theorem etaFun_symplectic_duality [FiniteDimensional k M]
    {B : LinearMap.BilinForm k M} {W : Fin (2 * q + 1) → Submodule k M}
    (hdim : Module.finrank k M = 2 * q) [hMod : IsModPDieudonnePair F V]
    [hPol : IsPelPolarizationPairing F V B] (hB : B.Nondegenerate)
    (hW : IsSelfDualFinalFiltration B F V W) (i : Fin (2 * q + 1)) :
    etaFun F W (Fin.rev i) + i.val = etaFun F W i + q := by
  have horth_sub : ∀ S : Submodule k M,
      B.orthogonal (Submodule.map F S) = Submodule.comap V (B.orthogonal S) := fun S ↦ by
    ext y; simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_comap]
    exact ⟨fun hy x hx ↦ σ.injective
        (by rw [map_zero, ← hPol.frob_adj x y]; exact hy _ ⟨x, hx, rfl⟩),
      fun hy _ ⟨x, hx, hfx⟩ ↦ by rw [← hfx, hPol.frob_adj x y, hy x hx, map_zero]⟩
  have hkerV_dim : Module.finrank k (LinearMap.ker V) = q := by
    have h1 := LinearMap.BilinForm.finrank_orthogonal hB (LinearMap.range F)
    rw [show B.orthogonal (LinearMap.range F) = LinearMap.ker V by
      rw [← Submodule.map_top, horth_sub, LinearMap.BilinForm.orthogonal_top_eq_bot hB]; rfl,
      ← hMod.2, hdim] at h1
    have := hdim ▸ Submodule.finrank_le (LinearMap.ker V); omega
  have hcomap_ker : Submodule.comap V (W (Fin.rev i)) ⊓ LinearMap.ker V = LinearMap.ker V :=
    inf_eq_right.mpr fun x hx ↦ by
      rw [Submodule.mem_comap, LinearMap.mem_ker.mp hx]; exact Submodule.zero_mem _
  have hrnF := finrank_map_add_finrank_inf_ker_semilinear F (W i)
  rw [hW.1.2.2.2.1 i, ← etaFun_def] at hrnF
  have hrnV := finrank_map_add_finrank_inf_ker_semilinear V (Submodule.comap V (W (Fin.rev i)))
  rw [Submodule.map_comap_eq, ← hMod.1, inf_comm, hcomap_ker, ← etaFun_def, hkerV_dim] at hrnV
  have horth_dim := LinearMap.BilinForm.finrank_orthogonal hB (Submodule.map F (W i))
  rw [horth_sub, hW.2 i, hdim] at horth_dim
  have := hdim ▸ Submodule.finrank_le (Submodule.map F (W i)); omega

/-- **`F`-nilpotency criterion on a final filtration:** for `d ≥ 1`, `F` is nilpotent iff
`η_W(1) = 1`. -/
theorem isNilpotent_frob_iff_etaFun_one [FiniteDimensional k M] (hd : 1 ≤ d)
    {W : Fin (d + 1) → Submodule k M} (hW : IsFinalFiltration F V W) :
    (∃ n : ℕ, ∀ x : M, (⇑F)^[n] x = 0) ↔ etaFun F W ⟨1, by omega⟩ = 1 := by
  let i₁ : Fin (d + 1) := ⟨1, by omega⟩
  constructor
  · rintro ⟨n, hn⟩
    have hle : etaFun F W i₁ ≤ 1 := (Submodule.finrank_mono inf_le_left).trans_eq (hW.2.2.2.1 i₁)
    by_contra hne; change etaFun F W i₁ ≠ 1 at hne
    have hrn := finrank_map_add_finrank_inf_ker_semilinear F (W i₁)
    rw [← etaFun_def, show etaFun F W i₁ = 0 by omega, add_zero, hW.2.2.2.1 i₁] at hrn
    obtain ⟨j, hj⟩ := hW.2.2.2.2.1 i₁
    rw [show j = i₁ from Fin.ext (by rw [← hW.2.2.2.1 j, ← hj, hrn])] at hj
    have hsurj : ∀ m : ℕ, ∀ y ∈ W i₁, ∃ x ∈ W i₁, (⇑F)^[m] x = y := fun m ↦ by
      induction m with
      | zero => exact fun y hy ↦ ⟨y, hy, rfl⟩
      | succ _ ih => intro y hy; obtain ⟨z, hz, rfl⟩ := hj ▸ hy
                     obtain ⟨x, hx, hxz⟩ := ih z hz
                     exact ⟨x, hx, by rw [Function.iterate_succ_apply', hxz]⟩
    obtain ⟨y, hyW, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show W i₁ ≠ ⊥ from fun hbot ↦ by
      have hdim := hW.2.2.2.1 i₁; rw [hbot, finrank_bot] at hdim; exact Nat.zero_ne_one hdim)
    obtain ⟨x, _, hxy⟩ := hsurj n y hyW; exact hy0 (hxy.symm.trans (hn x))
  · intro heta
    have hnil : ∀ m : ℕ, ∀ i : Fin (d + 1), i.val ≤ m → ∀ x ∈ W i, (⇑F)^[m] x = 0 := fun m ↦ by
      induction m with
      | zero => intro i hi x hx
                rw [show i = 0 from Fin.ext (Nat.eq_zero_of_le_zero hi),
                  hW.1, Submodule.mem_bot] at hx; simpa using hx
      | succ m ih =>
        intro i hi x hx; by_cases hi0 : i.val = 0
        · rw [show i = 0 from Fin.ext hi0, hW.1, Submodule.mem_bot] at hx
          exact hx ▸ Function.iterate_fixed (map_zero F) (m + 1)
        · have hge : 1 ≤ etaFun F W i := heta ▸ etaFun_mono F hW.2.2.1.monotone
            (Fin.mk_le_mk.mpr (by omega) : i₁ ≤ i)
          have hrn := finrank_map_add_finrank_inf_ker_semilinear F (W i)
          rw [← etaFun_def, hW.2.2.2.1 i] at hrn
          obtain ⟨j, hj⟩ := hW.2.2.2.2.1 i; rw [Function.iterate_succ_apply]
          exact ih j (by rw [← hW.2.2.2.1 j, ← hj]; omega) (F x) (hj ▸ ⟨x, hx, rfl⟩)
    exact ⟨d, fun x ↦ hnil d (Fin.last d) (by simp) x (hW.2.1 ▸ Submodule.mem_top)⟩
end FinalFiltrationProps
end FinalFiltration

/-! ### 3. Oort's elementary mod-`p` Dieudonné modules `M_{m, n}` and word submodules -/

section OortFiltrationDef
/-- Standard coordinate flag `W_j = {v | ∀ i ≥ j, v i = 0}` on `Fin (m + n) → k`. -/
@[expose] def oortFiltration (k : Type*) [Field k] (m n : ℕ) (j : Fin (m + n + 1)) :
    Submodule k (Fin (m + n) → k) where
  carrier := {v | ∀ i : Fin (m + n), j.val ≤ i.val → v i = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  smul_mem' _ _ ha i hi := by simp [ha i hi]

/-- Dimension of the `j`-th filtration step: `dim (oortFiltration k m n j) = j`. -/
theorem finrank_oortFiltration (k : Type*) [Field k] (m n : ℕ) (j : Fin (m + n + 1)) :
    Module.finrank k (oortFiltration k m n j) = j.val :=
  (LinearEquiv.finrank_eq
    { toFun := fun (v : oortFiltration k m n j) r ↦ v.1 ⟨r.val, by omega⟩,
      invFun := fun (u : Fin j.val → k) ↦
        ⟨fun i ↦ if h : i.val < j.val then u ⟨i.val, h⟩ else 0, fun _ _ ↦ dite_eq_right (by omega)⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      left_inv := fun v ↦ Subtype.ext <| funext fun i ↦ by
        dsimp; split_ifs <;> first | rfl | exact (v.2 i (by omega)).symm,
      right_inv := fun u ↦ funext fun r ↦ by simp [r.isLt] }).trans (Module.finrank_fin_fun k)
end OortFiltrationDef

section OortElementary
variable {k : Type*} [Field k]
/-- Membership characterization for `PaperLib.DieudonneModule.oortFiltration`. -/
@[grind =] theorem mem_oortFiltration_iff {m n : ℕ} {j : Fin (m + n + 1)}
    {v : Fin (m + n) → k} :
    v ∈ oortFiltration k m n j ↔ ∀ i : Fin (m + n), j.val ≤ i.val → v i = 0 := Iff.rfl
section OortOps
variable (σ : k ≃+* k) (m n : ℕ)
/-- Frobenius operator `F` of Oort's elementary mod-`p` Dieudonné module `M_{m, n}`. -/
@[expose] def oortF : (Fin (m + n) → k) →ₛₗ[σ.toRingHom] (Fin (m + n) → k) where
  toFun v i := if h : i.val < m then σ (v ⟨i.val + n, by omega⟩) else 0
  map_add' _ _ := by ext i; dsimp only [Pi.add_apply]; split_ifs <;> simp [map_add]
  map_smul' _ _ := by
    ext i; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp [map_mul]

/-- Coordinate evaluation of `PaperLib.DieudonneModule.oortF`. -/
@[simp, grind =] theorem oortF_apply (v : Fin (m + n) → k) (i : Fin (m + n)) :
    oortF σ m n v i = if h : i.val < m then σ (v ⟨i.val + n, by omega⟩) else 0 := rfl

/-- Verschiebung operator `V` of Oort's elementary mod-`p` Dieudonné module `M_{m, n}`. -/
@[expose] def oortV : (Fin (m + n) → k) →ₛₗ[σ.symm.toRingHom] (Fin (m + n) → k) where
  toFun v i := if h : i.val < n then σ.symm (v ⟨i.val + m, by omega⟩) else 0
  map_add' _ _ := by ext i; dsimp only [Pi.add_apply]; split_ifs <;> simp [map_add]
  map_smul' _ _ := by
    ext i; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp [map_mul]

/-- Coordinate evaluation of `PaperLib.DieudonneModule.oortV`. -/
@[simp, grind =] theorem oortV_apply (v : Fin (m + n) → k) (i : Fin (m + n)) :
    oortV σ m n v i = if h : i.val < n then σ.symm (v ⟨i.val + m, by omega⟩) else 0 := rfl

/-- Action of `oortF σ m n` on the canonical flag: `F(W_j) = W_{j - n}`. -/
theorem oortFiltration_map_frob (j : Fin (m + n + 1)) :
    Submodule.map (oortF σ m n) (oortFiltration k m n j) =
      oortFiltration k m n ⟨j.val - n, by omega⟩ := by
  ext w; simp only [Submodule.mem_map, mem_oortFiltration_iff]
  refine ⟨fun ⟨v, hv, hvw⟩ i hi ↦ by
    rw [← hvw, oortF_apply]; split_ifs <;>
      first | rw [hv ⟨i.val + n, by omega⟩ (by dsimp; omega), map_zero] | rfl, fun hw ↦ ?_⟩
  refine ⟨fun i ↦ if h : n ≤ i.val then σ.symm (w ⟨i.val - n, by omega⟩) else 0,
    fun i hi ↦ by dsimp only; split_ifs <;>
      first | rw [hw ⟨i.val - n, by omega⟩ (by dsimp; omega), map_zero] | rfl, ?_⟩
  ext i; rw [oortF_apply]; by_cases hi : i.val < m
  · simp [hi, show n ≤ i.val + n by omega]
  · rw [dite_eq_right hi]; exact (hw i (by omega)).symm

/-- Preimage action of `oortV σ m n` on `oortFiltration`: `V⁻¹(W_j) = W_{min(m + n, m + j)}`. -/
theorem oortFiltration_comap_verschiebung (j : Fin (m + n + 1)) :
    Submodule.comap (oortV σ m n) (oortFiltration k m n j) =
      oortFiltration k m n ⟨min (m + n) (m + j.val), by omega⟩ := by
  ext v; simp only [Submodule.mem_comap, mem_oortFiltration_iff, oortV_apply]
  refine ⟨fun hv i hi ↦ ?_, fun hv r hr ↦ by
    split_ifs <;> first | rw [hv ⟨r.val + m, by omega⟩ (by dsimp; omega), map_zero] | rfl⟩
  have h := hv ⟨i.val - m, by omega⟩ (by dsimp; omega)
  rw [dite_eq_left (by omega : i.val - m < n),
    show (⟨i.val - m + m, by omega⟩ : Fin (m + n)) = i from Fin.ext (by dsimp; omega)] at h
  exact σ.symm.injective (h.trans (map_zero σ.symm).symm)

/-- Exact kernel characterization `ker (oortF σ m n) = W_n`. -/
theorem oortFiltration_ker_frob :
    LinearMap.ker (oortF σ m n) = oortFiltration k m n ⟨n, by omega⟩ := by
  ext v; simp only [LinearMap.mem_ker, funext_iff, oortF_apply, Pi.zero_apply,
    mem_oortFiltration_iff]
  refine ⟨fun hv i hi ↦ ?_, fun hv i ↦ by
    split_ifs <;> first | rw [hv ⟨i.val + n, by omega⟩ (by dsimp; omega), map_zero] | rfl⟩
  have h := hv ⟨i.val - n, by omega⟩
  rw [dite_eq_left (by omega : i.val - n < m),
    show (⟨i.val - n + n, by omega⟩ : Fin (m + n)) = i from Fin.ext (by dsimp; omega)] at h
  exact σ.injective (h.trans (map_zero σ).symm)

/-- The standard coordinate flag `oortFiltration k m n` is a final filtration of `M_{m, n}`. -/
theorem isFinalFiltration_oortFiltration :
    IsFinalFiltration (oortF σ m n) (oortV σ m n) (oortFiltration k m n) := by
  refine ⟨by ext v; simp [mem_oortFiltration_iff, funext_iff],
    by ext v; simp only [mem_oortFiltration_iff, Fin.val_last, Submodule.mem_top, iff_true]
       intro i hi; omega,
    fun j₁ j₂ hlt ↦ lt_of_le_of_ne (fun v hv i hi ↦ hv i (le_trans hlt.le hi)) fun heq ↦ ?_,
    finrank_oortFiltration k m n,
    fun j ↦ ⟨⟨j.val - n, by omega⟩, oortFiltration_map_frob σ m n j⟩,
    fun j ↦ ⟨⟨min (m + n) (m + j.val), by omega⟩, oortFiltration_comap_verschiebung σ m n j⟩⟩
  have h1 : (Pi.single ⟨j₁.val, by omega⟩ 1 : Fin (m + n) → k) ∈ oortFiltration k m n j₁ :=
    heq ▸ fun i hi ↦ Pi.single_eq_of_ne (fun h ↦ by cases h; exact absurd hi (not_le.mpr hlt)) _
  simpa using h1 ⟨j₁.val, by omega⟩ le_rfl

/-- Oort's elementary module `M_{m, n}` is an exact mod-`p` Dieudonné pair for all `m, n : ℕ`. -/
instance instIsModPDieudonnePairOort : IsModPDieudonnePair (oortF σ m n) (oortV σ m n) where
  ker_frob_eq_range_verschiebung := by
    rw [oortFiltration_ker_frob]; ext v; simp only [LinearMap.mem_range, mem_oortFiltration_iff]
    refine ⟨fun hv ↦ ?_, fun ⟨u, hu⟩ i hi ↦ by rw [← hu, oortV_apply, dite_eq_right (by omega)]⟩
    refine ⟨fun j ↦ if h : m ≤ j.val then σ (v ⟨j.val - m, by omega⟩) else 0, ?_⟩
    ext i; rw [oortV_apply]; by_cases hi : i.val < n
    · simp [hi, show m ≤ i.val + m by omega]
    · rw [dite_eq_right hi]; exact (hv i (by omega)).symm
  ker_verschiebung_eq_range_frob := by
    have hfin := isFinalFiltration_oortFiltration σ m n
    have hker := hfin.1 ▸ oortFiltration_comap_verschiebung σ m n 0
    have hrng := Submodule.map_top (oortF σ m n) ▸ hfin.2.1 ▸
      oortFiltration_map_frob σ m n (Fin.last (m + n))
    exact hker.trans ((congrArg (oortFiltration k m n) (Fin.ext (by simp))).trans hrng.symm)
end OortOps
section OortWordDim
variable (m n : ℕ)
/-- Dimension tracker for words in `{F, V⁻¹}` (`true` = `F`, `false` = `V⁻¹`) on `M_{m, n}`. -/
@[expose] def oortWordDim : List Bool → ℕ
  | [] => m + n
  | true :: ws => oortWordDim ws - n
  | false :: ws => min (m + n) (m + oortWordDim ws)

/-- Base case of `PaperLib.DieudonneModule.oortWordDim`. -/
@[simp, grind =] theorem oortWordDim_nil : oortWordDim m n [] = m + n := rfl

/-- Frobenius (`true`) step of `PaperLib.DieudonneModule.oortWordDim`. -/
@[simp, grind =] theorem oortWordDim_cons_true (ws : List Bool) :
    oortWordDim m n (true :: ws) = oortWordDim m n ws - n := rfl

/-- Inverse Verschiebung (`false`) step of `PaperLib.DieudonneModule.oortWordDim`. -/
@[simp, grind =] theorem oortWordDim_cons_false (ws : List Bool) :
    oortWordDim m n (false :: ws) = min (m + n) (m + oortWordDim m n ws) := rfl

/-- Every word dimension on `M_{m, n}` is bounded above by `m + n`. -/
theorem oortWordDim_le (w : List Bool) : oortWordDim m n w ≤ m + n := by
  induction w with
  | nil => exact le_rfl
  | cons b _ ih => cases b <;> first | exact (Nat.sub_le _ _).trans ih | exact min_le_left _ _
end OortWordDim
section OortWordSubmodule
variable {σ : k ≃+* k} {M : Type*} [AddCommGroup M] [Module k M]
  (F : M →ₛₗ[σ.toRingHom] M) (V : M →ₛₗ[σ.symm.toRingHom] M)
/-- Word submodule obtained by applying `w : List Bool` (`true` = `F`, `false` = `V⁻¹`) to `⊤`. -/
@[expose] def oortWordSubmodule : List Bool → Submodule k M
  | [] => ⊤
  | true :: ws => Submodule.map F (oortWordSubmodule ws)
  | false :: ws => Submodule.comap V (oortWordSubmodule ws)

/-- Base case of `PaperLib.DieudonneModule.oortWordSubmodule`. -/
@[simp, grind =] theorem oortWordSubmodule_nil : oortWordSubmodule F V [] = ⊤ := rfl

/-- Frobenius (`true`) step of `PaperLib.DieudonneModule.oortWordSubmodule`. -/
@[simp, grind =] theorem oortWordSubmodule_cons_true (ws : List Bool) :
    oortWordSubmodule F V (true :: ws) = Submodule.map F (oortWordSubmodule F V ws) := rfl

/-- Inverse Verschiebung (`false`) step of `PaperLib.DieudonneModule.oortWordSubmodule`. -/
@[simp, grind =] theorem oortWordSubmodule_cons_false (ws : List Bool) :
    oortWordSubmodule F V (false :: ws) = Submodule.comap V (oortWordSubmodule F V ws) := rfl
end OortWordSubmodule
/-- On `M_{m, n}`, every `{F, V⁻¹}`-word submodule equals the filtration step `oortWordDim`. -/
theorem oortWordSubmodule_oortModule (σ : k ≃+* k) (m n : ℕ) (w : List Bool) :
    oortWordSubmodule (oortF σ m n) (oortV σ m n) w =
      oortFiltration k m n ⟨oortWordDim m n w, Nat.lt_succ_of_le (oortWordDim_le m n w)⟩ := by
  induction w with
  | nil => exact (isFinalFiltration_oortFiltration σ m n).2.1.symm
  | cons b ws ih => cases b <;>
      first | (rw [oortWordSubmodule_cons_true, ih, oortFiltration_map_frob]; rfl)
            | (rw [oortWordSubmodule_cons_false, ih, oortFiltration_comap_verschiebung]; rfl)
end OortElementary

/-! ### 4. Integer-matrix semilinear operators and Zink's slope-`1/2` periodicity criterion -/

section SemilinearIteration
variable {R : Type*} [CommRing R] (τ : R →+* R)
/-- The `n`-th composition iterate of a ring endomorphism `τ : R →+* R`. -/
@[expose] def ringHomIterate : ℕ → (R →+* R)
  | 0 => RingHom.id R
  | n + 1 => τ.comp (ringHomIterate n)

/-- Evaluation of `PaperLib.DieudonneModule.ringHomIterate` matches `Function.iterate`. -/
@[simp, grind =] theorem ringHomIterate_apply (n : ℕ) (r : R) :
    ringHomIterate τ n r = (⇑τ)^[n] r := by
  induction n <;> simp_all [ringHomIterate, Function.iterate_succ_apply']

/-- Composition triple witnessing `τ ∘ ringHomIterate τ n = ringHomIterate τ (n + 1)`. -/
instance instRingHomCompTripleRingHomIterate (n : ℕ) :
    RingHomCompTriple (ringHomIterate τ n) τ (ringHomIterate τ (n + 1)) := ⟨rfl⟩

/-- Surjectivity of a ring endomorphism is preserved by `ringHomIterate`. -/
instance instRingHomSurjectiveRingHomIterate [hτ : RingHomSurjective τ] (n : ℕ) :
    RingHomSurjective (ringHomIterate τ n) :=
  ⟨by induction n with | zero => exact Function.surjective_id
                       | succ _ ih => exact hτ.is_surjective.comp ih⟩

/-- The `n`-th iterate of a `τ`-semilinear endomorphism `f`. -/
@[expose] def semilinearIterate {τ : R →+* R} {M : Type*} [AddCommGroup M] [Module R M]
    (f : M →ₛₗ[τ] M) : (n : ℕ) → M →ₛₗ[ringHomIterate τ n] M
  | 0 => LinearMap.id
  | n + 1 => f.comp (semilinearIterate f n)

/-- Pointwise evaluation of `PaperLib.DieudonneModule.semilinearIterate` matches
`Function.iterate`. -/
@[simp, grind =] theorem semilinearIterate_apply {τ : R →+* R} {M : Type*} [AddCommGroup M]
    [Module R M] (f : M →ₛₗ[τ] M) (n : ℕ) (x : M) : semilinearIterate f n x = (⇑f)^[n] x := by
  induction n <;> first | rfl | simp_all [semilinearIterate, Function.iterate_succ_apply']
end SemilinearIteration

section MatrixSemilinear
variable {R : Type*} [CommRing R] {d : ℕ}
/-- The `τ`-semilinear operator on `Fin d → R` associated to `A`, sending `v ↦ A *ᵥ (τ ∘ v)`. -/
@[expose] def matrixSemilinearMap (τ : R →+* R) (A : Matrix (Fin d) (Fin d) R) :
    (Fin d → R) →ₛₗ[τ] (Fin d → R) where
  toFun v := A.mulVec (fun i ↦ τ (v i))
  map_add' _ _ := by ext i; simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by ext i; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]

/-- Evaluation of `PaperLib.DieudonneModule.matrixSemilinearMap` on a vector `v`. -/
@[simp, grind =] theorem matrixSemilinearMap_apply (τ : R →+* R) (A : Matrix (Fin d) (Fin d) R)
    (v : Fin d → R) : matrixSemilinearMap τ A v = A.mulVec (fun i ↦ τ (v i)) := rfl

private lemma map_mulVec_int (τ : R →+* R) (B : Matrix (Fin d) (Fin d) ℤ) (w : Fin d → R) :
    (fun i ↦ τ (((B.map (Int.castRingHom R)).mulVec w) i)) =
      (B.map (Int.castRingHom R)).mulVec (fun j ↦ τ (w j)) := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, map_intCast,
    Int.coe_castRingHom]

private lemma map_smul_one_mulVec (p : ℤ) (v : Fin d → R) :
    ((p • (1 : Matrix (Fin d) (Fin d) ℤ)).map (Int.castRingHom R)).mulVec v = (p : R) • v := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Int.coe_castRingHom, Pi.smul_apply,
    apply_ite (Int.cast : ℤ → R), Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Composition of integer-matrix semilinear operators multiplies matrices and composes `τ`. -/
theorem matrixSemilinearMap_int_comp (τ₁ τ₂ : R →+* R) (A B : Matrix (Fin d) (Fin d) ℤ)
    (v : Fin d → R) :
    matrixSemilinearMap τ₁ (A.map (Int.castRingHom R))
        (matrixSemilinearMap τ₂ (B.map (Int.castRingHom R)) v) =
      matrixSemilinearMap (τ₁.comp τ₂) ((A * B).map (Int.castRingHom R)) v := by
  simp only [matrixSemilinearMap_apply, map_mulVec_int, Matrix.mulVec_mulVec,
    ← Matrix.map_mul, RingHom.comp_apply]

/-- Iterating an integer-matrix semilinear operator raises `A` to `n` and iterates `τ`. -/
theorem matrixSemilinearMap_int_iterate (τ : R →+* R) (A : Matrix (Fin d) (Fin d) ℤ)
    (n : ℕ) (v : Fin d → R) :
    (⇑(matrixSemilinearMap τ (A.map (Int.castRingHom R))))^[n] v =
      matrixSemilinearMap (ringHomIterate τ n) ((A ^ n).map (Int.castRingHom R)) v := by
  induction n with
  | zero =>
    rw [Function.iterate_zero, id_eq, ringHomIterate, pow_zero, matrixSemilinearMap_apply,
      Matrix.map_one _ (map_zero _) (map_one _)]; simp [Matrix.one_mulVec]
  | succ _ ih =>
    rw [Function.iterate_succ_apply', ih, matrixSemilinearMap_int_comp, ← pow_succ', ringHomIterate]

/-- Two integer matrices with `A_F * A_V = p • 1` and `A_V * A_F = p • 1` induce an `(F, V)`-pair
at `(p : R)` on `Fin d → R`. -/
theorem isFrobVerschiebungPair_matrixSemilinearMap_int (σ : R ≃+* R) (p : ℤ)
    {A_F A_V : Matrix (Fin d) (Fin d) ℤ} (hFV : A_F * A_V = p • 1) (hVF : A_V * A_F = p • 1) :
    IsFrobVerschiebungPair (p : R)
      (matrixSemilinearMap σ.toRingHom (A_F.map (Int.castRingHom R)))
      (matrixSemilinearMap σ.symm.toRingHom (A_V.map (Int.castRingHom R))) :=
  ⟨map_intCast σ p,
   fun v ↦ by rw [matrixSemilinearMap_int_comp, hFV, matrixSemilinearMap_apply,
     show (fun i ↦ (σ.toRingHom.comp σ.symm.toRingHom) (v i)) = v from
       funext fun i ↦ σ.apply_symm_apply (v i), map_smul_one_mulVec],
   fun v ↦ by rw [matrixSemilinearMap_int_comp, hVF, matrixSemilinearMap_apply,
     show (fun i ↦ (σ.symm.toRingHom.comp σ.toRingHom) (v i)) = v from
       funext fun i ↦ σ.symm_apply_apply (v i), map_smul_one_mulVec]⟩
end MatrixSemilinear
end PaperLib.DieudonneModule

namespace PaperLib.Matrix
/-- Any skew-symmetric matrix with zero diagonal over a commutative ring `R` (including char `2`)
defines an alternating bilinear form `Matrix.toBilin' B`. -/
theorem isAlt_toBilin'_of_transpose_eq_neg {R : Type*} [CommRing R] {d : ℕ}
    {B : _root_.Matrix (Fin d) (Fin d) R} (hskew : Bᵀ = -B) (hdiag : ∀ i, B i i = 0) :
    (_root_.Matrix.toBilin' B).IsAlt := by
  intro v; rw [_root_.Matrix.toBilin'_apply, ← Finset.sum_product', Finset.univ_product_univ]
  have hji : ∀ i j : Fin d, B j i = -B i j := fun i j ↦ by
    simpa [_root_.Matrix.transpose_apply, _root_.Matrix.neg_apply] using
      congrFun (congrFun hskew i) j
  let f : Fin d × Fin d → R := fun p ↦ v p.1 * B p.1 p.2 * v p.2
  let S := Finset.univ.filter (fun p : Fin d × Fin d ↦ ¬ p.1 = p.2)
  change ∑ p ∈ Finset.univ, f p = 0
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin d × Fin d ↦ p.1 = p.2),
    Finset.sum_eq_zero fun p hp ↦ by simp [f, (Finset.mem_filter.mp hp).2, hdiag], zero_add,
    ← Finset.sum_filter_add_sum_filter_not S (fun p ↦ p.1 < p.2),
    show ∑ p ∈ S.filter (fun p ↦ ¬ p.1 < p.2), f p = -(∑ p ∈ S.filter (fun p ↦ p.1 < p.2), f p) by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
        (fun p hp ↦ by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
                       exact ⟨Ne.symm hp.1, lt_of_le_of_ne (le_of_not_gt hp.2) (Ne.symm hp.1)⟩)
        (fun _ _ _ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp ↦ ⟨(p.2, p.1), by simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
                                      at hp ⊢; exact ⟨Ne.symm hp.1, not_lt_of_gt hp.2⟩, rfl⟩)
        (fun p _ ↦ by dsimp only [f]; rw [hji p.2 p.1]; ring), add_neg_cancel]
end PaperLib.Matrix

namespace PaperLib.DieudonneModule
section MatrixPolarizationAndZink
variable {R : Type*} [CommRing R] {d : ℕ}
/-- An integer skew-symmetric matrix `B` (`Bᵀ = -B`) with `A_Fᵀ * B = B * A_V` induces a PEL
alternating polarization pairing `Matrix.toBilin' (B.map Int.cast)` on `Fin d → R`. -/
theorem isPelPolarizationPairing_matrixSemilinearMap_int (σ : R ≃+* R)
    {A_F A_V B : Matrix (Fin d) (Fin d) ℤ} (hB : Bᵀ = -B) (hadj : A_Fᵀ * B = B * A_V) :
    IsPelPolarizationPairing
      (matrixSemilinearMap σ.toRingHom (A_F.map (Int.castRingHom R)))
      (matrixSemilinearMap σ.symm.toRingHom (A_V.map (Int.castRingHom R)))
      (Matrix.toBilin' (B.map (Int.castRingHom R))) where
  isAlt := PaperLib.Matrix.isAlt_toBilin'_of_transpose_eq_neg
    (by rw [← Matrix.transpose_map, hB, Matrix.map_neg _ (map_neg _)]) fun i ↦ by
      have h := congrFun (congrFun hB i) i
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; simp [show B i i = 0 by omega]
  frob_adj x y := by
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', matrixSemilinearMap_apply,
      matrixSemilinearMap_apply]
    calc ((A_F.map (Int.castRingHom R)).mulVec (fun i ↦ σ (x i))) ⬝ᵥ
            ((B.map (Int.castRingHom R)).mulVec y)
        = (fun i ↦ σ (x i)) ⬝ᵥ (((A_Fᵀ * B).map (Int.castRingHom R)).mulVec y) := by
          rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            ← Matrix.transpose_map, ← Matrix.map_mul]
      _ = (fun i ↦ σ (x i)) ⬝ᵥ (((B * A_V).map (Int.castRingHom R)).mulVec y) := by rw [hadj]
      _ = _ := by
          rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
          simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Int.coe_castRingHom,
            map_sum, map_mul, map_intCast]
          refine Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Finset.sum_congr rfl fun j _ ↦
            congrArg _ (σ.apply_symm_apply (y j)).symm)

private lemma pow_smul_cancel_of_torsion_free {M : Type*} [AddCommGroup M] [Module R M]
    {p : R} (hp_tors : ∀ x : M, p • x = 0 → x = 0) (k : ℕ) {x y : M}
    (h : p ^ k • x = p ^ k • y) : x = y := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    exact ih <| sub_eq_zero.mp <| hp_tors _ <| by
      rw [smul_sub, show p • (p ^ k • x) = p • (p ^ k • y) by
        simpa [pow_succ', mul_smul] using h, sub_self]

/-- **Zink slope-`1/2` iterate formula:** `V^[2 * r] x = u • (p ^ r • x)` implies
`V^[2 * r * m] x = (u ^ m) • (p ^ (r * m) • x)` for every `m : ℕ`. -/
theorem zink_slope_half_iterate {τ : R →+* R} {M : Type*} [AddCommGroup M] [Module R M]
    (p : R) (V : M →ₛₗ[τ] M) (r : ℕ) (u : Rˣ)
    (hV : ∀ x : M, (⇑V)^[2 * r] x = (u : R) • (p ^ r • x)) (m : ℕ) (x : M) :
    (⇑V)^[2 * r * m] x = ((u ^ m : Rˣ) : R) • (p ^ (r * m) • x) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    rw [show 2 * r * (m + 1) = 2 * r * m + 2 * r by ring, Function.iterate_add_apply, ih, hV x,
      smul_smul, smul_smul, smul_smul, smul_smul]; congr 1
    simp only [Units.val_pow_eq_pow_val, pow_succ, Units.val_mul,
      show r * (m + 1) = r * m + r by ring, pow_add]; ring

/-- **Zink slope-`1/2` periodicity criterion:** for surjective `τ` and `τ`-semilinear `V`,
`∀ x, V^[2 * r] x = u • (p ^ r • x)` implies `V^[2 * r * m](⊤) = pSubmodule (p ^ (r * m)) M`. -/
theorem zink_slope_half_map_top {τ : R →+* R} [RingHomSurjective τ] {M : Type*}
    [AddCommGroup M] [Module R M] (p : R) (V : M →ₛₗ[τ] M) (r : ℕ) (u : Rˣ)
    (hV : ∀ x : M, (⇑V)^[2 * r] x = (u : R) • (p ^ r • x)) (m : ℕ) :
    Submodule.map (semilinearIterate V (2 * r * m)) (⊤ : Submodule R M) =
      pSubmodule (p ^ (r * m)) M := by
  ext y; simp only [Submodule.mem_map, Submodule.mem_top, true_and, semilinearIterate_apply,
    mem_pSubmodule_iff]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨((u ^ m : Rˣ) : R) • x, by
      rw [← hx, zink_slope_half_iterate p V r u hV m x, smul_comm]⟩,
    fun ⟨z, hz⟩ ↦ ⟨(((u ^ m)⁻¹ : Rˣ) : R) • z, by
      rw [zink_slope_half_iterate p V r u hV m, smul_comm (p ^ (r * m)), smul_smul,
        ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul, hz]⟩⟩

/-- **Zink slope-`1/2` Frobenius periodicity:** on a `p`-torsion-free `(F, V)`-pair, `V`-periodicity
forces matching `F`-periodicity `F^[2 * r * m](⊤) = pSubmodule (p ^ (r * m)) M`. -/
theorem zink_slope_half_frob_map_top {σ : R ≃+* R} {M : Type*} [AddCommGroup M] [Module R M]
    (p : R) (F : M →ₛₗ[σ.toRingHom] M) (V : M →ₛₗ[σ.symm.toRingHom] M)
    [hFV : IsFrobVerschiebungPair p F V] (hp_tors : ∀ x : M, p • x = 0 → x = 0)
    (r : ℕ) (u : Rˣ) (hV : ∀ x : M, (⇑V)^[2 * r] x = (u : R) • (p ^ r • x)) (m : ℕ) :
    Submodule.map (semilinearIterate F (2 * r * m)) (⊤ : Submodule R M) =
      pSubmodule (p ^ (r * m)) M := by
  have hiter_p : ∀ k : ℕ, ringHomIterate σ.toRingHom k p = p := fun k ↦
    (ringHomIterate_apply _ k p).trans (Function.iterate_fixed hFV.1 k)
  have hFV_iter : ∀ n : ℕ, ∀ x : M, (⇑F)^[n] ((⇑V)^[n] x) = p ^ n • x := fun n ↦ by
    induction n with
    | zero => intro _; simp
    | succ _ ih => intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        hFV.frob_verschiebung, ← semilinearIterate_apply, map_smulₛₗ, hiter_p,
        semilinearIterate_apply, ih, pow_succ', mul_smul]
  let uF : Rˣ := (Units.map (ringHomIterate σ.toRingHom (2 * r)).toMonoidHom u)⁻¹
  refine zink_slope_half_map_top p F r uF (fun x ↦ ?_) m
  have h1 := hFV_iter (2 * r) x
  rw [hV x, ← semilinearIterate_apply, map_smulₛₗ, map_smulₛₗ, map_pow, hiter_p,
    semilinearIterate_apply, smul_comm _ (p ^ r)] at h1
  have h2 : ringHomIterate σ.toRingHom (2 * r) (u : R) • (⇑F)^[2 * r] x = p ^ r • x :=
    pow_smul_cancel_of_torsion_free hp_tors r
      (by rw [h1, ← mul_smul, ← pow_add, show r + r = 2 * r by omega])
  rw [← one_smul R ((⇑F)^[2 * r] x), ← show (uF : R) * ringHomIterate σ.toRingHom (2 * r) (u : R) =
    1 from congrArg Units.val (inv_mul_cancel _), mul_smul, h2]

/-- Coordinate divisibility characterization for Zink slope-`1/2` periodicity on `Fin d → R`. -/
theorem zink_slope_half_mem_map_top_fin_iff {τ : R →+* R} [RingHomSurjective τ] (p : R)
    (V : (Fin d → R) →ₛₗ[τ] (Fin d → R)) (r : ℕ) (u : Rˣ)
    (hV : ∀ x, (⇑V)^[2 * r] x = (u : R) • (p ^ r • x)) (m : ℕ) (y : Fin d → R) :
    y ∈ Submodule.map (semilinearIterate V (2 * r * m)) (⊤ : Submodule R (Fin d → R)) ↔
      ∀ i : Fin d, p ^ (r * m) ∣ y i := by
  rw [zink_slope_half_map_top p V r u hV m, mem_pSubmodule_iff]
  refine ⟨fun ⟨z, hz⟩ i ↦ ⟨z i, by rw [← hz]; rfl⟩, fun hdvd ↦ ?_⟩
  choose z hz using hdvd; exact ⟨z, funext fun i ↦ (hz i).symm⟩

/-- On a free rank-`d` module (`d ≥ 1`) over a `p`-torsion-free ring in which `p` is not a unit,
`pSubmodule (p ^ a) (Fin d → R) ≤ pSubmodule (p ^ b) (Fin d → R) ↔ b ≤ a`. -/
theorem pSubmodule_pow_le_iff_fin {p : R} (hp_tors : ∀ a : R, p * a = 0 → a = 0)
    (hp_unit : ¬ IsUnit p) (hd : 1 ≤ d) (a b : ℕ) :
    pSubmodule (p ^ a) (Fin d → R) ≤ pSubmodule (p ^ b) (Fin d → R) ↔ b ≤ a := by
  refine ⟨fun hle ↦ ?_, fun hba y hy ↦ ?_⟩
  · by_contra hlt; have hab : a < b := Nat.lt_of_not_ge hlt
    let i₀ : Fin d := ⟨0, by omega⟩
    obtain ⟨z, hz⟩ := (mem_pSubmodule_iff (p := p ^ b)).mp <|
      hle ((mem_pSubmodule_iff (p := p ^ a)).mpr ⟨Pi.single i₀ (1 : R), rfl⟩)
    have h0 : p ^ b * z i₀ = p ^ a := by simpa [Pi.smul_apply, smul_eq_mul] using congrFun hz i₀
    rw [show b = a + (b - a) by omega, pow_add, mul_assoc] at h0
    have h1 : p ^ (b - a) * z i₀ = 1 := pow_smul_cancel_of_torsion_free
      (M := R) (p := p) hp_tors a (by simpa [smul_eq_mul] using h0)
    rw [← Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt hab), pow_succ', mul_assoc] at h1
    exact hp_unit (.of_mul_eq_one _ h1)
  · obtain ⟨z, rfl⟩ := (mem_pSubmodule_iff (p := p ^ a)).mp hy
    exact (mem_pSubmodule_iff (p := p ^ b)).mpr
      ⟨(p ^ (a - b)) • z, by rw [smul_smul, ← pow_add, Nat.add_sub_of_le hba]⟩

/-- Exact Zink divisibility equivalence on `Fin d → R` (`d ≥ 1`):
`V^{2rm}(⊤) ≤ pSubmodule (p ^ k) (Fin d → R) ↔ k ≤ r * m`. -/
theorem zink_slope_half_le_pSubmodule_iff {τ : R →+* R} [RingHomSurjective τ] {p : R}
    (hp_tors : ∀ a : R, p * a = 0 → a = 0) (hp_unit : ¬ IsUnit p) (hd : 1 ≤ d)
    (V : (Fin d → R) →ₛₗ[τ] (Fin d → R)) (r : ℕ) (u : Rˣ)
    (hV : ∀ x, (⇑V)^[2 * r] x = (u : R) • (p ^ r • x)) (m k : ℕ) :
    Submodule.map (semilinearIterate V (2 * r * m)) (⊤ : Submodule R (Fin d → R)) ≤
      pSubmodule (p ^ k) (Fin d → R) ↔ k ≤ r * m := by
  rw [zink_slope_half_map_top p V r u hV m]
  exact pSubmodule_pow_le_iff_fin hp_tors hp_unit hd (r * m) k

/-- Strict descent of the Zink slope-`1/2` lattice filtration on `Fin d → R` (`d ≥ 1`, `r ≥ 1`)
whenever `R` is `p`-torsion-free and `p` is not a unit. -/
theorem zink_slope_half_strictAnti_fin {τ : R →+* R} [RingHomSurjective τ] {p : R}
    (hp_tors : ∀ a : R, p * a = 0 → a = 0) (hp_unit : ¬ IsUnit p) (hd : 1 ≤ d)
    (V : (Fin d → R) →ₛₗ[τ] (Fin d → R)) {r : ℕ} (hr : 1 ≤ r) (u : Rˣ)
    (hV : ∀ x, (⇑V)^[2 * r] x = (u : R) • (p ^ r • x)) :
    StrictAnti (fun m : ℕ ↦
      Submodule.map (semilinearIterate V (2 * r * m)) (⊤ : Submodule R (Fin d → R))) := by
  intro m₁ m₂ hlt
  have hle : Submodule.map (semilinearIterate V (2 * r * m₂)) (⊤ : Submodule R (Fin d → R)) ≤
      Submodule.map (semilinearIterate V (2 * r * m₁)) (⊤ : Submodule R (Fin d → R)) := by
    rw [zink_slope_half_map_top p V r u hV m₁,
      zink_slope_half_le_pSubmodule_iff hp_tors hp_unit hd V r u hV m₂ (r * m₁)]
    exact Nat.mul_le_mul_left r hlt.le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  dsimp only at heq
  have hle' : Submodule.map (semilinearIterate V (2 * r * m₁)) (⊤ : Submodule R (Fin d → R)) ≤
      pSubmodule (p ^ (r * m₂)) (Fin d → R) := by
    rw [← heq, zink_slope_half_map_top p V r u hV m₂]
  have h := (zink_slope_half_le_pSubmodule_iff hp_tors hp_unit hd V r u hV m₁ (r * m₂)).mp hle'
  exact absurd (Nat.mul_lt_mul_of_pos_left hlt (by omega)) (not_lt.mpr h)
end MatrixPolarizationAndZink

/-! ### 5. Concrete `[Nontrivial]` positive and negative witnesses -/

section Witnesses
/-- Positive witness for `IsModPDieudonnePair`: Oort's module `M_{1, 1}` on `Fin 2 → ℚ`. -/
theorem exists_isModPDieudonnePair_rat :
    ∃ (F : (Fin 2 → ℚ) →ₛₗ[(RingEquiv.refl ℚ).toRingHom] (Fin 2 → ℚ))
      (V : (Fin 2 → ℚ) →ₛₗ[(RingEquiv.refl ℚ).symm.toRingHom] (Fin 2 → ℚ)),
      IsModPDieudonnePair F V :=
  ⟨oortF (RingEquiv.refl ℚ) 1 1, oortV (RingEquiv.refl ℚ) 1 1,
    instIsModPDieudonnePairOort (RingEquiv.refl ℚ) 1 1⟩

/-- Negative witness for `IsModPDieudonnePair`: `(0, 0)` on `Fin 1 → ℚ` fails `ker F = im V`. -/
theorem exists_not_isModPDieudonnePair_rat :
    ∃ (F : (Fin 1 → ℚ) →ₛₗ[(RingEquiv.refl ℚ).toRingHom] (Fin 1 → ℚ))
      (V : (Fin 1 → ℚ) →ₛₗ[(RingEquiv.refl ℚ).symm.toRingHom] (Fin 1 → ℚ)),
      ¬ IsModPDieudonnePair F V :=
  ⟨0, 0, fun h ↦ one_ne_zero (congrFun ((Submodule.mem_bot ℚ).mp
    (show (fun _ : Fin 1 ↦ (1 : ℚ)) ∈ (⊥ : Submodule ℚ (Fin 1 → ℚ)) from
      (LinearMap.ker_zero.symm.trans (h.1.trans LinearMap.range_zero)) ▸ Submodule.mem_top)) 0)⟩

private def oortComplPiece : Submodule ℚ (Fin 2 → ℚ) := LinearMap.ker (LinearMap.proj (0 : Fin 2))

private lemma isCompl_oortPieces : IsCompl (oortFiltration ℚ 1 1 ⟨1, by omega⟩) oortComplPiece :=
  ⟨by rw [disjoint_iff, Submodule.eq_bot_iff]; intro v ⟨h1, h2⟩
      exact funext fun i ↦ by fin_cases i <;> first | exact h2 | exact h1 1 le_rfl,
   by rw [codisjoint_iff, Submodule.eq_top_iff']; intro v
      refine Submodule.mem_sup.mpr ⟨Pi.single 0 (v 0), fun i hi ↦ by fin_cases i <;> simp at hi ⊢,
        Pi.single 1 (v 1), by simp [oortComplPiece], funext fun i ↦ by fin_cases i <;> simp⟩⟩

/-- Positive witness for `IsUnitaryModPDieudonne`: signature `(1, 1)` on `(Fin 2 → ℚ)²`. -/
theorem exists_isUnitaryModPDieudonne_rat :
    ∃ (M₁ M₂ : Submodule ℚ ((Fin 2 → ℚ) × (Fin 2 → ℚ)))
      (F : ((Fin 2 → ℚ) × (Fin 2 → ℚ)) →ₛₗ[(RingEquiv.refl ℚ).toRingHom] _)
      (V : ((Fin 2 → ℚ) × (Fin 2 → ℚ)) →ₛₗ[(RingEquiv.refl ℚ).symm.toRingHom] _),
      IsUnitaryModPDieudonne 1 1 M₁ M₂ F V := by
  let M₁ : Submodule ℚ (Fin 2 → ℚ) := oortFiltration ℚ 1 1 ⟨1, by omega⟩
  have hdim2 : Module.finrank ℚ oortComplPiece = 1 :=
    (LinearEquiv.finrank_eq
      { toFun := fun v : oortComplPiece ↦ v.1 1,
        invFun := fun y ↦ ⟨Pi.single 1 y, by simp [oortComplPiece]⟩,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun v ↦ Subtype.ext <| funext fun i ↦ by
          fin_cases i <;> first | exact v.2.symm | simp,
        right_inv := fun _ ↦ by simp }).trans (Module.finrank_self ℚ)
  have h01 : IsUnitaryModPDieudonne 0 1 M₁ oortComplPiece
      (oortF (RingEquiv.refl ℚ) 1 1) (oortV (RingEquiv.refl ℚ) 1 1) :=
    ⟨instIsModPDieudonnePairOort (RingEquiv.refl ℚ) 1 1,
     ⟨isCompl_oortPieces, by rintro _ ⟨v, hv, rfl⟩; exact hv 1 le_rfl,
      by rintro _ ⟨_, _, rfl⟩ i hi; dsimp at hi; rw [oortF_apply, dite_eq_right (by omega)],
      by rintro _ ⟨v, hv, rfl⟩; exact hv 1 le_rfl,
      by rintro _ ⟨_, _, rfl⟩ i hi; dsimp at hi; rw [oortV_apply, dite_eq_right (by omega)]⟩,
     finrank_oortFiltration ℚ 1 1 ⟨1, by omega⟩, hdim2,
     by rw [oortFiltration_ker_frob, inf_idem]; exact finrank_oortFiltration ℚ 1 1 ⟨1, by omega⟩,
     by rw [oortFiltration_ker_frob, isCompl_oortPieces.symm.disjoint.eq_bot, finrank_bot]⟩
  exact ⟨_, _, _, _, h01.prod h01.swap⟩

/-- Negative witness for `IsZ2GradedDieudonnePair`: identity on `Fin 2 → ℚ` fails grading swap. -/
theorem exists_not_isZ2GradedDieudonnePair_rat :
    ∃ (M₁ M₂ : Submodule ℚ (Fin 2 → ℚ))
      (F : (Fin 2 → ℚ) →ₛₗ[(RingEquiv.refl ℚ).toRingHom] (Fin 2 → ℚ))
      (V : (Fin 2 → ℚ) →ₛₗ[(RingEquiv.refl ℚ).symm.toRingHom] (Fin 2 → ℚ)),
      IsCompl M₁ M₂ ∧ ¬ IsZ2GradedDieudonnePair M₁ M₂ F V :=
  ⟨oortFiltration ℚ 1 1 ⟨1, by omega⟩, oortComplPiece, LinearMap.id, LinearMap.id,
    isCompl_oortPieces, fun h ↦ one_ne_zero (h.map_frob_left
      ⟨Pi.single 0 1, fun i hi ↦ by fin_cases i <;> simp at hi ⊢, rfl⟩)⟩

/-- Active witness for `IsSelfDualFinalFiltration`, `etaFun_symplectic_duality`, and
`isNilpotent_frob_iff_etaFun_one` on `Fin 2 → ℚ`. -/
theorem exists_isSelfDualFinalFiltration_rat :
    ∃ (B : LinearMap.BilinForm ℚ (Fin 2 → ℚ))
      (F : (Fin 2 → ℚ) →ₛₗ[(RingEquiv.refl ℚ).toRingHom] (Fin 2 → ℚ))
      (V : (Fin 2 → ℚ) →ₛₗ[(RingEquiv.refl ℚ).symm.toRingHom] (Fin 2 → ℚ))
      (W : Fin (2 * 1 + 1) → Submodule ℚ (Fin 2 → ℚ)),
      IsModPDieudonnePair F V ∧ IsPelPolarizationPairing F V B ∧ B.Nondegenerate ∧
        IsSelfDualFinalFiltration B F V W ∧ (∃ n : ℕ, ∀ x : Fin 2 → ℚ, (⇑F)^[n] x = 0) := by
  let B : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
    Matrix.toBilin' ((Matrix.of ![![0, 1], ![-1, 0]] : Matrix _ _ ℤ).map (Int.castRingHom ℚ))
  let F := oortF (RingEquiv.refl ℚ) 1 1; let V := -oortV (RingEquiv.refl ℚ) 1 1
  let W : Fin (2 * 1 + 1) → Submodule ℚ (Fin 2 → ℚ) := oortFiltration ℚ 1 1
  have hmod : IsModPDieudonnePair F V :=
    ⟨by rw [(instIsModPDieudonnePairOort (RingEquiv.refl ℚ) 1 1).1]; ext v
        exact ⟨fun ⟨u, hu⟩ ↦ ⟨-u, by change -(oortV _ 1 1 (-u)) = v; rw [map_neg, neg_neg, hu]⟩,
          fun ⟨u, hu⟩ ↦ ⟨-u, by change -(oortV _ 1 1 u) = v at hu; rw [map_neg, hu]⟩⟩,
     by rw [show LinearMap.ker V = LinearMap.ker (oortV (RingEquiv.refl ℚ) 1 1) by
          ext v; exact neg_eq_zero]
        exact (instIsModPDieudonnePairOort (RingEquiv.refl ℚ) 1 1).2⟩
  have hB : ∀ x y : Fin 2 → ℚ, B x y = x 0 * y 1 - x 1 * y 0 := fun x y ↦ by
    simp [B, Matrix.toBilin'_apply, Fin.sum_univ_two]; ring
  have hpol : IsPelPolarizationPairing F V B :=
    ⟨fun x ↦ by rw [hB]; ring, fun x y ↦ by
      rw [hB, hB, show F x 0 = x 1 from rfl, show F x 1 = 0 from rfl,
        show V y 0 = -y 1 from rfl, show V y 1 = 0 from rfl]; simp⟩
  have hnd : B.Nondegenerate :=
    ⟨fun x hx ↦ funext fun i ↦ by fin_cases i <;>
       first | simpa [hB] using hx (Pi.single 1 1) | simpa [hB] using hx (Pi.single 0 1),
     fun y hy ↦ funext fun i ↦ by fin_cases i <;>
       first | simpa [hB] using hy (Pi.single 1 1) | simpa [hB] using hy (Pi.single 0 1)⟩
  have hfin : IsFinalFiltration F V W :=
    let hb := isFinalFiltration_oortFiltration (RingEquiv.refl ℚ) 1 1
    ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, fun i ↦
      let ⟨j, hj⟩ := hb.2.2.2.2.2 i
      ⟨j, by dsimp only [W]; rw [← hj]; ext v; exact Submodule.neg_mem_iff (W i)⟩⟩
  have hsd : IsSelfDualFinalFiltration B F V W := by
    refine ⟨hfin, fun i ↦ ?_⟩; fin_cases i
    · exact hfin.1.symm ▸ hfin.2.1.symm ▸ LinearMap.BilinForm.orthogonal_bot
    · ext y; simp only [LinearMap.BilinForm.mem_orthogonal_iff, W]
      refine ⟨fun hy i hi ↦ ?_, fun hy x hx ↦ by rw [hB, hx 1 le_rfl, hy 1 le_rfl]; ring⟩
      have h := hy (Pi.single 0 1) fun j hj ↦ by fin_cases j <;> simp at hj ⊢
      rw [hB] at h; fin_cases i <;> first | exact absurd hi (by decide) | simpa using h
    · exact hfin.2.1.symm ▸ hfin.1.symm ▸ LinearMap.BilinForm.orthogonal_top_eq_bot hnd
  exact ⟨B, F, V, W, hmod, hpol, hnd, hsd,
    (isNilpotent_frob_iff_etaFun_one (d := 2) (by omega) hfin).mpr (by
      dsimp only [W]; rw [etaFun_def, oortFiltration_ker_frob, inf_idem]
      exact finrank_oortFiltration ℚ 1 1 ⟨1, by omega⟩)⟩

/-- Negative witness for `IsFinalFiltration`: constant `⊥` on `Fin 2 → ℚ` fails. -/
theorem exists_not_isFinalFiltration_rat :
    ∃ W : Fin 3 → Submodule ℚ (Fin 2 → ℚ),
      ¬ IsFinalFiltration (oortF (RingEquiv.refl ℚ) 1 1) (oortV (RingEquiv.refl ℚ) 1 1) W :=
  ⟨fun _ ↦ ⊥, fun h ↦ one_ne_zero (congrFun ((Submodule.mem_bot ℚ).mp
    (show (fun _ : Fin 2 ↦ (1 : ℚ)) ∈ (⊥ : Submodule ℚ (Fin 2 → ℚ)) from
      (show (⊥ : Submodule ℚ (Fin 2 → ℚ)) = ⊤ from h.2.1) ▸ Submodule.mem_top)) 0)⟩

/-- Concrete witness over `ℤ` at `p = 5`: supersingular matrices satisfy the `(F, V)`-pair
criterion, PEL polarization criterion, and Zink slope-`1/2` strict descent on `Fin 2 → ℤ`. -/
private theorem exists_intFive_zink_slope_half_witness :
    ∃ (A_F A_V B : Matrix (Fin 2) (Fin 2) ℤ),
      IsFrobVerschiebungPair (5 : ℤ)
        (matrixSemilinearMap (RingEquiv.refl ℤ).toRingHom (A_F.map (Int.castRingHom ℤ)))
        (matrixSemilinearMap (RingEquiv.refl ℤ).symm.toRingHom (A_V.map (Int.castRingHom ℤ))) ∧
      IsPelPolarizationPairing
        (matrixSemilinearMap (RingEquiv.refl ℤ).toRingHom (A_F.map (Int.castRingHom ℤ)))
        (matrixSemilinearMap (RingEquiv.refl ℤ).symm.toRingHom (A_V.map (Int.castRingHom ℤ)))
        (Matrix.toBilin' (B.map (Int.castRingHom ℤ))) ∧
      StrictAnti (fun m : ℕ ↦ Submodule.map (semilinearIterate
        (matrixSemilinearMap (RingEquiv.refl ℤ).symm.toRingHom (A_V.map (Int.castRingHom ℤ)))
        (2 * 1 * m)) (⊤ : Submodule ℤ (Fin 2 → ℤ))) := by
  let A_F : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, -5], ![1, 0]]
  let A_V : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 5], ![-1, 0]]
  let B : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![-1, 0]]
  let σ := RingEquiv.refl ℤ
  have hVsq : A_V ^ 2 = (-5 : ℤ) • 1 := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [A_V, Matrix.mul_apply]
  exact ⟨A_F, A_V, B,
    isFrobVerschiebungPair_matrixSemilinearMap_int σ 5
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [A_F, A_V])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [A_F, A_V]),
    isPelPolarizationPairing_matrixSemilinearMap_int σ
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [B])
      (by ext i j; fin_cases i <;> fin_cases j <;> simp [A_F, A_V, B, Matrix.mul_apply]),
    zink_slope_half_strictAnti_fin (p := 5) (fun a ha ↦ by omega)
      (fun hu ↦ by rcases Int.isUnit_iff.mp hu with h | h <;> omega) (by omega) _ (r := 1) le_rfl
      (-1 : ℤˣ) fun x ↦ by
        rw [matrixSemilinearMap_int_iterate, show 2 * 1 = 2 by rfl, hVsq,
          matrixSemilinearMap_apply, show (fun i ↦ ringHomIterate σ.symm.toRingHom 2 (x i)) = x
            from funext fun _ ↦ by simp [σ], map_smul_one_mulVec]; ext i; simp⟩
end Witnesses

end PaperLib.DieudonneModule
