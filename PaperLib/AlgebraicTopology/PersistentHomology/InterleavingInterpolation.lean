module

public import PaperLib.AlgebraicTopology.PersistentHomology.TameModuleExt

/-!
# Interleaving Interpolation for One-Parameter Persistence Modules

Given a `v`-interleaving `I : Interleaving M N hv` (`0 ≤ v`) between one-parameter persistence
modules `M, N : ℝ ⥤ ModuleCat.{u} K` over a field `K` and an intermediate parameter `u ∈ [0, v]`,
this module constructs the linear interpolation persistence module
`CategoryTheory.interleavingInterpolation I hu0 huv : ℝ ⥤ ModuleCat.{u} K` (following Chazal,
de Silva, Glisse, and Oudot 2016, Section 4.2):

- `CategoryTheory.interleavingInterpolation`: at scale `r : ℝ`, the image submodule of
  `M(r - u) × N(r + u - v) →ₗ[K] M(r + u) × N(r + v - u)` combining the internal transitions
  with the interleaving shift morphisms `I.φ` and `I.ψ`.
- `CategoryTheory.interleavingInterpolationZeroIso` and
  `CategoryTheory.interleavingInterpolationEndIso`: natural isomorphisms `M ≅ H_0` and
  `N ≅ H_v` at the two endpoints.
- `CategoryTheory.interleavingInterpolationInterleaving`: explicit `(u₂ - u₁)`-interleaving
  between `H_{u₁}` and `H_{u₂}` for `0 ≤ u₁ ≤ u₂ ≤ v`.
- `CategoryTheory.isBoundedBelowPersistenceModule_interleavingInterpolation`,
  `CategoryTheory.isTamePersistenceModule_interleavingInterpolation`, and
  `CategoryTheory.isFiniteTypePersistenceModule_interleavingInterpolation`: preservation of
  bounded-below support, tameness, and finite type across the entire interpolation path `[0, v]`.

## Main declarations

- `CategoryTheory.interleavingInterpolation`
- `CategoryTheory.interleavingInterpolation_obj`
- `CategoryTheory.interleavingInterpolationZeroIso`
- `CategoryTheory.interleavingInterpolationEndIso`
- `CategoryTheory.interleavingInterpolationInterleaving`
- `CategoryTheory.isBoundedBelowPersistenceModule_interleavingInterpolation`
- `CategoryTheory.isTamePersistenceModule_interleavingInterpolation`
- `CategoryTheory.isFiniteTypePersistenceModule_interleavingInterpolation`

## Formalization notes

None.
-/

public section

open CategoryTheory CategoryTheory.Limits PaperLib.CategoryTheory

universe u

namespace CategoryTheory

section InterleavingInterpolation

variable {K : Type u} [Field K]
variable {M N : ℝ ⥤ ModuleCat.{u} K} {v : ℝ} {hv : 0 ≤ v}

private noncomputable def interpMap (I : Interleaving M N hv) {u : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v)
    (r : ℝ) :
    M.obj (r - u) × N.obj (r + u - v) →ₗ[K] M.obj (r + u) × N.obj (r + v - u) where
  toFun z :=
    ((M.map (homOfLE (by linarith))).hom z.1 +
        (M.map (homOfLE (by linarith))).hom ((I.ψ (r + u - v)).hom z.2),
      (N.map (homOfLE (by linarith))).hom ((I.φ (r - u)).hom z.1) +
        (N.map (homOfLE (by linarith))).hom z.2)
  map_add' z₁ z₂ := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> abel
  map_smul' c z := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul, smul_add]

private lemma interpMap_apply (I : Interleaving M N hv) {u : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v)
    (r : ℝ) (m : M.obj (r - u)) (n : N.obj (r + u - v)) :
    interpMap I hu0 huv r (m, n) =
      ((M.map (homOfLE (by linarith))).hom m +
          (M.map (homOfLE (by linarith))).hom ((I.ψ (r + u - v)).hom n),
        (N.map (homOfLE (by linarith))).hom ((I.φ (r - u)).hom m) +
          (N.map (homOfLE (by linarith))).hom n) := rfl

private noncomputable def interpSubmodule (I : Interleaving M N hv) {u : ℝ} (hu0 : 0 ≤ u)
    (huv : u ≤ v) (r : ℝ) : Submodule K (M.obj (r + u) × N.obj (r + v - u)) :=
  LinearMap.range (interpMap I hu0 huv r)

private noncomputable def interpShiftMap (M N : ℝ ⥤ ModuleCat.{u} K) (v u : ℝ) {r r' : ℝ}
    (h : r ≤ r') :
    M.obj (r + u) × N.obj (r + v - u) →ₗ[K] M.obj (r' + u) × N.obj (r' + v - u) where
  toFun z :=
    ((M.map (homOfLE (by linarith))).hom z.1, (N.map (homOfLE (by linarith))).hom z.2)
  map_add' z₁ z₂ := by ext <;> simp [map_add]
  map_smul' c z := by ext <;> simp [map_smul]

private lemma interpShiftMap_id (M N : ℝ ⥤ ModuleCat.{u} K) (v u r : ℝ)
    (z : M.obj (r + u) × N.obj (r + v - u)) :
    interpShiftMap M N v u (le_refl r) z = z := by
  ext <;> simp [interpShiftMap, homOfLE_refl]

private lemma interpShiftMap_comp (M N : ℝ ⥤ ModuleCat.{u} K) (v u : ℝ) {r₁ r₂ r₃ : ℝ}
    (h₁₂ : r₁ ≤ r₂) (h₂₃ : r₂ ≤ r₃) (z : M.obj (r₁ + u) × N.obj (r₁ + v - u)) :
    interpShiftMap M N v u (h₁₂.trans h₂₃) z =
      interpShiftMap M N v u h₂₃ (interpShiftMap M N v u h₁₂ z) := by
  ext <;> simp [interpShiftMap, ← ModuleCat.comp_apply, ← Functor.map_comp]

private lemma map_homOfLE_comp (F : ℝ ⥤ ModuleCat.{u} K) {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c)
    (x : F.obj a) :
    (F.map (homOfLE h2)).hom ((F.map (homOfLE h1)).hom x) =
      (F.map (homOfLE (h1.trans h2))).hom x := by
  rw [← ModuleCat.comp_apply, ← F.map_comp]
  rfl

private lemma map_homOfLE_self (F : ℝ ⥤ ModuleCat.{u} K) {a : ℝ} (h : a ≤ a) (x : F.obj a) :
    (F.map (homOfLE h)).hom x = x := by
  rw [Subsingleton.elim (homOfLE h) (𝟙 a), F.map_id]
  rfl

private lemma nat_psi_comp_map (I : Interleaving M N hv) {a b c d : ℝ} (h1 : a ≤ b)
    (h2 : a + v ≤ c) (h3 : b + v ≤ d) (h4 : c ≤ d) (x : N.obj a) :
    (M.map (homOfLE h4)).hom ((M.map (homOfLE h2)).hom ((I.ψ a).hom x)) =
      (M.map (homOfLE h3)).hom ((I.ψ b).hom ((N.map (homOfLE h1)).hom x)) := by
  have hlhs : (I.ψ a ≫ M.map (homOfLE h2) ≫ M.map (homOfLE h4)).hom x =
      (M.map (homOfLE h4)).hom ((M.map (homOfLE h2)).hom ((I.ψ a).hom x)) := rfl
  have hrhs : (N.map (homOfLE h1) ≫ I.ψ b ≫ M.map (homOfLE h3)).hom x =
      (M.map (homOfLE h3)).hom ((I.ψ b).hom ((N.map (homOfLE h1)).hom x)) := rfl
  rw [← hlhs, ← hrhs, I.naturality_ψ_assoc h1, ← M.map_comp, ← M.map_comp]
  congr 1

private lemma nat_phi_comp_map (I : Interleaving M N hv) {a b c d : ℝ} (h1 : a ≤ b)
    (h2 : a + v ≤ c) (h3 : b + v ≤ d) (h4 : c ≤ d) (x : M.obj a) :
    (N.map (homOfLE h4)).hom ((N.map (homOfLE h2)).hom ((I.φ a).hom x)) =
      (N.map (homOfLE h3)).hom ((I.φ b).hom ((M.map (homOfLE h1)).hom x)) := by
  have hlhs : (I.φ a ≫ N.map (homOfLE h2) ≫ N.map (homOfLE h4)).hom x =
      (N.map (homOfLE h4)).hom ((N.map (homOfLE h2)).hom ((I.φ a).hom x)) := rfl
  have hrhs : (M.map (homOfLE h1) ≫ I.φ b ≫ N.map (homOfLE h3)).hom x =
      (N.map (homOfLE h3)).hom ((I.φ b).hom ((M.map (homOfLE h1)).hom x)) := rfl
  rw [← hlhs, ← hrhs, I.naturality_φ_assoc h1, ← N.map_comp, ← N.map_comp]
  congr 1

private lemma interpShiftMap_interpMap (I : Interleaving M N hv) {u : ℝ} (hu0 : 0 ≤ u)
    (huv : u ≤ v) {r r' : ℝ} (h : r ≤ r') (m : M.obj (r - u)) (n : N.obj (r + u - v)) :
    interpShiftMap M N v u h (interpMap I hu0 huv r (m, n)) =
      interpMap I hu0 huv r'
        ((M.map (homOfLE (by linarith : r - u ≤ r' - u))).hom m,
         (N.map (homOfLE (by linarith : r + u - v ≤ r' + u - v))).hom n) := by
  ext
  · simp only [interpShiftMap, LinearMap.coe_mk, AddHom.coe_mk, interpMap_apply, map_add]
    congr 1
    · rw [map_homOfLE_comp, map_homOfLE_comp]
    · exact nat_psi_comp_map I (by linarith) (by linarith) (by linarith) (by linarith) n
  · simp only [interpShiftMap, LinearMap.coe_mk, AddHom.coe_mk, interpMap_apply, map_add]
    congr 1
    · exact nat_phi_comp_map I (by linarith) (by linarith) (by linarith) (by linarith) m
    · rw [map_homOfLE_comp, map_homOfLE_comp]

private lemma interpShiftMap_mem (I : Interleaving M N hv) {u : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v)
    {r r' : ℝ} (h : r ≤ r') {z : M.obj (r + u) × N.obj (r + v - u)}
    (hz : z ∈ interpSubmodule I hu0 huv r) :
    interpShiftMap M N v u h z ∈ interpSubmodule I hu0 huv r' := by
  rcases hz with ⟨⟨m, n⟩, rfl⟩
  exact ⟨_, (interpShiftMap_interpMap I hu0 huv h m n).symm⟩

/-- Linear interpolation persistence module `H_u : ℝ ⥤ ModuleCat.{u} K` associated to a
`v`-interleaving `I : Interleaving M N hv` (`0 ≤ v`) at parameter `u ∈ [0, v]` (Chazal et al.
2016, Section 4.2). At scale `r`, `H_u(r)` is the image of
`M(r - u) × N(r + u - v) →ₗ[K] M(r + u) × N(r + v - u)`. -/
noncomputable def interleavingInterpolation (I : Interleaving M N hv) {u : ℝ} (hu0 : 0 ≤ u)
    (huv : u ≤ v) : ℝ ⥤ ModuleCat.{u} K where
  obj r := ModuleCat.of K (interpSubmodule I hu0 huv r)
  map f := ModuleCat.ofHom
    { toFun := fun z ↦ ⟨interpShiftMap M N v u f.le z.1, interpShiftMap_mem I hu0 huv f.le z.2⟩
      map_add' := fun z₁ z₂ ↦ Subtype.ext (map_add _ z₁.1 z₂.1)
      map_smul' := fun c z ↦ Subtype.ext (map_smul _ c z.1) }
  map_id r := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro z; apply Subtype.ext
    exact interpShiftMap_id M N v u r z.1
  map_comp {r₁ r₂ r₃} f g := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro z; apply Subtype.ext
    exact interpShiftMap_comp M N v u f.le g.le z.1

/-- Underlying fiber description of `CategoryTheory.interleavingInterpolation`. -/
@[simp]
lemma interleavingInterpolation_obj (I : Interleaving M N hv) {u : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v)
    (r : ℝ) :
    (interleavingInterpolation I hu0 huv).obj r =
      ModuleCat.of K (LinearMap.range
        ({ toFun := fun z : M.obj (r - u) × N.obj (r + u - v) ↦
             ((M.map (homOfLE (by linarith))).hom z.1 +
                (M.map (homOfLE (by linarith))).hom ((I.ψ (r + u - v)).hom z.2),
              (N.map (homOfLE (by linarith))).hom ((I.φ (r - u)).hom z.1) +
                (N.map (homOfLE (by linarith))).hom z.2)
           map_add' := fun z₁ z₂ ↦ by
             ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> abel
           map_smul' := fun c z ↦ by
             ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_smul,
               smul_add] } :
          M.obj (r - u) × N.obj (r + u - v) →ₗ[K] M.obj (r + u) × N.obj (r + v - u))) := by
  unfold interleavingInterpolation interpSubmodule interpMap
  rfl

private lemma psi_comp_map_comp_phi (I : Interleaving M N hv) {a b c : ℝ} (h1 : a + v ≤ b)
    (h2 : b + v ≤ c) (h3 : a ≤ c) (n : N.obj a) :
    (N.map (homOfLE h2)).hom ((I.φ b).hom ((M.map (homOfLE h1)).hom ((I.ψ a).hom n))) =
      (N.map (homOfLE h3)).hom n := by
  have hcomp :
      (I.ψ a ≫ M.map (homOfLE h1) ≫ I.φ b ≫ N.map (homOfLE h2)).hom n =
        (N.map (homOfLE h2)).hom ((I.φ b).hom ((M.map (homOfLE h1)).hom ((I.ψ a).hom n))) := rfl
  rw [← hcomp, I.naturality_φ_assoc h1, ← N.map_comp, I.ψ_φ_assoc, ← N.map_comp]
  congr 1

private lemma phi_comp_map_comp_psi (I : Interleaving M N hv) {a b c : ℝ} (h1 : a + v ≤ b)
    (h2 : b + v ≤ c) (h3 : a ≤ c) (m : M.obj a) :
    (M.map (homOfLE h2)).hom ((I.ψ b).hom ((N.map (homOfLE h1)).hom ((I.φ a).hom m))) =
      (M.map (homOfLE h3)).hom m := by
  have hcomp :
      (I.φ a ≫ N.map (homOfLE h1) ≫ I.ψ b ≫ M.map (homOfLE h2)).hom m =
        (M.map (homOfLE h2)).hom ((I.ψ b).hom ((N.map (homOfLE h1)).hom ((I.φ a).hom m))) := rfl
  rw [← hcomp, I.naturality_ψ_assoc h1, ← M.map_comp, I.φ_ψ_assoc, ← M.map_comp]
  congr 1

/-- Natural isomorphism `M ≅ H_0` at the left endpoint `u = 0` of the interpolation path. -/
noncomputable def interleavingInterpolationZeroIso (I : Interleaving M N hv) :
    M ≅ interleavingInterpolation I le_rfl hv where
  hom :=
    { app := fun r ↦ ModuleCat.ofHom
        { toFun := fun x : M.obj r ↦
            ⟨((M.map (homOfLE (by linarith : r ≤ r + 0))).hom x,
              (N.map (homOfLE (by linarith : r + v ≤ r + v - 0))).hom ((I.φ r).hom x)), by
              refine ⟨((M.map (homOfLE (by linarith : r ≤ r - 0))).hom x, 0), ?_⟩
              ext <;> simp only [interpMap_apply, map_zero, add_zero]
              · rw [map_homOfLE_comp]
              · rw [← nat_phi_comp_map I (by linarith : r ≤ r - 0)
                  (by linarith : r + v ≤ r + v - 0) (by linarith : r - 0 + v ≤ r + v - 0)
                  (le_refl _)]
                rw [map_homOfLE_self]⟩
          map_add' := fun x₁ x₂ ↦ Subtype.ext (by ext <;> simp [map_add])
          map_smul' := fun c x ↦ Subtype.ext (by ext <;> simp [map_smul]) }
      naturality := fun {r r'} f ↦ by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x; apply Subtype.ext
        ext
        · change (M.map (homOfLE (by linarith : r' ≤ r' + 0))).hom ((M.map f).hom x) =
            (M.map (homOfLE (by linarith [f.le] : r + 0 ≤ r' + 0))).hom
              ((M.map (homOfLE (by linarith : r ≤ r + 0))).hom x)
          rw [← ModuleCat.comp_apply, ← M.map_comp, map_homOfLE_comp]; rfl
        · change (N.map (homOfLE (by linarith : r' + v ≤ r' + v - 0))).hom
              ((I.φ r').hom ((M.map f).hom x)) =
            (N.map (homOfLE (by linarith [f.le] : r + v - 0 ≤ r' + v - 0))).hom
              ((N.map (homOfLE (by linarith : r + v ≤ r + v - 0))).hom ((I.φ r).hom x))
          exact (nat_phi_comp_map I f.le (by linarith : r + v ≤ r + v - 0)
            (by linarith : r' + v ≤ r' + v - 0)
            (by linarith [f.le] : r + v - 0 ≤ r' + v - 0) x).symm }
  inv :=
    { app := fun r ↦ ModuleCat.ofHom
        { toFun := fun z ↦ (M.map (homOfLE (by linarith : r + 0 ≤ r))).hom z.1.1
          map_add' := fun _ _ ↦ by simp [map_add]
          map_smul' := fun _ _ ↦ by simp [map_smul] }
      naturality := fun {r r'} f ↦ by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
        change (M.map (homOfLE (by linarith : r' + 0 ≤ r'))).hom
            ((M.map (homOfLE (by linarith [f.le] : r + 0 ≤ r' + 0))).hom z.1.1) =
          (M.map f).hom ((M.map (homOfLE (by linarith : r + 0 ≤ r))).hom z.1.1)
        rw [map_homOfLE_comp, ← ModuleCat.comp_apply, ← M.map_comp]; rfl }
  hom_inv_id := by
    ext r : 2; apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change (M.map (homOfLE (by linarith : r + 0 ≤ r))).hom
        ((M.map (homOfLE (by linarith : r ≤ r + 0))).hom x) = x
    rw [map_homOfLE_comp, map_homOfLE_self]
  inv_hom_id := by
    ext r : 2; apply ModuleCat.hom_ext; apply LinearMap.ext; intro z; apply Subtype.ext
    rcases z with ⟨z, ⟨m, n⟩, rfl⟩
    ext
    · change (M.map (homOfLE (by linarith : r ≤ r + 0))).hom
          ((M.map (homOfLE (by linarith : r + 0 ≤ r))).hom
            (interpMap I le_rfl hv r (m, n)).1) =
          (interpMap I le_rfl hv r (m, n)).1
      rw [map_homOfLE_comp, map_homOfLE_self]
    · change (N.map (homOfLE (by linarith : r + v ≤ r + v - 0))).hom
          ((I.φ r).hom ((M.map (homOfLE (by linarith : r + 0 ≤ r))).hom
            (interpMap I le_rfl hv r (m, n)).1)) =
          (interpMap I le_rfl hv r (m, n)).2
      simp only [interpMap_apply, map_add]
      congr 1
      · rw [map_homOfLE_comp, ← nat_phi_comp_map I (by linarith : r - 0 ≤ r)
          (by linarith : r - 0 + v ≤ r + v - 0) (by linarith : r + v ≤ r + v - 0) (le_refl _) m,
          map_homOfLE_self]
      · rw [map_homOfLE_comp]
        exact psi_comp_map_comp_phi I (by linarith : (r + 0 - v) + v ≤ r)
          (by linarith : r + v ≤ r + v - 0) (by linarith : r + 0 - v ≤ r + v - 0) n

/-- Natural isomorphism `N ≅ H_v` at the right endpoint `u = v` of the interpolation path. -/
noncomputable def interleavingInterpolationEndIso (I : Interleaving M N hv) :
    N ≅ interleavingInterpolation I hv le_rfl where
  hom :=
    { app := fun r ↦ ModuleCat.ofHom
        { toFun := fun y : N.obj r ↦
            ⟨((M.map (homOfLE (by linarith : r + v ≤ r + v))).hom ((I.ψ r).hom y),
              (N.map (homOfLE (by linarith : r ≤ r + v - v))).hom y), by
              refine ⟨(0, (N.map (homOfLE (by linarith : r ≤ r + v - v))).hom y), ?_⟩
              ext <;> simp only [interpMap_apply, map_zero, zero_add]
              · rw [← nat_psi_comp_map I (by linarith : r ≤ r + v - v)
                  (by linarith : r + v ≤ r + v) (by linarith : (r + v - v) + v ≤ r + v)
                  (le_refl _)]
                rw [map_homOfLE_self]
              · rw [map_homOfLE_comp]⟩
          map_add' := fun y₁ y₂ ↦ Subtype.ext (by ext <;> simp [map_add])
          map_smul' := fun c y ↦ Subtype.ext (by ext <;> simp [map_smul]) }
      naturality := fun {r r'} f ↦ by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro y; apply Subtype.ext
        ext
        · change (M.map (homOfLE (by linarith : r' + v ≤ r' + v))).hom
              ((I.ψ r').hom ((N.map f).hom y)) =
            (M.map (homOfLE (by linarith [f.le] : r + v ≤ r' + v))).hom
              ((M.map (homOfLE (by linarith : r + v ≤ r + v))).hom ((I.ψ r).hom y))
          exact (nat_psi_comp_map I f.le (by linarith : r + v ≤ r + v)
            (by linarith : r' + v ≤ r' + v) (by linarith [f.le] : r + v ≤ r' + v) y).symm
        · change (N.map (homOfLE (by linarith : r' ≤ r' + v - v))).hom ((N.map f).hom y) =
            (N.map (homOfLE (by linarith [f.le] : r + v - v ≤ r' + v - v))).hom
              ((N.map (homOfLE (by linarith : r ≤ r + v - v))).hom y)
          rw [← ModuleCat.comp_apply, ← N.map_comp, map_homOfLE_comp]; rfl }
  inv :=
    { app := fun r ↦ ModuleCat.ofHom
        { toFun := fun z ↦ (N.map (homOfLE (by linarith : r + v - v ≤ r))).hom z.1.2
          map_add' := fun _ _ ↦ by simp [map_add]
          map_smul' := fun _ _ ↦ by simp [map_smul] }
      naturality := fun {r r'} f ↦ by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
        change (N.map (homOfLE (by linarith : r' + v - v ≤ r'))).hom
            ((N.map (homOfLE (by linarith [f.le] : r + v - v ≤ r' + v - v))).hom z.1.2) =
          (N.map f).hom ((N.map (homOfLE (by linarith : r + v - v ≤ r))).hom z.1.2)
        rw [map_homOfLE_comp, ← ModuleCat.comp_apply, ← N.map_comp]; rfl }
  hom_inv_id := by
    ext r : 2; apply ModuleCat.hom_ext; apply LinearMap.ext; intro y
    change (N.map (homOfLE (by linarith : r + v - v ≤ r))).hom
        ((N.map (homOfLE (by linarith : r ≤ r + v - v))).hom y) = y
    rw [map_homOfLE_comp, map_homOfLE_self]
  inv_hom_id := by
    ext r : 2; apply ModuleCat.hom_ext; apply LinearMap.ext; intro z; apply Subtype.ext
    rcases z with ⟨z, ⟨m, n⟩, rfl⟩
    ext
    · change (M.map (homOfLE (by linarith : r + v ≤ r + v))).hom
          ((I.ψ r).hom ((N.map (homOfLE (by linarith : r + v - v ≤ r))).hom
            (interpMap I hv le_rfl r (m, n)).2)) =
          (interpMap I hv le_rfl r (m, n)).1
      simp only [interpMap_apply, map_add]
      congr 1
      · rw [map_homOfLE_comp]
        exact phi_comp_map_comp_psi I (by linarith : (r - v) + v ≤ r)
          (by linarith : r + v ≤ r + v) (by linarith : r - v ≤ r + v) m
      · rw [map_homOfLE_comp]
        rw [← nat_psi_comp_map I (by linarith : r + v - v ≤ r) (le_refl (r + v - v + v))
          (by linarith : r + v ≤ r + v) (by linarith : r + v - v + v ≤ r + v)]
        rw [map_homOfLE_self]
    · change (N.map (homOfLE (by linarith : r ≤ r + v - v))).hom
          ((N.map (homOfLE (by linarith : r + v - v ≤ r))).hom
            (interpMap I hv le_rfl r (m, n)).2) =
          (interpMap I hv le_rfl r (m, n)).2
      rw [map_homOfLE_comp, map_homOfLE_self]

/-- Explicit `(u₂ - u₁)`-interleaving between interpolation modules `H_{u₁}` and `H_{u₂}` for
`0 ≤ u₁ ≤ u₂ ≤ v`. -/
noncomputable def interleavingInterpolationInterleaving (I : Interleaving M N hv)
    {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : u₂ ≤ v) (hu : u₁ ≤ u₂) :
    Interleaving (interleavingInterpolation I hu₁ (hu.trans hu₂))
      (interleavingInterpolation I (hu₁.trans hu) hu₂) (sub_nonneg.mpr hu) where
  φ r := ModuleCat.ofHom
    { toFun := fun z ↦
        ⟨((M.map (homOfLE (by linarith : r + u₁ ≤ r + (u₂ - u₁) + u₂))).hom z.1.1,
          (N.map (homOfLE (by linarith : r + v - u₁ ≤ r + (u₂ - u₁) + v - u₂))).hom z.1.2), by
          rcases z with ⟨z, ⟨m, n⟩, rfl⟩
          refine ⟨((M.map (homOfLE (by linarith : r - u₁ ≤ r + (u₂ - u₁) - u₂))).hom m,
            (N.map (homOfLE (by linarith : r + u₁ - v ≤ r + (u₂ - u₁) + u₂ - v))).hom n), ?_⟩
          ext
          · simp only [interpMap_apply, map_add]
            congr 1
            · rw [map_homOfLE_comp, map_homOfLE_comp]
            · exact (nat_psi_comp_map I
                (by linarith : r + u₁ - v ≤ r + (u₂ - u₁) + u₂ - v)
                (by linarith : r + u₁ - v + v ≤ r + u₁)
                (by linarith : r + (u₂ - u₁) + u₂ - v + v ≤ r + (u₂ - u₁) + u₂)
                (by linarith : r + u₁ ≤ r + (u₂ - u₁) + u₂) n).symm
          · simp only [interpMap_apply, map_add]
            congr 1
            · exact (nat_phi_comp_map I
                (by linarith : r - u₁ ≤ r + (u₂ - u₁) - u₂)
                (by linarith : r - u₁ + v ≤ r + v - u₁)
                (by linarith : r + (u₂ - u₁) - u₂ + v ≤ r + (u₂ - u₁) + v - u₂)
                (by linarith : r + v - u₁ ≤ r + (u₂ - u₁) + v - u₂) m).symm
            · rw [map_homOfLE_comp, map_homOfLE_comp]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp [map_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp [map_smul]) }
  ψ r := ModuleCat.ofHom
    { toFun := fun z ↦
        ⟨((M.map (homOfLE (by linarith : r + u₂ ≤ r + (u₂ - u₁) + u₁))).hom z.1.1,
          (N.map (homOfLE (by linarith : r + v - u₂ ≤ r + (u₂ - u₁) + v - u₁))).hom z.1.2), by
          rcases z with ⟨z, ⟨m, n⟩, rfl⟩
          refine ⟨((M.map (homOfLE (by linarith : r - u₂ ≤ r + (u₂ - u₁) - u₁))).hom m,
            (N.map (homOfLE (by linarith : r + u₂ - v ≤ r + (u₂ - u₁) + u₁ - v))).hom n), ?_⟩
          ext
          · simp only [interpMap_apply, map_add]
            congr 1
            · rw [map_homOfLE_comp, map_homOfLE_comp]
            · exact (nat_psi_comp_map I
                (by linarith : r + u₂ - v ≤ r + (u₂ - u₁) + u₁ - v)
                (by linarith : r + u₂ - v + v ≤ r + u₂)
                (by linarith : r + (u₂ - u₁) + u₁ - v + v ≤ r + (u₂ - u₁) + u₁)
                (by linarith : r + u₂ ≤ r + (u₂ - u₁) + u₁) n).symm
          · simp only [interpMap_apply, map_add]
            congr 1
            · exact (nat_phi_comp_map I
                (by linarith : r - u₂ ≤ r + (u₂ - u₁) - u₁)
                (by linarith : r - u₂ + v ≤ r + v - u₂)
                (by linarith : r + (u₂ - u₁) - u₁ + v ≤ r + (u₂ - u₁) + v - u₁)
                (by linarith : r + v - u₂ ≤ r + (u₂ - u₁) + v - u₁) m).symm
            · rw [map_homOfLE_comp, map_homOfLE_comp]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by ext <;> simp [map_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by ext <;> simp [map_smul]) }
  naturality_φ {r r'} h := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro z; apply Subtype.ext
    ext
    · change (M.map (homOfLE _)).hom ((M.map (homOfLE _)).hom z.1.1) =
        (M.map (homOfLE _)).hom ((M.map (homOfLE _)).hom z.1.1)
      rw [map_homOfLE_comp, map_homOfLE_comp]
    · change (N.map (homOfLE _)).hom ((N.map (homOfLE _)).hom z.1.2) =
        (N.map (homOfLE _)).hom ((N.map (homOfLE _)).hom z.1.2)
      rw [map_homOfLE_comp, map_homOfLE_comp]
  naturality_ψ {r r'} h := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro z; apply Subtype.ext
    ext
    · change (M.map (homOfLE _)).hom ((M.map (homOfLE _)).hom z.1.1) =
        (M.map (homOfLE _)).hom ((M.map (homOfLE _)).hom z.1.1)
      rw [map_homOfLE_comp, map_homOfLE_comp]
    · change (N.map (homOfLE _)).hom ((N.map (homOfLE _)).hom z.1.2) =
        (N.map (homOfLE _)).hom ((N.map (homOfLE _)).hom z.1.2)
      rw [map_homOfLE_comp, map_homOfLE_comp]
  φ_ψ r := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro z; apply Subtype.ext
    ext
    · change (M.map (homOfLE _)).hom ((M.map (homOfLE _)).hom z.1.1) =
        (M.map (homOfLE _)).hom z.1.1
      rw [map_homOfLE_comp]
    · change (N.map (homOfLE _)).hom ((N.map (homOfLE _)).hom z.1.2) =
        (N.map (homOfLE _)).hom z.1.2
      rw [map_homOfLE_comp]
  ψ_φ r := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro z; apply Subtype.ext
    ext
    · change (M.map (homOfLE _)).hom ((M.map (homOfLE _)).hom z.1.1) =
        (M.map (homOfLE _)).hom z.1.1
      rw [map_homOfLE_comp]
    · change (N.map (homOfLE _)).hom ((N.map (homOfLE _)).hom z.1.2) =
        (N.map (homOfLE _)).hom z.1.2
      rw [map_homOfLE_comp]

/-- Bounded-below persistence modules interpolate to bounded-below modules along `[0, v]`. -/
theorem isBoundedBelowPersistenceModule_interleavingInterpolation
    (I : Interleaving M N hv) (hbM : IsBoundedBelowPersistenceModule M)
    (hbN : IsBoundedBelowPersistenceModule N) {u : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) :
    IsBoundedBelowPersistenceModule (interleavingInterpolation I hu0 huv) := by
  rcases isBoundedBelowPersistenceModule_iff.mp hbM with ⟨t₁, ht₁⟩
  rcases isBoundedBelowPersistenceModule_iff.mp hbN with ⟨t₂, ht₂⟩
  refine isBoundedBelowPersistenceModule_iff.mpr ⟨min (t₁ - u) (t₂ - (v - u)), fun r hr ↦ ?_⟩
  have hsub₁ := ht₁ (r + u) (by linarith [min_le_left (t₁ - u) (t₂ - (v - u))])
  have hsub₂ := ht₂ (r + v - u) (by linarith [min_le_right (t₁ - u) (t₂ - (v - u))])
  have hprod : Subsingleton (M.obj (r + u) × N.obj (r + v - u)) := inferInstance
  change Subsingleton (interpSubmodule I hu0 huv r)
  exact inferInstance

private lemma isRegularValue_interleavingInterpolation (I : Interleaving M N hv)
    {u : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) {r : ℝ}
    (h1 : IsRegularValue M (r - u)) (h2 : IsRegularValue M (r + u))
    (h3 : IsRegularValue N (r + u - v)) (h4 : IsRegularValue N (r + v - u)) :
    IsRegularValue (interleavingInterpolation I hu0 huv) r := by
  rcases isRegularValue_iff.mp h1 with ⟨a₁, b₁, ha₁, hb₁, hiso₁⟩
  rcases isRegularValue_iff.mp h2 with ⟨a₂, b₂, ha₂, hb₂, hiso₂⟩
  rcases isRegularValue_iff.mp h3 with ⟨a₃, b₃, ha₃, hb₃, hiso₃⟩
  rcases isRegularValue_iff.mp h4 with ⟨a₄, b₄, ha₄, hb₄, hiso₄⟩
  refine isRegularValue_iff.mpr
    ⟨max (max (a₁ + u) (a₂ - u)) (max (a₃ + v - u) (a₄ - v + u)),
      min (min (b₁ + u) (b₂ - u)) (min (b₃ + v - u) (b₄ - v + u)),
      by simp only [max_lt_iff]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      by simp only [lt_min_iff]; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      fun s s' h hs hs' ↦ ?_⟩
  have ha1' : a₁ < s - u := by
    linarith [le_max_left (a₁ + u) (a₂ - u),
      le_max_left (max (a₁ + u) (a₂ - u)) (max (a₃ + v - u) (a₄ - v + u))]
  have hb1' : s' - u < b₁ := by
    linarith [min_le_left (b₁ + u) (b₂ - u),
      min_le_left (min (b₁ + u) (b₂ - u)) (min (b₃ + v - u) (b₄ - v + u))]
  have ha2' : a₂ < s + u := by
    linarith [le_max_right (a₁ + u) (a₂ - u),
      le_max_left (max (a₁ + u) (a₂ - u)) (max (a₃ + v - u) (a₄ - v + u))]
  have hb2' : s' + u < b₂ := by
    linarith [min_le_right (b₁ + u) (b₂ - u),
      min_le_left (min (b₁ + u) (b₂ - u)) (min (b₃ + v - u) (b₄ - v + u))]
  have ha3' : a₃ < s + u - v := by
    linarith [le_max_left (a₃ + v - u) (a₄ - v + u),
      le_max_right (max (a₁ + u) (a₂ - u)) (max (a₃ + v - u) (a₄ - v + u))]
  have hb3' : s' + u - v < b₃ := by
    linarith [min_le_left (b₃ + v - u) (b₄ - v + u),
      min_le_right (min (b₁ + u) (b₂ - u)) (min (b₃ + v - u) (b₄ - v + u))]
  have ha4' : a₄ < s + v - u := by
    linarith [le_max_right (a₃ + v - u) (a₄ - v + u),
      le_max_right (max (a₁ + u) (a₂ - u)) (max (a₃ + v - u) (a₄ - v + u))]
  have hb4' : s' + v - u < b₄ := by
    linarith [min_le_right (b₃ + v - u) (b₄ - v + u),
      min_le_right (min (b₁ + u) (b₂ - u)) (min (b₃ + v - u) (b₄ - v + u))]
  have h1_le : s - u ≤ s' - u := sub_le_sub_right h u
  have h2_le : s + u ≤ s' + u := by linarith
  have h3_le : s + u - v ≤ s' + u - v := sub_le_sub_right h2_le v
  have h4_le : s + v - u ≤ s' + v - u := by linarith
  have hi1 := hiso₁ h1_le ha1' hb1'
  have hi2 := hiso₂ h2_le ha2' hb2'
  have hi3 := hiso₃ h3_le ha3' hb3'
  have hi4 := hiso₄ h4_le ha4' hb4'
  have hinj : Function.Injective ((interleavingInterpolation I hu0 huv).map (homOfLE h)).hom := by
    intro x y hxy
    apply Subtype.ext
    have hfst := congrArg (fun z ↦ z.1.1) hxy
    have hsnd := congrArg (fun z ↦ z.1.2) hxy
    have heq1 := (asIso (M.map (homOfLE h2_le))).toLinearEquiv.injective hfst
    have heq2 := (asIso (N.map (homOfLE h4_le))).toLinearEquiv.injective hsnd
    exact Prod.ext heq1 heq2
  have hsurj : Function.Surjective ((interleavingInterpolation I hu0 huv).map (homOfLE h)).hom := by
    rintro ⟨y, ⟨m', n'⟩, rfl⟩
    let m := (asIso (M.map (homOfLE h1_le))).toLinearEquiv.symm m'
    let n := (asIso (N.map (homOfLE h3_le))).toLinearEquiv.symm n'
    refine ⟨⟨interpMap I hu0 huv s (m, n), ⟨(m, n), rfl⟩⟩, Subtype.ext ?_⟩
    change interpShiftMap M N v u h (interpMap I hu0 huv s (m, n)) =
      interpMap I hu0 huv s' (m', n')
    rw [interpShiftMap_interpMap I hu0 huv h m n]
    congr 1
    exact Prod.ext
      ((asIso (M.map (homOfLE h1_le))).toLinearEquiv.apply_symm_apply m')
      ((asIso (N.map (homOfLE h3_le))).toLinearEquiv.apply_symm_apply n')
  let e : (interleavingInterpolation I hu0 huv).obj s ≃ₗ[K]
      (interleavingInterpolation I hu0 huv).obj s' :=
    LinearEquiv.ofBijective ((interleavingInterpolation I hu0 huv).map (homOfLE h)).hom
      ⟨hinj, hsurj⟩
  have heq : (interleavingInterpolation I hu0 huv).map (homOfLE h) = e.toModuleIso.hom := rfl
  rw [heq]
  infer_instance

/-- Tame persistence modules interpolate to tame persistence modules along `[0, v]`. -/
theorem isTamePersistenceModule_interleavingInterpolation
    (I : Interleaving M N hv) (hM : IsTamePersistenceModule M)
    (hN : IsTamePersistenceModule N) {u : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) :
    IsTamePersistenceModule (interleavingInterpolation I hu0 huv) := by
  rcases isTamePersistenceModule_iff.mp hM with ⟨hfdM, hcritM⟩
  rcases isTamePersistenceModule_iff.mp hN with ⟨hfdN, hcritN⟩
  refine isTamePersistenceModule_iff.mpr ⟨fun r ↦ ?_, ?_⟩
  · have := hfdM (r + u)
    have := hfdN (r + v - u)
    change FiniteDimensional K (interpSubmodule I hu0 huv r)
    infer_instance
  · have hfin : (((fun t ↦ t + u) '' criticalValues M ∪
        (fun t ↦ t - u) '' criticalValues M) ∪
        ((fun t ↦ t + (v - u)) '' criticalValues N ∪
        (fun t ↦ t - (v - u)) '' criticalValues N)).Finite :=
      ((hcritM.image _).union (hcritM.image _)).union
        ((hcritN.image _).union (hcritN.image _))
    refine hfin.subset fun r hr ↦ ?_
    by_contra hnot
    simp only [Set.mem_union, Set.mem_image, not_or, not_exists, not_and] at hnot
    apply mem_criticalValues_iff.mp hr
    refine isRegularValue_interleavingInterpolation I hu0 huv ?_ ?_ ?_ ?_
    · by_contra hc; exact hnot.1.1 (r - u) (mem_criticalValues_iff.mpr hc) (by ring)
    · by_contra hc; exact hnot.1.2 (r + u) (mem_criticalValues_iff.mpr hc) (by ring)
    · by_contra hc; exact hnot.2.1 (r + u - v) (mem_criticalValues_iff.mpr hc) (by ring)
    · by_contra hc; exact hnot.2.2 (r + v - u) (mem_criticalValues_iff.mpr hc) (by ring)

/-- Finite-type persistence modules interpolate to finite-type persistence modules along
`[0, v]`. -/
theorem isFiniteTypePersistenceModule_interleavingInterpolation
    (I : Interleaving M N hv) (hM : IsFiniteTypePersistenceModule M)
    (hN : IsFiniteTypePersistenceModule N) {u : ℝ} (hu0 : 0 ≤ u) (huv : u ≤ v) :
    IsFiniteTypePersistenceModule (interleavingInterpolation I hu0 huv) :=
  (isTamePersistenceModule_interleavingInterpolation I hM.isTamePersistenceModule
    hN.isTamePersistenceModule hu0 huv).isFiniteTypePersistenceModule

end InterleavingInterpolation

end CategoryTheory
