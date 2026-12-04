module

public import PaperLib.AlgebraicGeometry.TangentPositivity.BoundedComplex
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat
public import TauCeti.RingTheory.Flat.Pi
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Ordered Čech Complexes and Arbitrary Base Change

This module defines the finite ordered Čech complex `orderedCech R U M` as a `BoundedComplex R N`
for a finite open cover `U : Fin N → X.Opens` of a scheme `X` over a commutative ring `R` and a
sheaf of modules `M : X.Modules`.

## Main definitions

- `AlgebraicGeometry.Simplex`: strictly increasing `(q + 1)`-tuples in `Fin N`, with face maps
  `Simplex.face`.
- `AlgebraicGeometry.openInter`: the finite intersection `⋂ j, U (α j)` for a simplex `α`.
- `AlgebraicGeometry.orderedCech`: the ordered Čech cochain complex of `M` on `U` as a
  `BoundedComplex R N`, with functoriality `orderedCechMap`.

## Main results

- `AlgebraicGeometry.orderedCech_cohom_equiv_cohomology`: when `U` covers `X` and every nonempty
  finite intersection of `U` is affine, the `q`-th cohomology of `orderedCech R U M` is linearly
  equivalent over `R` to `Cohomology M q` for every quasi-coherent `M`.
- `AlgebraicGeometry.orderedCech_baseChange_equiv`: for any base-change pullback square along
  `R → R'`, `(orderedCech R U M).baseChange R'` computes the ordered Čech cohomology of `g^* M`.
- `AlgebraicGeometry.cohomology_baseChange_free_equiv`: if `M` has flat stalks over `R` and every
  `Cohomology M q` is finite free over `R`, then `Cohomology (g^* M) q` is finite free of the same
  rank over any `R`-algebra `R'`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace TensorProduct
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry

/-! ### Ordered Simplices and Finite Intersections -/

/-- A `q`-simplex in `Fin N`: a strictly increasing map `Fin (q + 1) → Fin N`. -/
abbrev Simplex (N q : ℕ) : Type :=
  { α : Fin (q + 1) → Fin N // StrictMono α }

namespace Simplex

/-- The `j`-th face of a `(q + 1)`-simplex, omitting the `j`-th vertex. -/
@[expose]
def face {N q : ℕ} (α : Simplex N (q + 1)) (j : Fin (q + 2)) : Simplex N q :=
  ⟨α.1 ∘ j.succAbove, α.2.comp j.strictMono_succAbove⟩

@[simp]
lemma face_val {N q : ℕ} (α : Simplex N (q + 1)) (j : Fin (q + 2)) (m : Fin (q + 1)) :
    (α.face j).1 m = α.1 (j.succAbove m) := rfl

/-- The simplicial face identity
`(α.face (i.succAbove j)).face (j.predAbove i) = (α.face i).face j`. -/
lemma face_face {N q : ℕ} (α : Simplex N (q + 2)) (i : Fin (q + 3)) (j : Fin (q + 2)) :
    (α.face (i.succAbove j)).face (j.predAbove i) = (α.face i).face j := by
  apply Subtype.ext
  funext m
  exact congrArg α.1 (Fin.succAbove_succAbove_succAbove_predAbove i j m)

/-- There are no `q`-simplices in `Fin N` when `N ≤ q`. -/
lemma isEmpty_of_le {N q : ℕ} (h : N ≤ q) : IsEmpty (Simplex N q) :=
  ⟨fun α ↦ by
    have hle := Fintype.card_le_of_injective α.1 α.2.injective
    simp only [Fintype.card_fin] at hle
    omega⟩

/-- A `0`-simplex determined by a single vertex `i : Fin N`. -/
@[expose]
def single {N : ℕ} (i : Fin N) : Simplex N 0 :=
  ⟨fun _ ↦ i, fun a b h ↦ absurd h (by omega)⟩

@[simp]
lemma single_val {N : ℕ} (i : Fin N) (m : Fin 1) : (single i).1 m = i := rfl

/-- A `1`-simplex determined by `i < j` in `Fin N`. -/
@[expose]
def pair {N : ℕ} {i j : Fin N} (hij : i < j) : Simplex N 1 :=
  ⟨![i, j], fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    · exact absurd hab (lt_irrefl _)
    · exact hij
    · exact absurd hab (by decide)
    · exact absurd hab (lt_irrefl _)⟩

@[simp]
lemma pair_face_zero {N : ℕ} {i j : Fin N} (hij : i < j) :
    (pair hij).face 0 = single j := by
  ext m; fin_cases m; rfl

@[simp]
lemma pair_face_one {N : ℕ} {i j : Fin N} (hij : i < j) :
    (pair hij).face 1 = single i := by
  ext m; fin_cases m; rfl

end Simplex

/-- The open intersection `⋂ j, U (α j)` associated to a simplex `α : Simplex N q`. -/
def openInter {X : Scheme.{u}} {N : ℕ} (U : Fin N → X.Opens) {q : ℕ}
    (α : Simplex N q) : X.Opens :=
  Finset.univ.inf fun j ↦ U (α.1 j)

lemma openInter_le_face {X : Scheme.{u}} {N : ℕ} (U : Fin N → X.Opens) {q : ℕ}
    (α : Simplex N (q + 1)) (j : Fin (q + 2)) :
    openInter U α ≤ openInter U (α.face j) :=
  Finset.le_inf fun m _ ↦ Finset.inf_le (f := fun k ↦ U (α.1 k)) (Finset.mem_univ (j.succAbove m))

lemma openInter_single {X : Scheme.{u}} {N : ℕ} (U : Fin N → X.Opens) (i : Fin N) :
    openInter U (Simplex.single i) = U i := by
  ext x
  simp [openInter, Simplex.single]

lemma openInter_pair {X : Scheme.{u}} {N : ℕ} (U : Fin N → X.Opens) {i j : Fin N}
    (hij : i < j) :
    openInter U (Simplex.pair hij) = U i ⊓ U j := by
  ext x
  simp [openInter, Simplex.pair, Fin.forall_fin_two]

lemma isAffineOpen_openInter {X : Scheme.{u}} {N : ℕ} (U : Fin N → X.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    {q : ℕ} (α : Simplex N q) : IsAffineOpen (openInter U α) := by
  have heq : openInter U α = (Finset.univ.image α.1).inf U := by
    rw [Finset.inf_image]
    rfl
  rw [heq]
  exact hU _ ⟨α.1 0, Finset.mem_image_of_mem α.1 (Finset.mem_univ 0)⟩

lemma openInter_preimage {X Y : Scheme.{u}} (g : Y ⟶ X) {N : ℕ} (U : Fin N → X.Opens)
    {q : ℕ} (α : Simplex N q) :
    openInter (fun i ↦ g ⁻¹ᵁ U i) α = g ⁻¹ᵁ openInter U α := by
  ext y
  simp [openInter]

/-! ### The Ordered Čech Complex -/

section OrderedCechDef

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- Sections of `M` over `W` with their canonical `R`-module structure from
`sectionsBasePresheafFunctor R`. -/
abbrev secMod (M : X.Modules) (W : X.Opens) : Type u :=
  ((sectionsBasePresheafFunctor R).obj M).obj (op W)

private lemma sign_predAbove_succAbove {q : ℕ} (i : Fin (q + 3)) (j : Fin (q + 2)) :
    (-1 : ℤ) ^ ((i.succAbove j).1 + (j.predAbove i).1) = -((-1 : ℤ) ^ (i.1 + j.1)) := by
  rcases Fin.lt_or_le j.castSucc i with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    have hlt : j.1 < i.1 := h
    have heq : i.1 + j.1 = (j.1 + (i.1 - 1)) + 1 := by omega
    rw [Fin.val_castSucc, Fin.val_pred, heq, pow_succ, mul_neg_one, neg_neg]
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
    have hle : i.1 ≤ j.1 := h
    have heq : (j.1 + 1) + i.1 = (i.1 + j.1) + 1 := by omega
    rw [Fin.val_succ, Fin.coe_castPred, heq, pow_succ, mul_neg_one]

/-- The finite ordered Čech cochain complex of `M` with respect to `U : Fin N → X.Opens`,
packaged as a `BoundedComplex R N`. -/
@[expose]
def orderedCech {N : ℕ} (U : Fin N → X.Opens) (M : X.Modules) : BoundedComplex R N where
  obj q := ∀ α : Simplex N q, secMod R M (openInter U α)
  addCommGroup _ := inferInstance
  module _ := inferInstance
  d q :=
    { toFun := fun c β ↦
        ∑ j : Fin (q + 2), (-1 : ℤ) ^ j.1 •
          ((((sectionsBasePresheafFunctor R).obj M).map
            (homOfLE (openInter_le_face U β j)).op).hom (c (β.face j)))
      map_add' := fun c₁ c₂ ↦ by
        funext β
        simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        funext β
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [LinearMap.map_smul, smul_comm] }
  d_comp_d q c := by
    funext γ
    change ∑ i : Fin (q + 3), (-1 : ℤ) ^ i.1 •
      ((((sectionsBasePresheafFunctor R).obj M).map
        (homOfLE (openInter_le_face U γ i)).op).hom
        (∑ j : Fin (q + 2), (-1 : ℤ) ^ j.1 •
          ((((sectionsBasePresheafFunctor R).obj M).map
            (homOfLE (openInter_le_face U (γ.face i) j)).op).hom
            (c ((γ.face i).face j))))) = 0
    let F : Fin (q + 3) × Fin (q + 2) → secMod R M (openInter U γ) := fun p ↦
      (-1 : ℤ) ^ (p.1.1 + p.2.1) •
        ((((sectionsBasePresheafFunctor R).obj M).map
          (homOfLE ((openInter_le_face U γ p.1).trans
            (openInter_le_face U (γ.face p.1) p.2))).op).hom
          (c ((γ.face p.1).face p.2)))
    have hsum : (∑ i : Fin (q + 3), (-1 : ℤ) ^ i.1 •
        ((((sectionsBasePresheafFunctor R).obj M).map
          (homOfLE (openInter_le_face U γ i)).op).hom
          (∑ j : Fin (q + 2), (-1 : ℤ) ^ j.1 •
            ((((sectionsBasePresheafFunctor R).obj M).map
              (homOfLE (openInter_le_face U (γ.face i) j)).op).hom
              (c ((γ.face i).face j)))))) =
        ∑ p : Fin (q + 3) × Fin (q + 2), F p := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_zsmul, ← mul_zsmul, ← pow_add]
      congr 1
      change (((sectionsBasePresheafFunctor R).obj M).map
          (homOfLE (openInter_le_face U (γ.face i) j)).op ≫
        ((sectionsBasePresheafFunctor R).obj M).map
          (homOfLE (openInter_le_face U γ i)).op).hom (c ((γ.face i).face j)) = _
      rw [← Functor.map_comp]
      rfl
    rw [hsum]
    let τ : Fin (q + 3) × Fin (q + 2) → Fin (q + 3) × Fin (q + 2) :=
      fun p ↦ (p.1.succAbove p.2, p.2.predAbove p.1)
    have hres_eq : ∀ {α₁ α₂ : Simplex N q} (_ : α₁ = α₂)
        (h₁ : openInter U γ ≤ openInter U α₁) (h₂ : openInter U γ ≤ openInter U α₂),
        (((sectionsBasePresheafFunctor R).obj M).map (homOfLE h₁).op).hom (c α₁) =
          (((sectionsBasePresheafFunctor R).obj M).map (homOfLE h₂).op).hom (c α₂) := by
      rintro _ _ rfl _ _; rfl
    have hFτ : ∀ p, F (τ p) = -F p := by
      intro ⟨i, j⟩
      dsimp only [F, τ]
      rw [sign_predAbove_succAbove i j, neg_zsmul]
      congr 2
      exact hres_eq (Simplex.face_face γ i j) _ _
    let A : Finset (Fin (q + 3) × Fin (q + 2)) :=
      Finset.univ.filter fun p ↦ p.2.castSucc < p.1
    let B : Finset (Fin (q + 3) × Fin (q + 2)) :=
      Finset.univ.filter fun p ↦ ¬ (p.2.castSucc < p.1)
    have hpart : (∑ p : Fin (q + 3) × Fin (q + 2), F p) =
        (∑ p ∈ A, F p) + ∑ p ∈ B, F p :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun p ↦ p.2.castSucc < p.1) F).symm
    have hAB : ∑ p ∈ B, F p = ∑ p ∈ A, F (τ p) := by
      refine (Finset.sum_nbij' τ τ ?_ ?_ ?_ ?_ fun _ _ ↦ rfl).symm
      · intro ⟨i, j⟩ hp
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, τ] at hp ⊢
        rw [Fin.succAbove_of_castSucc_lt _ _ hp, Fin.predAbove_of_castSucc_lt _ _ hp]
        intro hlt
        have h1 : j.1 < i.1 := hp
        have h2 : i.1 - 1 < j.1 := by simpa [Fin.lt_def] using hlt
        omega
      · intro ⟨i, j⟩ hp
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, τ] at hp ⊢
        rw [Fin.succAbove_of_le_castSucc _ _ hp, Fin.predAbove_of_le_castSucc _ _ hp]
        have h1 : i.1 ≤ j.1 := hp
        change i.1 < j.1 + 1
        omega
      · intro ⟨i, j⟩ _
        exact Prod.ext (Fin.succAbove_succAbove_predAbove i j)
          (Fin.predAbove_predAbove_succAbove i j)
      · intro ⟨i, j⟩ _
        exact Prod.ext (Fin.succAbove_succAbove_predAbove i j)
          (Fin.predAbove_predAbove_succAbove i j)
    rw [hpart, hAB]
    simp_rw [hFτ, Finset.sum_neg_distrib, add_neg_cancel]
  vanish q hq := by
    have _ : IsEmpty (Simplex N q) := Simplex.isEmpty_of_le hq
    exact inferInstance

@[simp]
lemma orderedCech_d_apply {N : ℕ} (U : Fin N → X.Opens) (M : X.Modules) (q : ℕ)
    (c : (orderedCech R U M).obj q) (β : Simplex N (q + 1)) :
    (orderedCech R U M).d q c β =
      ∑ j : Fin (q + 2), (-1 : ℤ) ^ j.1 •
        M.presheaf.map (homOfLE (openInter_le_face U β j)).op (c (β.face j)) := rfl

/-- The morphism of ordered Čech complexes induced by a morphism `f : M ⟶ N` of sheaves of modules.
-/
@[expose]
def orderedCechMap {N : ℕ} (U : Fin N → X.Opens) {M M' : X.Modules} (f : M ⟶ M') :
    BoundedComplex.Hom (orderedCech R U M) (orderedCech R U M') where
  f q :=
    { toFun := fun c α ↦ (((sectionsBasePresheafFunctor R).map f).app (op (openInter U α))).hom
        (c α)
      map_add' := fun _ _ ↦ funext fun _ ↦ map_add _ _ _
      map_smul' := fun _ _ ↦ funext fun _ ↦ LinearMap.map_smul _ _ _ }
  comm q c := by
    funext β
    change ∑ j : Fin (q + 2), (-1 : ℤ) ^ j.1 •
        M'.presheaf.map (homOfLE (openInter_le_face U β j)).op (f.app _ (c (β.face j))) =
      f.app _ (∑ j : Fin (q + 2), (-1 : ℤ) ^ j.1 •
        M.presheaf.map (homOfLE (openInter_le_face U β j)).op (c (β.face j)))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_zsmul]
    congr 1
    exact (congrArg (fun g ↦ g.hom (c (β.face j)))
      (f.mapPresheaf.naturality (homOfLE (openInter_le_face U β j)).op)).symm

@[simp]
lemma orderedCechMap_f_apply {N : ℕ} (U : Fin N → X.Opens) {M M' : X.Modules} (f : M ⟶ M')
    (q : ℕ) (c : (orderedCech R U M).obj q) (α : Simplex N q) :
    (orderedCechMap R U f).f q c α = f.app (openInter U α) (c α) := rfl

@[simp]
lemma orderedCechMap_id {N : ℕ} (U : Fin N → X.Opens) (M : X.Modules) :
    orderedCechMap R U (𝟙 M) = BoundedComplex.Hom.id (orderedCech R U M) := by
  cases h : orderedCechMap R U (𝟙 M)
  congr
  funext q
  apply LinearMap.ext
  intro c
  funext α
  have h1 := congrArg (fun φ ↦ φ.f q c α) h
  rw [← h1]
  rfl

@[simp]
lemma orderedCechMap_comp {N : ℕ} (U : Fin N → X.Opens) {M₁ M₂ M₃ : X.Modules}
    (f : M₁ ⟶ M₂) (g : M₂ ⟶ M₃) :
    orderedCechMap R U (f ≫ g) = (orderedCechMap R U g).comp (orderedCechMap R U f) := by
  cases h : orderedCechMap R U (f ≫ g)
  cases h' : (orderedCechMap R U g).comp (orderedCechMap R U f)
  congr
  funext q
  apply LinearMap.ext
  intro c
  funext α
  have h1 := congrArg (fun φ ↦ φ.f q c α) h
  have h2 := congrArg (fun φ ↦ φ.f q c α) h'
  rw [← h1, ← h2]
  rfl

/-! ### Degree-Zero Comparison with Global Sections and `H⁰` -/

/-- The restriction map `Γ(M, ⊤) →ₗ[R] (orderedCech R U M).obj 0`. -/
private def globalToCechZero {N : ℕ} (U : Fin N → X.Opens) (M : X.Modules) :
    Γ(M, ⊤) →ₗ[R] (orderedCech R U M).obj 0 where
  toFun s α := M.presheaf.map (homOfLE (le_top : openInter U α ≤ ⊤)).op s
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' r s := funext fun α ↦ by
    change M.presheaf.map (homOfLE (le_top : openInter U α ≤ ⊤)).op
        (baseRingToGlobalSections R X r • s) =
      (X.baseRingToStructurePresheaf R).app (op (openInter U α)) r •
        M.presheaf.map (homOfLE (le_top : openInter U α ≤ ⊤)).op s
    have htop : (X.baseRingToStructurePresheaf R).app (op ⊤) r =
        baseRingToGlobalSections R X r := by
      rw [Scheme.baseRingToStructurePresheaf_app_top]
      rfl
    rw [← htop]
    exact presheaf_map_baseRingToStructurePresheaf_smul R M
      (homOfLE (le_top : openInter U α ≤ ⊤)) r s

private lemma globalToCechZero_mem_ker {N : ℕ} (U : Fin N → X.Opens) (M : X.Modules)
    (s : Γ(M, ⊤)) : globalToCechZero R U M s ∈ LinearMap.ker ((orderedCech R U M).d 0) := by
  rw [LinearMap.mem_ker]
  funext β
  rw [orderedCech_d_apply, Fin.sum_univ_two]
  change (1 : ℤ) • M.presheaf.map (homOfLE (openInter_le_face U β 0)).op
        (M.presheaf.map (homOfLE (le_top : openInter U (β.face 0) ≤ ⊤)).op s) +
      (-1 : ℤ) • M.presheaf.map (homOfLE (openInter_le_face U β 1)).op
        (M.presheaf.map (homOfLE (le_top : openInter U (β.face 1) ≤ ⊤)).op s) = 0
  rw [one_zsmul, neg_one_zsmul, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp]
  exact add_neg_cancel _

/-- The canonical `R`-linear equivalence `(orderedCech R U M).cohom 0 ≃ₗ[R] Cohomology M 0` for a
covering family `U`. -/
def orderedCechZeroEquiv {N : ℕ} (U : Fin N → X.Opens) (hcover : ⨆ i, U i = ⊤)
    (M : X.Modules) : (orderedCech R U M).cohom 0 ≃ₗ[R] Cohomology M 0 :=
  let toKer : Γ(M, ⊤) →ₗ[R] LinearMap.ker ((orderedCech R U M).d 0) :=
    (globalToCechZero R U M).codRestrict _ (globalToCechZero_mem_ker R U M)
  have hbij : Function.Bijective toKer := by
    let F : TopCat.Sheaf AddCommGrpCat X := ⟨M.presheaf, M.isSheaf⟩
    constructor
    · intro s₁ s₂ h
      have h' : ∀ α : Simplex N 0,
          M.presheaf.map (homOfLE (le_top : openInter U α ≤ ⊤)).op s₁ =
            M.presheaf.map (homOfLE (le_top : openInter U α ≤ ⊤)).op s₂ :=
        fun α ↦ congrFun (congrArg Subtype.val h) α
      refine TopCat.Sheaf.eq_of_locally_eq' F U ⊤ (fun i ↦ homOfLE le_top) hcover.ge s₁ s₂ ?_
      intro i
      have hi := h' (Simplex.single i)
      have heq : openInter U (Simplex.single i) = U i := openInter_single U i
      have hres := congrArg (M.presheaf.map (homOfLE heq.ge).op) hi
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp] at hres
      exact hres
    · intro ⟨c, hc⟩
      rw [LinearMap.mem_ker] at hc
      let c' : ∀ α : Simplex N 0, Γ(M, openInter U α) := c
      have hres0 : ∀ {α₁ α₂ : Simplex N 0} (_ : α₁ = α₂) {W : X.Opens}
          (h₁ : W ≤ openInter U α₁) (h₂ : W ≤ openInter U α₂),
          M.presheaf.map (homOfLE h₁).op (c' α₁) = M.presheaf.map (homOfLE h₂).op (c' α₂) := by
        rintro _ _ rfl _ _ _; rfl
      have hcomp : ∀ {W₁ W₂ W₃ : X.Opens} (f₁ : W₁ ⟶ W₂) (f₂ : W₂ ⟶ W₃) (x : Γ(M, W₃)),
          M.presheaf.map f₁.op (M.presheaf.map f₂.op x) =
            M.presheaf.map (f₁ ≫ f₂).op x := fun f₁ f₂ x ↦
        congrArg (fun g ↦ g.hom x) (M.presheaf.map_comp f₂.op f₁.op).symm
      let sec : ∀ i : Fin N, Γ(M, U i) := fun i ↦
        M.presheaf.map (homOfLE (openInter_single U i).ge).op (c' (Simplex.single i))
      have hcompat : TopCat.Presheaf.IsCompatible F.obj U sec := fun i j ↦ by
        rcases lt_trichotomy i j with hij | rfl | hji
        · have hβ : ∑ k : Fin 2, (-1 : ℤ) ^ k.1 •
              M.presheaf.map (homOfLE (openInter_le_face U (Simplex.pair hij) k)).op
                (c' ((Simplex.pair hij).face k)) = 0 := congrFun hc (Simplex.pair hij)
          rw [Fin.sum_univ_two] at hβ
          have h0le : openInter U (Simplex.pair hij) ≤ openInter U (Simplex.single j) := by
            rw [← Simplex.pair_face_zero hij]; exact openInter_le_face U (Simplex.pair hij) 0
          have h1le : openInter U (Simplex.pair hij) ≤ openInter U (Simplex.single i) := by
            rw [← Simplex.pair_face_one hij]; exact openInter_le_face U (Simplex.pair hij) 1
          have hsub : M.presheaf.map (homOfLE h0le).op (c' (Simplex.single j)) =
              M.presheaf.map (homOfLE h1le).op (c' (Simplex.single i)) := by
            have h1 : M.presheaf.map (homOfLE h0le).op (c' (Simplex.single j)) +
                -(M.presheaf.map (homOfLE h1le).op (c' (Simplex.single i))) = 0 := by
              rw [← hres0 (Simplex.pair_face_zero hij) (openInter_le_face U (Simplex.pair hij) 0)
                  h0le,
                ← hres0 (Simplex.pair_face_one hij) (openInter_le_face U (Simplex.pair hij) 1)
                  h1le]
              simpa using hβ
            exact add_neg_eq_zero.mp h1
          have hle : U i ⊓ U j ≤ openInter U (Simplex.pair hij) := (openInter_pair U hij).ge
          have hmap := congrArg (M.presheaf.map (homOfLE hle).op) hsub
          dsimp only [F, sec]
          rw [hcomp, hcomp] at hmap ⊢
          exact hmap.symm
        · rfl
        · have hβ : ∑ k : Fin 2, (-1 : ℤ) ^ k.1 •
              M.presheaf.map (homOfLE (openInter_le_face U (Simplex.pair hji) k)).op
                (c' ((Simplex.pair hji).face k)) = 0 := congrFun hc (Simplex.pair hji)
          rw [Fin.sum_univ_two] at hβ
          have h0le : openInter U (Simplex.pair hji) ≤ openInter U (Simplex.single i) := by
            rw [← Simplex.pair_face_zero hji]; exact openInter_le_face U (Simplex.pair hji) 0
          have h1le : openInter U (Simplex.pair hji) ≤ openInter U (Simplex.single j) := by
            rw [← Simplex.pair_face_one hji]; exact openInter_le_face U (Simplex.pair hji) 1
          have hsub : M.presheaf.map (homOfLE h0le).op (c' (Simplex.single i)) =
              M.presheaf.map (homOfLE h1le).op (c' (Simplex.single j)) := by
            have h1 : M.presheaf.map (homOfLE h0le).op (c' (Simplex.single i)) +
                -(M.presheaf.map (homOfLE h1le).op (c' (Simplex.single j))) = 0 := by
              rw [← hres0 (Simplex.pair_face_zero hji) (openInter_le_face U (Simplex.pair hji) 0)
                  h0le,
                ← hres0 (Simplex.pair_face_one hji) (openInter_le_face U (Simplex.pair hji) 1)
                  h1le]
              simpa using hβ
            exact add_neg_eq_zero.mp h1
          have hle : U i ⊓ U j ≤ openInter U (Simplex.pair hji) := by
            rw [openInter_pair U hji, inf_comm]
          have hmap := congrArg (M.presheaf.map (homOfLE hle).op) hsub
          dsimp only [F, sec]
          rw [hcomp, hcomp] at hmap ⊢
          exact hmap
      obtain ⟨s, hs, -⟩ := F.existsUnique_gluing' U ⊤ (fun _ ↦ homOfLE le_top) hcover.ge sec hcompat
      refine ⟨s, Subtype.ext ?_⟩
      funext α
      obtain ⟨idx, hα⟩ : ∃ idx : Fin N, α = Simplex.single idx :=
        ⟨α.1 0, by apply Subtype.ext; funext m; fin_cases m; rfl⟩
      subst hα
      have hsi := hs idx
      have hmap := congrArg (M.presheaf.map (homOfLE (openInter_single U idx).le).op) hsi
      dsimp only [F, sec] at hmap
      rw [hcomp, hcomp] at hmap
      have hid : M.presheaf.map (homOfLE (openInter_single U idx).le ≫
          homOfLE (openInter_single U idx).ge).op (c' (Simplex.single idx)) =
            c' (Simplex.single idx) :=
        congrArg (fun g ↦ g.hom (c' (Simplex.single idx)))
          (M.presheaf.map_id (op (openInter U (Simplex.single idx))))
      rw [hid] at hmap
      exact hmap
  let eKer : Γ(M, ⊤) ≃ₗ[R] LinearMap.ker ((orderedCech R U M).d 0) :=
    LinearEquiv.ofBijective toKer hbij
  let eCohom : (orderedCech R U M).cohom 0 ≃ₗ[R] LinearMap.ker ((orderedCech R U M).d 0) :=
    (Submodule.quotEquivOfEq _ _ (BoundedComplex.bdry_zero (orderedCech R U M))).trans
      (Submodule.quotEquivOfEqBot ⊥ rfl)
  (eCohom.trans eKer.symm).trans (cohomologyZeroBaseLinearEquiv R X M).symm

lemma orderedCechZeroEquiv_naturality {N : ℕ} (U : Fin N → X.Opens) (hcover : ⨆ i, U i = ⊤)
    {M M' : X.Modules} (f : M ⟶ M') (x : (orderedCech R U M).cohom 0) :
    orderedCechZeroEquiv R U hcover M'
        (BoundedComplex.cohomMap (orderedCechMap R U f) 0 x) =
      cohomologyMapBaseLinear R X f 0 (orderedCechZeroEquiv R U hcover M x) := by
  have key : ∀ y : Cohomology M 0,
      BoundedComplex.cohomMap (orderedCechMap R U f) 0
          ((orderedCechZeroEquiv R U hcover M).symm y) =
        (orderedCechZeroEquiv R U hcover M').symm (cohomologyMapBaseLinear R X f 0 y) := by
    intro y
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    funext α
    change f.app (openInter U α) (M.presheaf.map (homOfLE (le_top : openInter U α ≤ ⊤)).op
        (cohomologyZeroBaseLinearEquiv R X M y)) =
      M'.presheaf.map (homOfLE (le_top : openInter U α ≤ ⊤)).op
        (cohomologyZeroBaseLinearEquiv R X M' (cohomologyMapBaseLinear R X f 0 y))
    rw [cohomologyZeroBaseLinearEquiv_naturality]
    exact congrArg (fun g ↦ g.hom (cohomologyZeroBaseLinearEquiv R X M y))
      (f.mapPresheaf.naturality (homOfLE (le_top : openInter U α ≤ ⊤)).op)
  have h := key (orderedCechZeroEquiv R U hcover M x)
  rw [LinearEquiv.symm_apply_apply] at h
  rw [h, LinearEquiv.apply_symm_apply]

/-! ### Exactness of the Ordered Čech Functor on Affine Covers -/

private lemma app_shortExact_of_isAffineOpen {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent]
    {W : X.Opens} (hW : IsAffineOpen W) :
    Function.Injective (S.f.app W) ∧ Function.Surjective (S.g.app W) ∧
      Function.Exact (S.f.app W) (S.g.app W) := by
  have hSh : (S.map (toSheaf X)).ShortExact := shortExact_map_toSheaf hS
  let ev : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
    sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} ⋙
      (evaluation (Opens X)ᵒᵖ AddCommGrpCat.{u}).obj (op W)
  have _ : PreservesFiniteLimits ev := inferInstance
  have _ : ev.Additive := ev.additive_of_preserves_binary_products
  have h := (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono ev).mp
    inferInstance (S.map (toSheaf X)) hSh
  have _ : Epi S.g := hS.epi_g
  refine ⟨(AddCommGrpCat.mono_iff_injective _).mp h.2,
    S.g.app_surjective_of_epi_of_isAffineOpen W hW,
    (ShortComplex.ab_exact_iff_function_exact _).mp h.1⟩

/-- When every nonempty finite intersection of `U` is affine, the ordered Čech complex functor
preserves short exact sequences of quasi-coherent sheaves. -/
lemma orderedCech_shortExact {N : ℕ} (U : Fin N → X.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] :
    (∀ q, Function.Injective ((orderedCechMap R U S.f).f q)) ∧
    (∀ q, Function.Surjective ((orderedCechMap R U S.g).f q)) ∧
    (∀ q, Function.Exact ((orderedCechMap R U S.f).f q) ((orderedCechMap R U S.g).f q)) := by
  refine ⟨fun q c₁ c₂ h ↦ funext fun α ↦ ?_, fun q c ↦ ?_, fun q c ↦ ?_⟩
  · exact (app_shortExact_of_isAffineOpen hS (isAffineOpen_openInter U hU α)).1 (congrFun h α)
  · choose b hb using fun α : Simplex N q ↦
      (app_shortExact_of_isAffineOpen hS (isAffineOpen_openInter U hU α)).2.1 (c α)
    exact ⟨b, funext hb⟩
  · constructor
    · intro hc
      choose a ha using fun α : Simplex N q ↦
        ((app_shortExact_of_isAffineOpen hS (isAffineOpen_openInter U hU α)).2.2 (c α)).mp
          (congrFun hc α)
      exact ⟨a, funext ha⟩
    · rintro ⟨a, rfl⟩
      funext α
      exact ((app_shortExact_of_isAffineOpen hS (isAffineOpen_openInter U hU α)).2.2
        ((orderedCechMap R U S.f).f q a α)).mpr ⟨a α, rfl⟩

/-! ### Acyclicity of Pushforwards from Cover Opens via Sorted Insertion -/

private lemma card_filter_fin_lt {n : ℕ} (r : ℕ) (hr : r ≤ n) :
    (Finset.univ.filter fun m : Fin n ↦ m.1 < r).card = r := by
  have hbi : (Finset.univ.filter fun m : Fin n ↦ m.1 < r).card = (Finset.range r).card := by
    refine Finset.card_nbij (fun j ↦ j.1) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range] at hj ⊢
      exact hj
    · intro a _ b _ h; exact Fin.ext h
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_range] at hk
      refine ⟨⟨k, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hk
  rw [hbi, Finset.card_range]

private lemma mem_finset_inf_opens {X : Scheme.{u}} {ι : Type*}
    (s : Finset ι) (f : ι → X.Opens) (x : X) :
    x ∈ s.inf f ↔ ∀ i ∈ s, x ∈ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    simp only [Finset.inf_insert, Opens.mem_inf, Finset.mem_insert, ih]
    constructor
    · rintro ⟨ha, hs⟩ i (rfl | hi)
      · exact ha
      · exact hs i hi
    · intro h
      exact ⟨h a (Or.inl rfl), fun i hi ↦ h i (Or.inr hi)⟩

private def insertPos {N q : ℕ} (k : Fin N) (α : Simplex N q) : Fin (q + 2) :=
  ⟨(Finset.univ.filter fun j : Fin (q + 1) ↦ α.1 j < k).card,
    Nat.lt_succ_of_le (by
      simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin (q + 1)))
        (fun j ↦ α.1 j < k))⟩

private lemma insertPos_lt_iff {N q : ℕ} (k : Fin N) (α : Simplex N q) (j : Fin (q + 1)) :
    j.1 < (insertPos k α).1 ↔ α.1 j < k := by
  have hsub : ∀ j : Fin (q + 1), α.1 j < k →
      Finset.univ.filter (fun m : Fin (q + 1) ↦ m.1 ≤ j.1) ⊆
        Finset.univ.filter (fun m : Fin (q + 1) ↦ α.1 m < k) := fun j hj m hm ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    exact lt_of_le_of_lt (α.2.monotone hm) hj
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    have hsub' : Finset.univ.filter (fun m : Fin (q + 1) ↦ α.1 m < k) ⊆
        Finset.univ.filter (fun m : Fin (q + 1) ↦ m.1 < j.1) := fun m hm ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      exact α.2.lt_iff_lt.mp (lt_of_lt_of_le hm hge)
    have hcard := Finset.card_le_card hsub'
    have hcard2 := card_filter_fin_lt (n := q + 1) j.1 (Nat.le_of_lt j.2)
    change (Finset.univ.filter (fun m : Fin (q + 1) ↦ α.1 m < k)).card > j.1 at hlt
    omega
  · intro hj
    have hcard := Finset.card_le_card (hsub j hj)
    have hcard2 : (Finset.univ.filter (fun m : Fin (q + 1) ↦ m.1 ≤ j.1)).card = j.1 + 1 := by
      have : Finset.univ.filter (fun m : Fin (q + 1) ↦ m.1 ≤ j.1) =
          Finset.univ.filter (fun m : Fin (q + 1) ↦ m.1 < j.1 + 1) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.lt_succ_iff.symm
      rw [this]
      exact card_filter_fin_lt (n := q + 1) (j.1 + 1) j.2
    change j.1 < (Finset.univ.filter (fun m : Fin (q + 1) ↦ α.1 m < k)).card
    omega

private lemma insertPos_le_iff {N q : ℕ} (k : Fin N) (α : Simplex N q) (j : Fin (q + 1)) :
    (insertPos k α).1 ≤ j.1 ↔ k ≤ α.1 j := by
  rw [← not_lt, insertPos_lt_iff, not_lt]

private def simplexInsert {N q : ℕ} (k : Fin N) (α : Simplex N q)
    (hk : ∀ j, α.1 j ≠ k) : Simplex N (q + 1) :=
  ⟨Fin.insertNth (α := fun _ ↦ Fin N) (insertPos k α) k α.1, by
    intro a b hab
    let p := insertPos k α
    rcases lt_trichotomy a p with ha | rfl | ha <;> rcases lt_trichotomy b p with hb | rfl | hb
    · obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt ha)
      obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt hb)
      rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin N),
        Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin N)]
      exact α.2 (p.strictMono_succAbove.lt_iff_lt.mp hab)
    · obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt ha)
      rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin N),
        Fin.insertNth_apply_same (α := fun _ ↦ Fin N)]
      rw [← insertPos_lt_iff]
      rw [Fin.succAbove_lt_iff_castSucc_lt] at ha
      exact ha
    · obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq (ne_of_lt ha)
      obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt hb)
      rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin N),
        Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin N)]
      exact α.2 (p.strictMono_succAbove.lt_iff_lt.mp hab)
    · exact absurd (lt_trans hab hb) (lt_irrefl _)
    · exact absurd hab (lt_irrefl _)
    · obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt hb)
      rw [Fin.insertNth_apply_same (α := fun _ ↦ Fin N),
        Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin N)]
      have hle : k ≤ α.1 b' := by
        rw [← insertPos_le_iff]
        rw [Fin.lt_succAbove_iff_le_castSucc] at hb
        exact hb
      exact lt_of_le_of_ne hle (hk b').symm
    · exact absurd (lt_trans ha (lt_trans hab hb)) (lt_irrefl _)
    · exact absurd (lt_trans ha hab) (lt_irrefl _)
    · obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt ha)
      obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq (ne_of_gt hb)
      rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin N),
        Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin N)]
      exact α.2 (p.strictMono_succAbove.lt_iff_lt.mp hab)⟩

private lemma simplexInsert_face_pos {N q : ℕ} (k : Fin N) (α : Simplex N q)
    (hk : ∀ j, α.1 j ≠ k) :
    (simplexInsert k α hk).face (insertPos k α) = α := by
  apply Subtype.ext
  funext j
  exact Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin N) (insertPos k α) k α.1 j

private lemma simplexInsert_eq_of_mem {N q : ℕ} {k : Fin N} (β : Simplex N (q + 1))
    (r : Fin (q + 2)) (hr : β.1 r = k) :
    insertPos k (β.face r) = r ∧
      ∀ hk, simplexInsert k (β.face r) hk = β := by
  have hpos : insertPos k (β.face r) = r := by
    ext
    change (Finset.univ.filter fun j : Fin (q + 1) ↦ β.1 (r.succAbove j) < k).card = r.1
    have hfilt : (Finset.univ.filter fun j : Fin (q + 1) ↦ β.1 (r.succAbove j) < k) =
        Finset.univ.filter fun j : Fin (q + 1) ↦ j.1 < r.1 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hr, β.2.lt_iff_lt,
        Fin.succAbove_lt_iff_castSucc_lt]
      rfl
    rw [hfilt]
    exact card_filter_fin_lt (n := q + 1) r.1 (Nat.lt_succ_iff.mp r.2)
  refine ⟨hpos, fun hk ↦ ?_⟩
  apply Subtype.ext
  funext m
  change Fin.insertNth (α := fun _ ↦ Fin N) (insertPos k (β.face r)) k (β.face r).1 m = β.1 m
  rw [hpos]
  rcases eq_or_ne m r with rfl | hne
  · rw [Fin.insertNth_apply_same (α := fun _ ↦ Fin N), hr]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    rw [Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin N)]
    rfl

private lemma simplexInsert_face_succAbove {N q : ℕ} {k : Fin N} (β : Simplex N (q + 1))
    (hk : ∀ j, β.1 j ≠ k) (j : Fin (q + 2)) :
    (simplexInsert k β hk).face ((insertPos k β).succAbove j) =
      simplexInsert k (β.face j) (fun m ↦ hk (j.succAbove m)) ∧
    (-1 : ℤ) ^ ((insertPos k β).1 + ((insertPos k β).succAbove j).1) =
      -((-1 : ℤ) ^ (j.1 + (insertPos k (β.face j)).1)) := by
  let p := insertPos k β
  let qpos := insertPos k (β.face j)
  have hpos_eq : qpos = j.predAbove p := by
    ext
    rcases Fin.lt_or_le j.castSucc p with h | h
    · rw [Fin.predAbove_of_castSucc_lt _ _ h]
      have hlt : β.1 j < k := (insertPos_lt_iff k β j).mp h
      have hcard : (Finset.univ.filter fun m : Fin (q + 1) ↦ (β.face j).1 m < k).card + 1 =
          (Finset.univ.filter fun m : Fin (q + 2) ↦ β.1 m < k).card := by
        rw [← Finset.card_image_of_injective _ j.succAbove_right_injective,
          ← Finset.card_insert_of_notMem (a := j)
            (s := (Finset.univ.filter fun m : Fin (q + 1) ↦ (β.face j).1 m < k).image j.succAbove)
            (by simp [Fin.succAbove_ne])]
        congr 1
        ext m
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Simplex.face_val]
        constructor
        · rintro (rfl | ⟨a, ha, rfl⟩)
          · exact hlt
          · exact (Finset.mem_filter.mp ha).2
        · intro hm
          rcases eq_or_ne m j with rfl | hne
          · exact Or.inl rfl
          · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hne
            exact Or.inr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
      change (Finset.univ.filter fun m : Fin (q + 1) ↦ (β.face j).1 m < k).card = p.1 - 1
      change (Finset.univ.filter fun m : Fin (q + 1) ↦ (β.face j).1 m < k).card + 1 = p.1 at hcard
      omega
    · rw [Fin.predAbove_of_le_castSucc _ _ h]
      have hge : k ≤ β.1 j := (insertPos_le_iff k β j).mp h
      have hcard : (Finset.univ.filter fun m : Fin (q + 1) ↦ (β.face j).1 m < k).card =
          (Finset.univ.filter fun m : Fin (q + 2) ↦ β.1 m < k).card := by
        rw [← Finset.card_image_of_injective _ j.succAbove_right_injective]
        congr 1
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Simplex.face_val]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact (Finset.mem_filter.mp ha).2
        · intro hm
          have hne : m ≠ j := fun heq ↦ not_lt_of_ge hge (heq ▸ hm)
          obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hne
          exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
      exact hcard
  refine ⟨?_, ?_⟩
  · apply Subtype.ext
    funext m
    change Fin.insertNth (α := fun _ ↦ Fin N) p k β.1 ((p.succAbove j).succAbove m) =
      Fin.insertNth (α := fun _ ↦ Fin N) qpos k (β.face j).1 m
    rw [hpos_eq]
    rcases eq_or_ne m (j.predAbove p) with rfl | hne
    · rw [Fin.succAbove_succAbove_predAbove,
        Fin.insertNth_apply_same (α := fun _ ↦ Fin N),
        Fin.insertNth_apply_same (α := fun _ ↦ Fin N)]
    · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hne
      rw [Fin.succAbove_succAbove_succAbove_predAbove,
        Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin N),
        Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin N)]
      rfl
  · change (-1 : ℤ) ^ (p.1 + (p.succAbove j).1) = -((-1 : ℤ) ^ (j.1 + qpos.1))
    rw [hpos_eq]
    rcases Fin.lt_or_le j.castSucc p with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h,
        Fin.val_castSucc, Fin.val_pred]
      have h1 : j.1 < p.1 := h
      have heq : p.1 + j.1 = (j.1 + (p.1 - 1)) + 1 := by omega
      rw [heq, pow_succ, mul_neg_one]
    · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h,
        Fin.val_succ, Fin.coe_castPred]
      have h1 : p.1 ≤ j.1 := h
      have heq : p.1 + (j.1 + 1) = (j.1 + p.1) + 1 := by omega
      rw [heq, pow_succ, mul_neg_one]

private lemma openInter_simplexInsert {X : Scheme.{u}} {N : ℕ} (U : Fin N → X.Opens)
    {q : ℕ} (k : Fin N) (α : Simplex N q) (hk : ∀ j, α.1 j ≠ k) :
    openInter U (simplexInsert k α hk) = openInter U α ⊓ U k := by
  ext x
  simp only [openInter, Opens.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
    mem_finset_inf_opens, Finset.mem_univ, forall_const, simplexInsert]
  constructor
  · intro h
    refine ⟨fun j ↦ ?_, ?_⟩
    · simpa only [Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin N)] using
        h ((insertPos k α).succAbove j)
    · simpa only [Fin.insertNth_apply_same (α := fun _ ↦ Fin N)] using h (insertPos k α)
  · rintro ⟨hα, hk'⟩ m
    rcases eq_or_ne m (insertPos k α) with rfl | hne
    · simpa only [Fin.insertNth_apply_same (α := fun _ ↦ Fin N)] using hk'
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      simpa only [Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin N)] using hα j

private lemma preimage_inf_eq {X : Scheme.{u}} (W V : X.Opens) :
    V.ι ⁻¹ᵁ (W ⊓ V) = V.ι ⁻¹ᵁ W := by
  ext x
  simp only [SetLike.mem_coe, Scheme.Hom.mem_preimage, Opens.mem_inf, and_iff_left_iff_imp]
  exact fun _ ↦ x.2

private def pushforwardRestrictExt {X : Scheme.{u}} (V : X.Opens) (M : X.Modules) (W : X.Opens) :
    Γ((pushforward V.ι).obj ((restrictFunctor V.ι).obj M), W ⊓ V) →+
      Γ((pushforward V.ι).obj ((restrictFunctor V.ι).obj M), W) :=
  (((restrictFunctor V.ι).obj M).presheaf.map (eqToHom (preimage_inf_eq W V).symm).op).hom

private lemma pushforwardRestrictExt_res {X : Scheme.{u}} (V : X.Opens) (M : X.Modules)
    (W : X.Opens) (x : Γ((pushforward V.ι).obj ((restrictFunctor V.ι).obj M), W)) :
    pushforwardRestrictExt V M W
      (((pushforward V.ι).obj ((restrictFunctor V.ι).obj M)).presheaf.map
        (homOfLE inf_le_left).op x) = x := by
  let N_res := (restrictFunctor V.ι).obj M
  change (N_res.presheaf.map (homOfLE (Scheme.Hom.preimage_mono V.ι inf_le_left)).op ≫
    N_res.presheaf.map (eqToHom (preimage_inf_eq W V).symm).op).hom x = x
  rw [← Functor.map_comp, ← op_comp]
  have h : eqToHom (preimage_inf_eq W V).symm ≫
      homOfLE (Scheme.Hom.preimage_mono V.ι inf_le_left) = 𝟙 _ := rfl
  rw [h, op_id]
  exact congrArg (fun g ↦ g.hom x) (N_res.presheaf.map_id _)

private lemma res_pushforwardRestrictExt {X : Scheme.{u}} (V : X.Opens) (M : X.Modules)
    (W : X.Opens) (x : Γ((pushforward V.ι).obj ((restrictFunctor V.ι).obj M), W ⊓ V)) :
    ((pushforward V.ι).obj ((restrictFunctor V.ι).obj M)).presheaf.map (homOfLE inf_le_left).op
      (pushforwardRestrictExt V M W x) = x := by
  let N_res := (restrictFunctor V.ι).obj M
  change (N_res.presheaf.map (eqToHom (preimage_inf_eq W V).symm).op ≫
    N_res.presheaf.map (homOfLE (Scheme.Hom.preimage_mono V.ι inf_le_left)).op).hom x = x
  rw [← Functor.map_comp, ← op_comp]
  have h : homOfLE (Scheme.Hom.preimage_mono V.ι inf_le_left) ≫
      eqToHom (preimage_inf_eq W V).symm = 𝟙 _ := rfl
  rw [h, op_id]
  exact congrArg (fun g ↦ g.hom x) (N_res.presheaf.map_id _)

private lemma pushforwardRestrictExt_nat {X : Scheme.{u}} (V : X.Opens) (M : X.Modules)
    {W₁ W₂ : X.Opens} (h : W₁ ≤ W₂)
    (x : Γ((pushforward V.ι).obj ((restrictFunctor V.ι).obj M), W₂ ⊓ V)) :
    ((pushforward V.ι).obj ((restrictFunctor V.ι).obj M)).presheaf.map (homOfLE h).op
        (pushforwardRestrictExt V M W₂ x) =
      pushforwardRestrictExt V M W₁
        (((pushforward V.ι).obj ((restrictFunctor V.ι).obj M)).presheaf.map
          (homOfLE (inf_le_inf_right V h)).op x) := by
  let N_res := (restrictFunctor V.ι).obj M
  change (N_res.presheaf.map (eqToHom (preimage_inf_eq W₂ V).symm).op ≫
      N_res.presheaf.map (homOfLE (Scheme.Hom.preimage_mono V.ι h)).op).hom x =
    (N_res.presheaf.map (homOfLE (Scheme.Hom.preimage_mono V.ι (inf_le_inf_right V h))).op ≫
      N_res.presheaf.map (eqToHom (preimage_inf_eq W₁ V).symm).op).hom x
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]; rfl

private lemma presheaf_map_comp_apply {X : Scheme.{u}} (F : X.Modules) {W₁ W₂ W₃ : X.Opens}
    (h₁ : W₁ ≤ W₂) (h₂ : W₂ ≤ W₃) (x : Γ(F, W₃)) :
    F.presheaf.map (homOfLE h₁).op (F.presheaf.map (homOfLE h₂).op x) =
      F.presheaf.map (homOfLE (h₁.trans h₂)).op x :=
  congrArg (fun g ↦ g.hom x) (F.presheaf.map_comp (homOfLE h₂).op (homOfLE h₁).op).symm

private def pushforwardRestrictHom {X : Scheme.{u}} {N : ℕ} (U : Fin N → X.Opens) (M : X.Modules)
    (k : Fin N) (m : ℕ)
    (c : ∀ α : Simplex N (m + 1),
      Γ((pushforward (U k).ι).obj ((restrictFunctor (U k).ι).obj M), openInter U α))
    (α : Simplex N m) :
    Γ((pushforward (U k).ι).obj ((restrictFunctor (U k).ι).obj M), openInter U α) :=
  if hk : ∀ j, α.1 j ≠ k then
    (-1 : ℤ) ^ (insertPos k α).1 •
      pushforwardRestrictExt (U k) M (openInter U α)
        (((pushforward (U k).ι).obj ((restrictFunctor (U k).ι).obj M)).presheaf.map
          (homOfLE (openInter_simplexInsert U k α hk).ge).op (c (simplexInsert k α hk)))
  else 0

private lemma pushforwardRestrictHom_contract_mem {N : ℕ} (U : Fin N → X.Opens) (M : X.Modules)
    (k : Fin N) (q : ℕ)
    (c : ∀ α : Simplex N (q + 1),
      Γ((pushforward (U k).ι).obj ((restrictFunctor (U k).ι).obj M), openInter U α))
    (β : Simplex N (q + 1)) (r : Fin (q + 2)) (hr : β.1 r = k) :
    (∑ j : Fin (q + 2), (-1 : ℤ) ^ j.1 •
      ((pushforward (U k).ι).obj ((restrictFunctor (U k).ι).obj M)).presheaf.map
        (homOfLE (openInter_le_face U β j)).op
        (pushforwardRestrictHom U M k q c (β.face j))) = c β := by
  let F := (pushforward (U k).ι).obj ((restrictFunctor (U k).ι).obj M)
  have hresF_eq : ∀ {α₁ α₂ : Simplex N (q + 1)} (_ : α₁ = α₂) {W : X.Opens}
      (h₁ : W ≤ openInter U α₁) (h₂ : W ≤ openInter U α₂),
      F.presheaf.map (homOfLE h₁).op (c α₁) = F.presheaf.map (homOfLE h₂).op (c α₂) := by
    rintro _ _ rfl _ _ _; rfl
  rw [Finset.sum_eq_single r]
  · have hkr : ∀ m, (β.face r).1 m ≠ k := fun m hm ↦
      Fin.succAbove_ne r m (β.2.injective (hm.trans hr.symm))
    have ⟨hpos, hins⟩ := simplexInsert_eq_of_mem β r hr
    unfold pushforwardRestrictHom
    rw [dite_eq_left_of_eq_true (eq_true hkr), map_zsmul, ← mul_zsmul, ← pow_add, hpos]
    have heven : (-1 : ℤ) ^ (r.1 + r.1) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [heven, one_zsmul]
    have hle_face : openInter U β ≤ openInter U (β.face r) ⊓ U k := by
      rw [← openInter_simplexInsert U k (β.face r) hkr, hins hkr]
    rw [← presheaf_map_comp_apply F hle_face inf_le_left, res_pushforwardRestrictExt,
      presheaf_map_comp_apply]
    rw [hresF_eq (hins hkr)
      (hle_face.trans (openInter_simplexInsert U k (β.face r) hkr).ge) le_rfl]
    exact congrArg (fun g ↦ g.hom (c β)) (F.presheaf.map_id (op (openInter U β)))
  · intro j _ hjr
    have hnot : ¬ (∀ m, (β.face j).1 m ≠ k) := by
      push Not
      obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hjr.symm
      exact ⟨m, by rw [Simplex.face_val, hm, hr]⟩
    unfold pushforwardRestrictHom
    rw [dite_eq_right_of_eq_false (eq_false hnot), map_zero, smul_zero]
  · intro h; exact absurd (Finset.mem_univ r) h

private lemma pushforwardRestrictHom_contract_notMem {N : ℕ} (U : Fin N → X.Opens) (M : X.Modules)
    (k : Fin N) (q : ℕ)
    (c : ∀ α : Simplex N (q + 1),
      Γ((pushforward (U k).ι).obj ((restrictFunctor (U k).ι).obj M), openInter U α))
    (β : Simplex N (q + 1)) (hmem : ∀ r : Fin (q + 2), β.1 r ≠ k)
    (hdc : (∑ i : Fin (q + 3), (-1 : ℤ) ^ i.1 •
      ((pushforward (U k).ι).obj ((restrictFunctor (U k).ι).obj M)).presheaf.map
        (homOfLE (openInter_le_face U (simplexInsert k β hmem) i)).op
        (c ((simplexInsert k β hmem).face i))) = 0) :
    (∑ j : Fin (q + 2), (-1 : ℤ) ^ j.1 •
      ((pushforward (U k).ι).obj ((restrictFunctor (U k).ι).obj M)).presheaf.map
        (homOfLE (openInter_le_face U β j)).op
        (pushforwardRestrictHom U M k q c (β.face j))) = c β := by
  let F := (pushforward (U k).ι).obj ((restrictFunctor (U k).ι).obj M)
  have hresF_eq : ∀ {α₁ α₂ : Simplex N (q + 1)} (_ : α₁ = α₂) {W : X.Opens}
      (h₁ : W ≤ openInter U α₁) (h₂ : W ≤ openInter U α₂),
      F.presheaf.map (homOfLE h₁).op (c α₁) = F.presheaf.map (homOfLE h₂).op (c α₂) := by
    rintro _ _ rfl _ _ _; rfl
  have h0 : (-1 : ℤ) ^ (insertPos k β).1 •
      pushforwardRestrictExt (U k) M (openInter U β)
        (F.presheaf.map (homOfLE (openInter_simplexInsert U k β hmem).ge).op
          (∑ i : Fin (q + 3), (-1 : ℤ) ^ i.1 •
            F.presheaf.map (homOfLE (openInter_le_face U (simplexInsert k β hmem) i)).op
              (c ((simplexInsert k β hmem).face i)))) = 0 := by
    rw [hdc, map_zero, map_zero, smul_zero]
  rw [map_sum, map_sum, Finset.smul_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (insertPos k β))] at h0
  have hmain : (-1 : ℤ) ^ (insertPos k β).1 •
      pushforwardRestrictExt (U k) M (openInter U β)
        (F.presheaf.map (homOfLE (openInter_simplexInsert U k β hmem).ge).op
          ((-1 : ℤ) ^ (insertPos k β).1 •
            F.presheaf.map (homOfLE (openInter_le_face U (simplexInsert k β hmem)
              (insertPos k β))).op
              (c ((simplexInsert k β hmem).face (insertPos k β))))) = c β := by
    rw [map_zsmul, map_zsmul, ← mul_zsmul, ← pow_add]
    have heven : (-1 : ℤ) ^ ((insertPos k β).1 + (insertPos k β).1) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    rw [heven, one_zsmul, presheaf_map_comp_apply]
    rw [hresF_eq (simplexInsert_face_pos k β hmem)
      ((openInter_simplexInsert U k β hmem).ge.trans
        (openInter_le_face U (simplexInsert k β hmem) (insertPos k β)))
      inf_le_left]
    exact pushforwardRestrictExt_res (U k) M (openInter U β) (c β)
  rw [hmain] at h0
  have hrest : (∑ i ∈ Finset.univ.erase (insertPos k β),
      (-1 : ℤ) ^ (insertPos k β).1 •
        pushforwardRestrictExt (U k) M (openInter U β)
          (F.presheaf.map (homOfLE (openInter_simplexInsert U k β hmem).ge).op
            ((-1 : ℤ) ^ i.1 •
              F.presheaf.map (homOfLE (openInter_le_face U (simplexInsert k β hmem) i)).op
                (c ((simplexInsert k β hmem).face i))))) =
      -(∑ j : Fin (q + 2), (-1 : ℤ) ^ j.1 •
        F.presheaf.map (homOfLE (openInter_le_face U β j)).op
          (pushforwardRestrictHom U M k q c (β.face j))) := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_nbij (insertPos k β).succAbove ?_ ?_ ?_ ?_).symm
    · intro j _; exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne _ _, Finset.mem_univ _⟩
    · intro j₁ _ j₂ _ h; exact (insertPos k β).succAbove_right_injective h
    · intro i hi
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hi).1
      exact ⟨j, Finset.mem_univ j, rfl⟩
    · intro j _
      have hkj : ∀ m, (β.face j).1 m ≠ k := fun m ↦ hmem (j.succAbove m)
      have ⟨hface, hsign⟩ := simplexInsert_face_succAbove β hmem j
      unfold pushforwardRestrictHom
      rw [dite_eq_left_of_eq_true (eq_true hkj), map_zsmul, map_zsmul, map_zsmul, ← mul_zsmul,
        ← mul_zsmul, ← pow_add, ← pow_add, hsign, neg_zsmul]
      refine congrArg (fun x ↦ -((-1 : ℤ) ^ (j.1 + (insertPos k (β.face j)).1) • x)) ?_
      rw [pushforwardRestrictExt_nat (U k) M (openInter_le_face U β j),
        presheaf_map_comp_apply, presheaf_map_comp_apply]
      exact congrArg (pushforwardRestrictExt (U k) M (openInter U β)) (hresF_eq hface.symm _ _)
  rw [hrest] at h0
  exact (add_neg_eq_zero.mp h0).symm

/-- For `F = (U k).ι_* (M|_{U k})`, the ordered Čech complex `orderedCech R U F` is acyclic in
all positive degrees via the sorted-insertion contracting homotopy. -/
private lemma subsingleton_orderedCech_cohom_pushforward_restrict {N : ℕ}
    (U : Fin N → X.Opens) (M : X.Modules) (k : Fin N) (q : ℕ) :
    Subsingleton ((orderedCech R U
      ((pushforward (U k).ι).obj ((restrictFunctor (U k).ι).obj M))).cohom (q + 1)) := by
  let F : X.Modules := (pushforward (U k).ι).obj ((restrictFunctor (U k).ι).obj M)
  refine ⟨fun x y ↦ ?_⟩
  have hzero : ∀ z : (orderedCech R U F).cohom (q + 1), z = 0 := by
    intro z
    obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [Submodule.Quotient.mk_eq_zero, BoundedComplex.mem_bdry_succ]
    refine ⟨pushforwardRestrictHom U M k q c, ?_⟩
    funext β
    by_cases hmem : ∃ r : Fin (q + 2), β.1 r = k
    · obtain ⟨r, hr⟩ := hmem
      exact pushforwardRestrictHom_contract_mem U M k q c β r hr
    · push Not at hmem
      exact pushforwardRestrictHom_contract_notMem U M k q c β hmem
        (congrFun hc (simplexInsert k β hmem))
  rw [hzero x, hzero y]

/-! ### Comparison Between Ordered Čech Cohomology and Sheaf Cohomology -/

private lemma isAffineHom_ι_of_cover {N : ℕ} (U : Fin N → X.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤) (k : Fin N) : IsAffineHom (U k).ι := by
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun y ↦ ?_
  have hy : y ∈ ⨆ i, U i := hcover.symm ▸ trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
  refine ⟨U i, hi, by simpa using hU {i} (by simp), ?_⟩
  rw [← (U k).ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι]
  have heq : U k ⊓ U i = ({k, i} : Finset (Fin N)).inf U := by simp
  rw [heq]
  exact hU {k, i} (by simp)

private lemma exists_acyclic_embedding {N : ℕ} (U : Fin N → X.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤) (M : X.Modules) [M.IsQuasicoherent] :
    ∃ (I : X.Modules) (i : M ⟶ I), I.IsQuasicoherent ∧ Mono i ∧
      (∀ q, Subsingleton (Cohomology I (q + 1))) ∧
      (∀ q, Subsingleton ((orderedCech R U I).cohom (q + 1))) := by
  have _ : HasFiniteBiproducts X.Modules := .of_hasFiniteProducts
  let F : Fin N → X.Modules := fun k ↦
    (pushforward (U k).ι).obj ((restrictFunctor (U k).ι).obj M)
  have hι (k : Fin N) : IsAffineHom (U k).ι := isAffineHom_ι_of_cover U hU hcover k
  have hF (k : Fin N) : (F k).IsQuasicoherent := by
    have _ := isQuasicoherent_restrictFunctor (U k).ι M
    infer_instance
  refine ⟨⨁ F, biproduct.lift fun k ↦ (restrictAdjunction (U k).ι).unit.app M,
    isQuasicoherent_of_isColimit (K := Discrete.functor F) (fun j ↦ hF j.as)
      (biproduct.isColimit F), ⟨fun {T} a b hab ↦ ?_⟩, fun q ↦ ?_, fun q ↦ ?_⟩
  · ext W t
    refine TopCat.Sheaf.eq_of_locally_eq' (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat X)
      (fun k ↦ (U k).ι ''ᵁ ((U k).ι ⁻¹ᵁ W)) W (fun k ↦ homOfLE ((U k).ι.image_preimage_le W))
      ?_ _ _ fun k ↦ ?_
    · intro x hx
      have hx' : x ∈ ⨆ k, U k := hcover.symm ▸ trivial
      obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hx'
      refine Opens.mem_iSup.mpr ⟨k, ?_⟩
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact ⟨hk, hx⟩
    · have := congrArg (fun φ ↦ (φ ≫ biproduct.π F k).app W t) hab
      simp only [Category.assoc, biproduct.lift_π, Scheme.Modules.Hom.comp_app,
        restrictAdjunction_unit_app_app] at this
      exact this
  · let U' : ULift.{u} (Fin N) → X.Opens := fun i ↦ U i.down
    have hU' : ∀ s : Finset (ULift.{u} (Fin N)), s.Nonempty → IsAffineOpen (s.inf U') :=
      fun s hs ↦ by
        have heq : s.inf U' = (s.image ULift.down).inf U := by
          rw [Finset.inf_image]; rfl
        rw [heq]
        exact hU _ (hs.image ULift.down)
    have hcover' : ⨆ i, U' i = ⊤ := by
      ext x
      simp only [SetLike.mem_coe, Opens.mem_iSup, Opens.mem_top, iff_true, U']
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcover.symm ▸ trivial : x ∈ ⨆ i, U i)
      exact ⟨ULift.up i, hi⟩
    have hzero (k : Fin N) : IsZero ((cohomologyFunctor X (q + 1)).obj (F k)) := by
      have hUk : IsAffineOpen (U k) := by simpa using hU {k} (by simp)
      have _ : IsAffine (U k).toScheme := hUk
      have _ := isQuasicoherent_restrictFunctor (U k).ι M
      have hU'pre := (U k).ι.isAffineOpen_finset_inf_preimage hU'
      have hcov'pre := (U k).ι.iSup_preimage_eq_top hcover'
      let e_k : AddCommGrpCat.of (Cohomology (F k) (q + 1)) ≅
          AddCommGrpCat.of (Cohomology ((restrictFunctor (U k).ι).obj M) (q + 1)) :=
        (homologyCechComplexIsoCohomology U' hU' hcover' (F k) (q + 1)).symm ≪≫
        HomologicalComplex.homologyMapIso
          (TauCeti.CategoryTheory.cechComplexCompIso (Opens.map (U k).ι.base) U'
            ((SheafOfModules.toSheaf (U k).toScheme.ringCatSheaf).obj
              ((restrictFunctor (U k).ι).obj M)).obj
            fun _ _ ↦ inferInstance).symm (q + 1) ≪≫
        homologyCechComplexIsoCohomology (fun i ↦ (U k).ι ⁻¹ᵁ U' i) hU'pre hcov'pre
          ((restrictFunctor (U k).ι).obj M) (q + 1)
      have hsub : Subsingleton (Cohomology (F k) (q + 1)) :=
        e_k.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr
          (subsingleton_cohomology_succ_of_isAffine _ q)
      exact @AddCommGrpCat.isZero_of_subsingleton _ hsub
    refine AddCommGrpCat.subsingleton_of_isZero (G := (cohomologyFunctor X (q + 1)).obj (⨁ F)) ?_
    rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← biproduct.total,
      Functor.map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [CategoryTheory.Functor.map_comp, (hzero k).eq_of_tgt ((cohomologyFunctor X (q + 1)).map
      (biproduct.π F k)) 0, zero_comp]
  · refine ⟨fun x y ↦ ?_⟩
    have hzero : ∀ z : (orderedCech R U (⨁ F)).cohom (q + 1), z = 0 := by
      intro z
      have htot : (𝟙 (⨁ F) : (⨁ F) ⟶ (⨁ F)) = ∑ k : Fin N, biproduct.π F k ≫ biproduct.ι F k :=
        (biproduct.total (f := F)).symm
      have hid : BoundedComplex.cohomMap (orderedCechMap R U (𝟙 (⨁ F))) (q + 1) z = z := by
        rw [orderedCechMap_id, BoundedComplex.cohomMap_id, LinearMap.id_apply]
      have hadd : ∀ (s : Finset (Fin N)) (f : Fin N → ((⨁ F) ⟶ (⨁ F))),
          BoundedComplex.cohomMap (orderedCechMap R U (∑ k ∈ s, f k)) (q + 1) z =
            ∑ k ∈ s, BoundedComplex.cohomMap (orderedCechMap R U (f k)) (q + 1) z := by
        intro s f
        obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        induction s using Finset.cons_induction with
        | empty =>
          simp only [Finset.sum_empty]
          have h0_eq : (orderedCechMap R U (0 : (⨁ F) ⟶ (⨁ F))).f (q + 1) c = 0 :=
            funext fun _ ↦ rfl
          have h0 : (⟨(orderedCechMap R U (0 : (⨁ F) ⟶ (⨁ F))).f (q + 1) c, by
              rw [LinearMap.mem_ker, h0_eq, map_zero]⟩ :
              LinearMap.ker ((orderedCech R U (⨁ F)).d (q + 1))) = 0 :=
            Subtype.ext h0_eq
          change Submodule.Quotient.mk (p := (orderedCech R U (⨁ F)).bdry (q + 1))
            ⟨(orderedCechMap R U (0 : (⨁ F) ⟶ (⨁ F))).f (q + 1) c, _⟩ = 0
          rw [h0, Submodule.Quotient.mk_zero]
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, ← ih]
          rfl
      rw [← hid, htot, hadd]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [orderedCechMap_comp, BoundedComplex.cohomMap_comp, LinearMap.comp_apply]
      have _ : Subsingleton ((orderedCech R U (F k)).cohom (q + 1)) :=
        subsingleton_orderedCech_cohom_pushforward_restrict R U M k q
      rw [Subsingleton.elim (BoundedComplex.cohomMap (orderedCechMap R U (biproduct.π F k))
        (q + 1) z) 0, map_zero]
    rw [hzero x, hzero y]

/-- **Ordered Čech cohomology agrees with sheaf cohomology**: for a finite open cover `U` of `X`
whose nonempty finite intersections are affine, the `q`-th cohomology of `orderedCech R U M` is
`R`-linearly equivalent to `Cohomology M q` for every quasi-coherent sheaf `M`. -/
theorem orderedCech_cohom_equiv_cohomology {N : ℕ} (U : Fin N → X.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤) :
    ∀ (q : ℕ) (M : X.Modules) [M.IsQuasicoherent],
      Nonempty ((orderedCech R U M).cohom q ≃ₗ[R] Cohomology M q) := by
  intro q
  induction q with
  | zero =>
    intro M _
    exact ⟨orderedCechZeroEquiv R U hcover M⟩
  | succ q ih =>
    intro M _
    obtain ⟨I, i, _, _, hI_coh, hI_cech⟩ := exists_acyclic_embedding R U hU hcover M
    let S : ShortComplex X.Modules := ShortComplex.cokernelSequence i
    have hS : S.ShortExact := TauCeti.cokernelSequence_shortExact i
    have _ : S.X₁.IsQuasicoherent := ‹M.IsQuasicoherent›
    have _ : S.X₂.IsQuasicoherent := ‹I.IsQuasicoherent›
    have _ : S.X₃.IsQuasicoherent := Scheme.Modules.isQuasicoherent_cokernel i
    obtain ⟨hf, hg, hex⟩ := orderedCech_shortExact R U hU hS
    cases q with
    | zero =>
      -- Compare both `H¹(M)` with `H⁰(Q) / im(H⁰(I) → H⁰(Q))` using naturality of `H⁰`.
      let δC := BoundedComplex.connectHom hf hg hex 0
      let δS := cohomologyδBaseLinear R X hS 0 1 rfl
      have hδC_surj : Function.Surjective δC := fun y ↦ by
        have h0 : BoundedComplex.cohomMap (orderedCechMap R U S.f) 1 y = 0 :=
          @Subsingleton.elim _ (hI_cech 0) _ _
        exact (BoundedComplex.exact_connectHom_cohomMap hf hg hex 0 y).mp h0
      have hδS_surj : Function.Surjective δS := fun y ↦ by
        have h0 : cohomologyMapBaseLinear R X S.f 1 y = 0 :=
          @Subsingleton.elim _ (hI_coh 0) _ _
        have h0' : cohomologyMap S.f 1 y = 0 := by
          simpa only [coe_cohomologyMapBaseLinear] using h0
        obtain ⟨a, ha⟩ := (exact_cohomologyδ_cohomologyMap hS 0 1 rfl y).mp h0'
        exact ⟨a, by simpa only [δS, cohomologyδBaseLinear_apply] using ha⟩
      have hkerC : LinearMap.ker δC =
          LinearMap.range (BoundedComplex.cohomMap (orderedCechMap R U S.g) 0) := by
        ext x
        exact BoundedComplex.exact_cohomMap_connectHom hf hg hex 0 x
      have hkerS : LinearMap.ker δS = LinearMap.range (cohomologyMapBaseLinear R X S.g 0) := by
        ext x
        exact exact_cohomologyMapBaseLinear_cohomologyδBaseLinear R X hS 0 x
      let eC : ((orderedCech R U S.X₃).cohom 0 ⧸ LinearMap.ker δC) ≃ₗ[R]
          (orderedCech R U M).cohom 1 :=
        LinearMap.quotKerEquivOfSurjective δC hδC_surj
      let eS : (Cohomology S.X₃ 0 ⧸ LinearMap.ker δS) ≃ₗ[R] Cohomology M 1 :=
        LinearMap.quotKerEquivOfSurjective δS hδS_surj
      let e0Q := orderedCechZeroEquiv R U hcover S.X₃
      let e0I := orderedCechZeroEquiv R U hcover S.X₂
      have hmap : Submodule.map e0Q.toLinearMap (LinearMap.ker δC) = LinearMap.ker δS := by
        rw [hkerC, hkerS]
        ext y
        simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_coe]
        constructor
        · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
          exact ⟨e0I z, (orderedCechZeroEquiv_naturality R U hcover S.g z).symm⟩
        · rintro ⟨w, rfl⟩
          refine ⟨BoundedComplex.cohomMap (orderedCechMap R U S.g) 0 (e0I.symm w),
            ⟨e0I.symm w, rfl⟩, ?_⟩
          dsimp only [e0Q, e0I]
          rw [orderedCechZeroEquiv_naturality R U hcover S.g, LinearEquiv.apply_symm_apply]
      let eQuot : ((orderedCech R U S.X₃).cohom 0 ⧸ LinearMap.ker δC) ≃ₗ[R]
          (Cohomology S.X₃ 0 ⧸ LinearMap.ker δS) :=
        Submodule.Quotient.equiv (LinearMap.ker δC) (LinearMap.ker δS) e0Q hmap
      exact ⟨(eC.symm.trans eQuot).trans eS⟩
    | succ q =>
      -- Dimension shift: both connecting maps `H^{q+1}(Q) → H^{q+2}(M)` are bijective.
      let δC := BoundedComplex.connectHom hf hg hex (q + 1)
      let δS := cohomologyδBaseLinear R X hS (q + 1) (q + 2) rfl
      have hδC_bij : Function.Bijective δC := by
        constructor
        · intro x₁ x₂ h
          have hsub : δC (x₁ - x₂) = 0 := by rw [map_sub, h, sub_self]
          obtain ⟨z, hz⟩ := (BoundedComplex.exact_cohomMap_connectHom hf hg hex (q + 1) _).mp hsub
          have hz0 : z = 0 := @Subsingleton.elim _ (hI_cech q) z 0
          rw [hz0, map_zero] at hz
          exact sub_eq_zero.mp hz.symm
        · intro y
          have h0 : BoundedComplex.cohomMap (orderedCechMap R U S.f) (q + 2) y = 0 :=
            @Subsingleton.elim _ (hI_cech (q + 1)) _ _
          exact (BoundedComplex.exact_connectHom_cohomMap hf hg hex (q + 1) y).mp h0
      have hδS_bij : Function.Bijective δS := by
        simpa only [δS, coe_cohomologyδBaseLinear] using
          cohomologyδ_bijective hS (q + 1) (q + 2) rfl (hI_coh q) (hI_coh (q + 1))
      obtain ⟨eQ⟩ := ih S.X₃
      exact ⟨((LinearEquiv.ofBijective δC hδC_bij).symm.trans eQ).trans
        (LinearEquiv.ofBijective δS hδS_bij)⟩

/-! ### Flatness and Base Change of Ordered Čech Complexes -/

/-- If `M` is quasi-coherent with stalks flat over `R` on each `U i`, then every term of
`orderedCech R U M` is a flat `R`-module. -/
theorem orderedCech_flat_of_flat_stalk {N : ℕ} (U : Fin N → X.Opens) (M : X.Modules)
    [M.IsQuasicoherent]
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hM : ∀ (i : Fin N) (x : U i), Module.Flat R (M.presheaf.stalk x)) (q : ℕ) :
    Module.Flat R ((orderedCech R U M).obj q) := by
  have _ : ∀ α : Simplex N q, Module.Flat R (secMod R M (openInter U α)) := fun α ↦ by
    have hα : IsAffineOpen (openInter U α) := isAffineOpen_openInter U hU α
    have hle : openInter U α ≤ U (α.1 0) :=
      Finset.inf_le (f := fun j ↦ U (α.1 j)) (Finset.mem_univ 0)
    exact flat_sections_of_flat_stalk R M hα fun x ↦ hM (α.1 0) ⟨x.1, hle x.2⟩
  exact Module.Flat.pi

end OrderedCechDef

section OrderedCechBaseChange

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
  {g : Y ⟶ X}

private def openBaseChangeEquiv
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (M : X.Modules) [M.IsQuasicoherent] {W : X.Opens} (hW : IsAffineOpen W) :
    (R' ⊗[R] secMod R M W) ≃ₗ[R'] secMod R' ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ W) :=
  let M_R : ModuleCat.{u} R := ((sectionsBasePresheafFunctor R).obj M).obj (op W)
  let e1 : ModuleCat.of R' (R' ⊗[R] M_R) ≅
      (ModuleCat.extendScalars (algebraMap R R')).obj M_R :=
    (ModuleCat.extendScalarsAlgebraMapIso M_R).symm
  let e2 : (ModuleCat.extendScalars (algebraMap R R')).obj M_R ≅
      ((sectionsBasePresheafFunctor R').obj ((Scheme.Modules.pullback g).obj M)).obj
        (op (g ⁻¹ᵁ W)) :=
    @asIso _ _ _ _ ((sectionsPullbackExtend H.toCommSq M).app (op W))
      (isIso_sectionsPullbackExtend_app H M hW)
  (e1 ≪≫ e2).toLinearEquiv

private lemma openBaseChangeEquiv_naturality
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (M : X.Modules) [M.IsQuasicoherent]
    {W₁ W₂ : X.Opens} (hW₁ : IsAffineOpen W₁) (hW₂ : IsAffineOpen W₂) (hle : W₁ ≤ W₂)
    (z : R' ⊗[R] secMod R M W₂) :
    (((sectionsBasePresheafFunctor R').obj ((Scheme.Modules.pullback g).obj M)).map
        (homOfLE (Scheme.Hom.preimage_mono g hle)).op).hom
        (openBaseChangeEquiv H M hW₂ z) =
      openBaseChangeEquiv H M hW₁
        (LinearMap.baseChange R'
          ((((sectionsBasePresheafFunctor R).obj M).map (homOfLE hle).op).hom) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s m =>
    let M₁ : ModuleCat.{u} R := ((sectionsBasePresheafFunctor R).obj M).obj (op W₁)
    let M₂ : ModuleCat.{u} R := ((sectionsBasePresheafFunctor R).obj M).obj (op W₂)
    let f : M₂ ⟶ M₁ := ((sectionsBasePresheafFunctor R).obj M).map (homOfLE hle).op
    let x := (ModuleCat.extendScalarsAlgebraMapIso (S := R') M₂).inv (s ⊗ₜ[R] m)
    have hnat := congrArg (fun φ ↦ φ.hom x)
      ((sectionsPullbackExtend H.toCommSq M).naturality (homOfLE hle).op)
    have hfx : ((ModuleCat.extendScalars (algebraMap R R')).map f).hom x =
        (ModuleCat.extendScalarsAlgebraMapIso (S := R') M₁).inv (s ⊗ₜ[R] f.hom m) :=
      (congrArg ((ModuleCat.extendScalars (algebraMap R R')).map f).hom
          (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul (S := R') M₂ s m)).trans
        ((ModuleCat.ExtendScalars.map_tmul (f := algebraMap R R') f s m).trans
          (ModuleCat.extendScalarsAlgebraMapIso_inv_tmul (S := R') M₁ s (f.hom m)).symm)
    rw [LinearMap.baseChange_tmul]
    change (((sectionsBasePresheafFunctor R').obj ((Scheme.Modules.pullback g).obj M)).map
        (homOfLE (Scheme.Hom.preimage_mono g hle)).op).hom
        (((sectionsPullbackExtend H.toCommSq M).app (op W₂)).hom x) =
      ((sectionsPullbackExtend H.toCommSq M).app (op W₁)).hom
        ((ModuleCat.extendScalarsAlgebraMapIso (S := R') M₁).inv (s ⊗ₜ[R] f.hom m))
    rw [← hfx]
    exact hnat.symm
  | add z₁ z₂ hz₁ hz₂ =>
    rw [map_add, map_add, map_add, map_add, hz₁, hz₂]

/-- **Arbitrary base change of the ordered Čech complex**: along any pullback square
`Y = X ×_R R'`, `(orderedCech R U M).baseChange R'` has cohomology `R'`-linearly equivalent to the
ordered Čech cohomology of `g^* M` on `g⁻¹ U`. -/
theorem orderedCech_baseChange_equiv
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    {N : ℕ} (U : Fin N → X.Opens) (M : X.Modules) [M.IsQuasicoherent]
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U)) (q : ℕ) :
    Nonempty (((orderedCech R U M).baseChange R').cohom q ≃ₗ[R']
      (orderedCech R' (fun i ↦ g ⁻¹ᵁ U i) ((Scheme.Modules.pullback g).obj M)).cohom q) := by
  let U' : Fin N → Y.Opens := fun i ↦ g ⁻¹ᵁ U i
  let M' : Y.Modules := (Scheme.Modules.pullback g).obj M
  let eqEquiv (m : ℕ) (α : Simplex N m) :
      secMod R' M' (g ⁻¹ᵁ openInter U α) ≃ₗ[R'] secMod R' M' (openInter U' α) :=
    { toFun := (((sectionsBasePresheafFunctor R').obj M').map
        (eqToHom (openInter_preimage g U α)).op).hom
      invFun := (((sectionsBasePresheafFunctor R').obj M').map
        (eqToHom (openInter_preimage g U α).symm).op).hom
      map_add' := map_add _
      map_smul' := LinearMap.map_smul _
      left_inv := fun x ↦ by
        change (((sectionsBasePresheafFunctor R').obj M').map
            (eqToHom (openInter_preimage g U α)).op ≫
          ((sectionsBasePresheafFunctor R').obj M').map
            (eqToHom (openInter_preimage g U α).symm).op).hom x = x
        rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id]
        exact congrArg (fun g ↦ g.hom x) (((sectionsBasePresheafFunctor R').obj M').map_id _)
      right_inv := fun x ↦ by
        change (((sectionsBasePresheafFunctor R').obj M').map
            (eqToHom (openInter_preimage g U α).symm).op ≫
          ((sectionsBasePresheafFunctor R').obj M').map
            (eqToHom (openInter_preimage g U α)).op).hom x = x
        rw [← Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id]
        exact congrArg (fun g ↦ g.hom x) (((sectionsBasePresheafFunctor R').obj M').map_id _) }
  let degEquiv (m : ℕ) : ((orderedCech R U M).baseChange R').obj m ≃ₗ[R']
      (orderedCech R' U' M').obj m :=
    (TensorProduct.piRight R R' R' (fun α : Simplex N m ↦ secMod R M (openInter U α))).trans
      (LinearEquiv.piCongrRight fun α ↦
        (openBaseChangeEquiv H M (isAffineOpen_openInter U hU α)).trans (eqEquiv m α))
  let φ : BoundedComplex.Hom ((orderedCech R U M).baseChange R') (orderedCech R' U' M') :=
    { f := fun m ↦ (degEquiv m).toLinearMap
      comm := fun m z ↦ by
        have hcompM' : ∀ {W₁ W₂ W₃ : Y.Opens} (f₁ : W₁ ⟶ W₂) (f₂ : W₂ ⟶ W₃)
            (x : secMod R' M' W₃),
            (((sectionsBasePresheafFunctor R').obj M').map f₁.op).hom
              ((((sectionsBasePresheafFunctor R').obj M').map f₂.op).hom x) =
              (((sectionsBasePresheafFunctor R').obj M').map (f₁ ≫ f₂).op).hom x :=
          fun f₁ f₂ x ↦ congrArg (fun g ↦ g.hom x)
            (((sectionsBasePresheafFunctor R').obj M').map_comp f₂.op f₁.op).symm
        induction z using TensorProduct.inductionOn with
        | tmul s c =>
          funext β
          change ∑ j : Fin (m + 2), (-1 : ℤ) ^ j.1 •
              (((sectionsBasePresheafFunctor R').obj M').map
                (homOfLE (openInter_le_face U' β j)).op).hom
                ((((sectionsBasePresheafFunctor R').obj M').map
                  (eqToHom (openInter_preimage g U (β.face j))).op).hom
                  (openBaseChangeEquiv H M (isAffineOpen_openInter U hU (β.face j))
                    (s ⊗ₜ[R] c (β.face j)))) =
            (((sectionsBasePresheafFunctor R').obj M').map
              (eqToHom (openInter_preimage g U β)).op).hom
              (openBaseChangeEquiv H M (isAffineOpen_openInter U hU β)
                (s ⊗ₜ[R] ∑ j : Fin (m + 2), (-1 : ℤ) ^ j.1 •
                  ((((sectionsBasePresheafFunctor R).obj M).map
                    (homOfLE (openInter_le_face U β j)).op).hom (c (β.face j)))))
          rw [TensorProduct.tmul_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [TensorProduct.tmul_smul, map_zsmul, map_zsmul]
          congr 1
          have hnat := openBaseChangeEquiv_naturality H M
            (isAffineOpen_openInter U hU β) (isAffineOpen_openInter U hU (β.face j))
            (openInter_le_face U β j) (s ⊗ₜ[R] c (β.face j))
          rw [LinearMap.baseChange_tmul] at hnat
          rw [← hnat, hcompM', hcompM']
          rfl
        | add z₁ z₂ hz₁ hz₂ =>
          let a : ((orderedCech R U M).baseChange R').obj m := z₁
          let b : ((orderedCech R U M).baseChange R').obj m := z₂
          change (orderedCech R' U' M').d m ((degEquiv m) (a + b)) =
            (degEquiv (m + 1)) (((orderedCech R U M).baseChange R').d m (a + b))
          rw [map_add, map_add, map_add, map_add]
          exact congrArg₂ (· + ·) hz₁ hz₂ }
  have hbij : BoundedComplex.IsQuasiIso φ := by
    intro m
    let ψ : BoundedComplex.Hom (orderedCech R' U' M') ((orderedCech R U M).baseChange R') :=
      { f := fun k ↦ (degEquiv k).symm.toLinearMap
        comm := fun k y ↦ by
          apply (degEquiv (k + 1)).injective
          change φ.f (k + 1) (((orderedCech R U M).baseChange R').d k ((degEquiv k).symm y)) =
            φ.f (k + 1) ((degEquiv (k + 1)).symm ((orderedCech R' U' M').d k y))
          rw [← φ.comm k]
          dsimp only [φ]
          simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] }
    have hcomp1 : BoundedComplex.cohomMap φ m ∘ₗ BoundedComplex.cohomMap ψ m = LinearMap.id := by
      rw [← BoundedComplex.cohomMap_comp]
      have h1 : φ.comp ψ = BoundedComplex.Hom.id _ := by
        cases h : φ.comp ψ
        congr; funext k; apply LinearMap.ext; intro y
        have hy := congrArg (fun a ↦ a.f k y) h
        rw [← hy]
        exact (degEquiv k).apply_symm_apply y
      rw [h1, BoundedComplex.cohomMap_id]
    have hcomp2 : BoundedComplex.cohomMap ψ m ∘ₗ BoundedComplex.cohomMap φ m = LinearMap.id := by
      rw [← BoundedComplex.cohomMap_comp]
      have h2 : ψ.comp φ = BoundedComplex.Hom.id _ := by
        cases h : ψ.comp φ
        congr; funext k; apply LinearMap.ext; intro y
        have hy := congrArg (fun a ↦ a.f k y) h
        rw [← hy]
        exact (degEquiv k).symm_apply_apply y
      rw [h2, BoundedComplex.cohomMap_id]
    refine ⟨fun x₁ x₂ h ↦ ?_, fun y ↦ ⟨BoundedComplex.cohomMap ψ m y, ?_⟩⟩
    · have h1 := congrArg (fun f : _ →ₗ[R'] _ ↦ f x₁) hcomp2
      have h2 := congrArg (fun f : _ →ₗ[R'] _ ↦ f x₂) hcomp2
      rw [LinearMap.comp_apply, LinearMap.id_apply] at h1 h2
      rw [← h1, h, h2]
    · simpa [LinearMap.comp_apply] using congrArg (fun f : _ →ₗ[R'] _ ↦ f y) hcomp1
  exact ⟨LinearEquiv.ofBijective (BoundedComplex.cohomMap φ q) (hbij q)⟩

/-- **Cohomology and base change for sheaves with flat stalks and finite free cohomology**:
if `M` is quasi-coherent with stalks flat over `R` on a finite cover `U` with affine nonempty
finite intersections and every `Cohomology M q` is finite free of rank `d q` over `R`, then for
every `R`-algebra `R'` the pullback `g^* M` on `Y = X ×_R R'` has `Cohomology (g^* M) q` finite
free of the same rank `d q` over `R'`. -/
theorem cohomology_baseChange_free_equiv
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    {N : ℕ} (U : Fin N → X.Opens) (M : X.Modules) [M.IsQuasicoherent]
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤)
    (hflat : ∀ (i : Fin N) (x : U i), Module.Flat R (M.presheaf.stalk x))
    (d : ℕ → ℕ) (hfree : ∀ q, Nonempty (Cohomology M q ≃ₗ[R] (Fin (d q) → R))) :
    ∀ q, Nonempty (Cohomology ((Scheme.Modules.pullback g).obj M) q ≃ₗ[R'] (Fin (d q) → R')) := by
  have hC_flat : ∀ q, Module.Flat R ((orderedCech R U M).obj q) :=
    orderedCech_flat_of_flat_stalk R U M hU hflat
  have hC_free : ∀ q, Nonempty ((orderedCech R U M).cohom q ≃ₗ[R] (Fin (d q) → R)) := fun q ↦ by
    obtain ⟨e1⟩ := orderedCech_cohom_equiv_cohomology R U hU hcover q M
    obtain ⟨e2⟩ := hfree q
    exact ⟨e1.trans e2⟩
  have hBC :=
    BoundedComplex.nonempty_cohom_baseChange_equiv (orderedCech R U M) hC_flat d hC_free R'
  let U' : Fin N → Y.Opens := fun i ↦ g ⁻¹ᵁ U i
  have hU' : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U') := fun s hs ↦ by
    have heq : s.inf U' = g ⁻¹ᵁ (s.inf U) := by
      ext y; simp [U']
    rw [heq]
    have _ : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
    exact (hU s hs).preimage g
  have hcover' : ⨆ i, U' i = ⊤ := by
    ext y
    simp only [SetLike.mem_coe, Opens.mem_iSup, Opens.mem_top, iff_true, U']
    have hy : g.base y ∈ ⨆ i, U i := hcover.symm ▸ trivial
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
    exact ⟨i, hi⟩
  intro q
  obtain ⟨e1⟩ := orderedCech_cohom_equiv_cohomology R' U' hU' hcover' q
    ((Scheme.Modules.pullback g).obj M)
  obtain ⟨e2⟩ := orderedCech_baseChange_equiv H U M hU q
  obtain ⟨e3⟩ := hBC q
  exact ⟨(e1.symm.trans e2.symm).trans e3⟩

/-- If `M` satisfies the hypotheses of `cohomology_baseChange_free_equiv` and `Cohomology (g^* M) q`
vanishes for some nontrivial base change `R'`, then `Cohomology M q` already vanishes over `R`. -/
theorem subsingleton_cohomology_of_baseChange_free [Nontrivial R']
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    {N : ℕ} (U : Fin N → X.Opens) (M : X.Modules) [M.IsQuasicoherent]
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤)
    (hflat : ∀ (i : Fin N) (x : U i), Module.Flat R (M.presheaf.stalk x))
    (d : ℕ → ℕ) (hfree : ∀ k, Nonempty (Cohomology M k ≃ₗ[R] (Fin (d k) → R)))
    {q : ℕ} [Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj M) q)] :
    Subsingleton (Cohomology M q) := by
  obtain ⟨e'⟩ := cohomology_baseChange_free_equiv H U M hU hcover hflat d hfree q
  obtain ⟨e⟩ := hfree q
  have hsub' : Subsingleton (Fin (d q) → R') := e'.symm.toEquiv.subsingleton_congr.mpr inferInstance
  have hd0 : d q = 0 := by
    by_contra hne
    have hpos : 0 < d q := Nat.pos_of_ne_zero hne
    have h01 : (fun _ : Fin (d q) ↦ (0 : R')) = (fun _ ↦ (1 : R')) :=
      @Subsingleton.elim _ hsub' _ _
    exact zero_ne_one (congrFun h01 ⟨0, hpos⟩)
  have _ : IsEmpty (Fin (d q)) := by rw [hd0]; exact inferInstance
  exact e.toEquiv.subsingleton_congr.mpr inferInstance

end OrderedCechBaseChange

end AlgebraicGeometry
