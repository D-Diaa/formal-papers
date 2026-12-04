module

public import PaperLib.AlgebraicTopology.Homotopy.TaylorTower
public import PaperLib.CategoryTheory.HigherToposAlgebra.StableCategory.Basic
public import Mathlib.CategoryTheory.SingleObj

/-!
# Goodwillie Functor Calculus, Symmetric Derivatives, and Quasicategorical Cubes

This module provides algebraic symmetric-group-equivariant Goodwillie derivatives and
quasicategorical Goodwillie calculus definitions under standard Lean axioms:

1. **Re-exported cubical excision and Taylor-tower foundations**: `Cube`, `IsCartesianCube`,
   `IsCocartesianCube`, `IsStronglyCocartesianCube`, `IsExcisive`, `IsReducedFunctor`,
   `crossEffect`, `goodwillieStep`, `taylorApprox`, `IsHomogeneous`, `homogeneousLayer`,
   `tensorSquareFunctor`, and all hierarchy, closure, universality, homogeneity, and quadratic
   benchmark theorems from `ExcisionCube` and `TaylorTower`.
2. **Symmetric-group-equivariant Goodwillie derivatives** (`goodwillieDerivative`): for every
   functor `F : C ⥤ D` and unit/sphere object `S : C`, the `n`-th derivative functor
   `SingleObj (Equiv.Perm (Fin n)) ⥤ D` acting by coordinate permutations on
   `crossEffect n (taylorApprox n F) (fun _ ↦ S)`, together with degree-vanishing for `m`-excisive
   functors (`m < n`) and non-trivial $\Sigma_2$-flip action on `tensorSquareFunctor R`.
3. **Quasicategorical Goodwillie calculus carriers**: quasicategorical cubes (`InftyCube`),
   strongly coCartesian and Cartesian cubes (`IsStronglyCocartesianInftyCube`,
   `IsCartesianInftyCube`), excisive, reduced, finitary, and `n`-homogeneous functors, finitary
   `n`-homogeneous spectrum-valued functors (`finitaryHomogeneousSpectraInfty n`), and
   $\Sigma_n$-spectra (`symmetricSpectraInfty n`).

## References

* T. G. Goodwillie, *Calculus II: Analytic functors*, K-Theory 5 (1991/92), no. 4, 295–332.
* T. G. Goodwillie, *Calculus III: Taylor series*, Geom. Topol. 7 (2003), 645–711.
* B. Johnson and R. McCarthy, *Derivatives of functors of additive categories*, Trans. Amer. Math.
  Soc. 356 (2004), no. 2, 757–803.
* J. Lurie, *Higher Algebra*, 2017, §6.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Finset Opposite Simplicial MonoidalCategory

namespace GoodwillieCalculus

universe v₁ v₂ u₁ u₂ u

attribute [local instance] CategoryTheory.Limits.HasFiniteBiproducts.of_hasFiniteProducts

/-! ### 1. Symmetric-Group-Equivariant Goodwillie Derivatives on Additive/Abelian Categories -/

section AlgebraicDerivatives

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasFiniteBiproducts C]
variable {D : Type u₂} [Category.{v₂} D] [Abelian D]

/-- Coordinate-permutation leg induced by $\sigma \in \Sigma_n$ on each summand of the diagonal
`n`-cube top vertex $0 \oplus S^{\oplus n}$. -/
def permCubeLeg (n : ℕ) (S : C) (σ : Equiv.Perm (Fin n))
    (o : SplitCubeIdx (Finset.univ : Finset (Fin n))) :
    splitCubeSummand (canonicalZeroObj C) (fun _ : Fin n ↦ S) o.1 ⟶
      splitCubeObj (canonicalZeroObj C) (fun _ : Fin n ↦ S) Finset.univ :=
  match o with
  | ⟨none, _⟩ => 0
  | ⟨some i, _⟩ =>
      biproduct.ι
        (fun o' : SplitCubeIdx (Finset.univ : Finset (Fin n)) ↦
          splitCubeSummand (canonicalZeroObj C) (fun _ : Fin n ↦ S) o'.1)
        ⟨some (σ i), fun a _ ↦ Finset.mem_univ a⟩

@[simp]
private theorem permCubeLeg_some (n : ℕ) (S : C) (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (ho : ∀ a : Fin n, (some i : Option (Fin n)) = some a → a ∈ (Finset.univ : Finset (Fin n))) :
    permCubeLeg n S σ ⟨some i, ho⟩ =
      biproduct.ι
        (fun o' : SplitCubeIdx (Finset.univ : Finset (Fin n)) ↦
          splitCubeSummand (canonicalZeroObj C) (fun _ : Fin n ↦ S) o'.1)
        ⟨some (σ i), fun a _ ↦ Finset.mem_univ a⟩ :=
  rfl

/-- Coordinate-permutation endomorphism induced by $\sigma \in \Sigma_n$ on the diagonal `n`-cube
top vertex $0 \oplus S^{\oplus n}$. -/
def permCubeMap (n : ℕ) (S : C) (σ : Equiv.Perm (Fin n)) :
    splitCubeObj (canonicalZeroObj C) (fun _ : Fin n ↦ S) Finset.univ ⟶
      splitCubeObj (canonicalZeroObj C) (fun _ : Fin n ↦ S) Finset.univ :=
  biproduct.desc (permCubeLeg n S σ)

@[simp]
theorem permCubeMap_one (n : ℕ) (S : C) : permCubeMap n S 1 = 𝟙 _ := by
  refine biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ ?_
  cases o with
  | none => exact (isZero_canonicalZeroObj C).eq_of_src _ _
  | some i =>
    rw [permCubeMap, biproduct.ι_desc, Category.comp_id]
    rfl

@[reassoc]
theorem permCubeMap_mul (n : ℕ) (S : C) (σ τ : Equiv.Perm (Fin n)) :
    permCubeMap n S (τ * σ) = permCubeMap n S σ ≫ permCubeMap n S τ := by
  refine biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ ?_
  cases o with
  | none => exact (isZero_canonicalZeroObj C).eq_of_src _ _
  | some i =>
    rw [permCubeMap, permCubeMap, permCubeMap, biproduct.ι_desc, biproduct.ι_desc_assoc]
    dsimp only [permCubeLeg]
    rw [biproduct.ι_desc]
    rfl

@[reassoc]
private theorem permCubeMap_splitRetEndo_erase (n : ℕ) (S : C) (σ : Equiv.Perm (Fin n))
    (r : Fin n) :
    permCubeMap n S σ ≫
      splitRetEndo (canonicalZeroObj C) (fun _ : Fin n ↦ S) (Finset.univ.erase r) =
      splitRetEndo (canonicalZeroObj C) (fun _ : Fin n ↦ S) (Finset.univ.erase (σ.symm r)) ≫
        permCubeMap n S σ := by
  refine biproduct.hom_ext' _ _ fun ⟨o, ho⟩ ↦ ?_
  cases o with
  | none => exact (isZero_canonicalZeroObj C).eq_of_src _ _
  | some i =>
    dsimp only [permCubeMap, splitRetEndo_def, splitProj_def, splitIncl_def]
    simp only [Category.assoc]
    rw [biproduct.ι_desc_assoc, permCubeLeg_some, biproduct.ι_desc_assoc, biproduct.ι_desc_assoc]
    by_cases hir : σ i = r
    · have hnot1 : ¬ ∀ a : Fin n, (some (σ i) : Option (Fin n)) = some a →
          a ∈ Finset.univ.erase r := fun h ↦
        Finset.notMem_erase r Finset.univ (hir ▸ h (σ i) rfl)
      have hisym : i = σ.symm r := (Equiv.eq_symm_apply σ).mpr hir
      have hnot2 : ¬ ∀ a : Fin n, (some i : Option (Fin n)) = some a →
          a ∈ Finset.univ.erase (σ.symm r) := fun h ↦
        Finset.notMem_erase (σ.symm r) Finset.univ (hisym ▸ h i rfl)
      rw [dite_eq_right hnot1, zero_comp, dite_eq_right hnot2, zero_comp]
    · have hmem1 : ∀ a : Fin n, (some (σ i) : Option (Fin n)) = some a →
          a ∈ Finset.univ.erase r := by
        intro a ha; cases ha; exact Finset.mem_erase.mpr ⟨hir, Finset.mem_univ _⟩
      have hisym : i ≠ σ.symm r := fun h ↦ hir (by rw [h, Equiv.apply_symm_apply])
      have hmem2 : ∀ a : Fin n, (some i : Option (Fin n)) = some a →
          a ∈ Finset.univ.erase (σ.symm r) := by
        intro a ha; cases ha; exact Finset.mem_erase.mpr ⟨hisym, Finset.mem_univ _⟩
      rw [dite_eq_left hmem1, biproduct.ι_desc, dite_eq_left hmem2, biproduct.ι_desc_assoc,
        biproduct.ι_desc]
      rfl

@[reassoc]
private theorem crossEffectProjector_map_retEndo_erase (n : ℕ) (F : C ⥤ D) (B : Fin n → C)
    (r : Fin n) :
    crossEffectProjector n F B ≫
      F.map (splitRetEndo (canonicalZeroObj C) B (Finset.univ.erase r)) = 0 := by
  dsimp only [crossEffectProjector_def]
  suffices ∀ k : ℕ, r.1 < k → k ≤ n →
      prefixKillProd n (canonicalZeroObj C) B F k ≫
        F.map (splitRetEndo (canonicalZeroObj C) B (Finset.univ.erase r)) = 0 from
    this n r.2 le_rfl
  intro k hrk hkn
  induction k with
  | zero => omega
  | succ k ih =>
    dsimp only [prefixKillProd_succ, prefixKillProd_zero]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hrk) with hlt | rfl
    · split_ifs with hk_lt
      · have hcomm : (𝟙 _ - F.map (splitRetEndo (canonicalZeroObj C) B
            (Finset.univ.erase ⟨k, hk_lt⟩))) ≫
            F.map (splitRetEndo (canonicalZeroObj C) B (Finset.univ.erase r)) =
            F.map (splitRetEndo (canonicalZeroObj C) B (Finset.univ.erase r)) ≫
              (𝟙 _ - F.map (splitRetEndo (canonicalZeroObj C) B
                (Finset.univ.erase ⟨k, hk_lt⟩))) := by
          rw [Preadditive.sub_comp, Preadditive.comp_sub, Category.id_comp, Category.comp_id,
            ← F.map_comp, ← F.map_comp, splitRetEndo_comp, Finset.inter_comm, ← splitRetEndo_comp]
        rw [Category.assoc, hcomm, ← Category.assoc, ih hlt (Nat.le_of_succ_le hkn), zero_comp]
      · rw [Category.comp_id]; exact ih hlt (Nat.le_of_succ_le hkn)
    · rw [dite_eq_left r.2, Category.assoc, Preadditive.sub_comp, Category.id_comp,
        ← F.map_comp, splitRetEndo_comp, Finset.inter_self, sub_self, comp_zero]

@[reassoc]
private theorem map_retEndo_erase_crossEffectProjector (n : ℕ) (F : C ⥤ D) (B : Fin n → C)
    (r : Fin n) :
    F.map (splitRetEndo (canonicalZeroObj C) B (Finset.univ.erase r)) ≫
      crossEffectProjector n F B = 0 := by
  rw [crossEffectProjector_def, ← prefixKillProd_comm_map_retEndo]
  exact crossEffectProjector_map_retEndo_erase n F B r

@[simp, reassoc]
theorem crossEffectProjector_idem (n : ℕ) (F : C ⥤ D) (B : Fin n → C) :
    crossEffectProjector n F B ≫ crossEffectProjector n F B = crossEffectProjector n F B := by
  suffices ∀ k : ℕ, k ≤ n →
      crossEffectProjector n F B ≫ prefixKillProd n (canonicalZeroObj C) B F k =
        crossEffectProjector n F B from
    this n le_rfl
  intro k hkn
  induction k with
  | zero => simp [prefixKillProd_zero]
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_le hkn
    dsimp only [prefixKillProd_succ, prefixKillProd_zero]
    rw [dite_eq_left hk_lt, ← Category.assoc, ih (Nat.le_of_lt hk_lt), Preadditive.comp_sub,
      Category.comp_id, crossEffectProjector_map_retEndo_erase, sub_zero]

private theorem crossEffectProjector_telescope (n : ℕ) (F : C ⥤ D) (B : Fin n → C) :
    (∑ a : Fin n,
        prefixKillProd n (canonicalZeroObj C) B F a.1 ≫
          F.map (splitRetEndo (canonicalZeroObj C) B (Finset.univ.erase a))) +
      crossEffectProjector n F B = 𝟙 _ := by
  suffices h : ∀ k : ℕ, k ≤ n →
      (∑ j ∈ Finset.range k,
        if hj : j < n then
          prefixKillProd n (canonicalZeroObj C) B F j ≫
            F.map (splitRetEndo (canonicalZeroObj C) B (Finset.univ.erase ⟨j, hj⟩))
        else 0) + prefixKillProd n (canonicalZeroObj C) B F k = 𝟙 _ by
    have hn := h n le_rfl
    have hsum : (∑ j ∈ Finset.range n,
        if hj : j < n then
          prefixKillProd n (canonicalZeroObj C) B F j ≫
            F.map (splitRetEndo (canonicalZeroObj C) B (Finset.univ.erase ⟨j, hj⟩))
        else 0) =
        ∑ a : Fin n,
          prefixKillProd n (canonicalZeroObj C) B F a.1 ≫
            F.map (splitRetEndo (canonicalZeroObj C) B (Finset.univ.erase a)) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun a _ ↦ dite_eq_left a.2
    rwa [hsum] at hn
  intro k hk
  induction k with
  | zero => simp [prefixKillProd_zero]
  | succ k ih =>
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    rw [Finset.sum_range_succ, dite_eq_left hk_lt]
    dsimp only [prefixKillProd_succ, prefixKillProd_zero]
    rw [dite_eq_left hk_lt, Preadditive.comp_sub, Category.comp_id, ← ih (Nat.le_of_lt hk_lt)]
    abel

@[reassoc]
theorem crossEffectProjector_comm_permCubeMap (n : ℕ) (F : C ⥤ D) (S : C)
    (σ : Equiv.Perm (Fin n)) :
    crossEffectProjector n F (fun _ ↦ S) ≫ F.map (permCubeMap n S σ) =
      F.map (permCubeMap n S σ) ≫ crossEffectProjector n F (fun _ ↦ S) := by
  let P := crossEffectProjector n F (fun _ ↦ S)
  have htel := crossEffectProjector_telescope n F (fun _ ↦ S)
  have hlhs : P ≫ F.map (permCubeMap n S σ) = P ≫ F.map (permCubeMap n S σ) ≫ P := by
    conv_lhs => rw [← Category.comp_id (F.map (permCubeMap n S σ)), ← htel]
    rw [Preadditive.comp_add, Preadditive.comp_add, Preadditive.comp_sum, Preadditive.comp_sum]
    have hsum0 : (∑ a : Fin n,
        P ≫ F.map (permCubeMap n S σ) ≫
          prefixKillProd n (canonicalZeroObj C) (fun _ ↦ S) F a.1 ≫
            F.map (splitRetEndo (canonicalZeroObj C) (fun _ ↦ S) (Finset.univ.erase a))) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      dsimp only [P]
      rw [prefixKillProd_comm_map_retEndo, ← Category.assoc (F.map (permCubeMap n S σ)),
        ← F.map_comp, permCubeMap_splitRetEndo_erase, F.map_comp,
        ← Category.assoc (crossEffectProjector n F (fun _ ↦ S)),
        crossEffectProjector_map_retEndo_erase_assoc, zero_comp, zero_comp]
    rw [hsum0, zero_add]
  have hrhs : F.map (permCubeMap n S σ) ≫ P = P ≫ F.map (permCubeMap n S σ) ≫ P := by
    conv_lhs => rw [← Category.id_comp (F.map (permCubeMap n S σ)), ← htel]
    rw [Preadditive.add_comp, Preadditive.add_comp, Preadditive.sum_comp, Preadditive.sum_comp]
    have hsum0 : (∑ a : Fin n,
        ((prefixKillProd n (canonicalZeroObj C) (fun _ ↦ S) F a.1 ≫
          F.map (splitRetEndo (canonicalZeroObj C) (fun _ ↦ S) (Finset.univ.erase a))) ≫
            F.map (permCubeMap n S σ)) ≫ P) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hswap : F.map (splitRetEndo (canonicalZeroObj C) (fun _ ↦ S) (Finset.univ.erase a)) ≫
          F.map (permCubeMap n S σ) =
          F.map (permCubeMap n S σ) ≫
            F.map (splitRetEndo (canonicalZeroObj C) (fun _ ↦ S) (Finset.univ.erase (σ a))) := by
        rw [← F.map_comp, ← F.map_comp]
        congr 1
        have h := permCubeMap_splitRetEndo_erase n S σ (σ a)
        rw [Equiv.symm_apply_apply] at h
        exact h.symm
      dsimp only [P]
      rw [Category.assoc, Category.assoc, ← Category.assoc (F.map _), hswap, Category.assoc,
        map_retEndo_erase_crossEffectProjector, comp_zero, comp_zero]
    rw [hsum0, zero_add, Category.assoc]
  exact hlhs.trans hrhs.symm

@[simp, reassoc]
theorem crossEffect_ι_factorThruImage (n : ℕ) (F : C ⥤ D) (B : Fin n → C) :
    Limits.image.ι (crossEffectProjector n F B) ≫
      Limits.factorThruImage (crossEffectProjector n F B) =
      𝟙 (crossEffect n F B) := by
  let P := crossEffectProjector n F B
  change Limits.image.ι P ≫ Limits.factorThruImage P = 𝟙 (Limits.image P)
  apply (cancel_mono (Limits.image.ι P)).mp
  apply (cancel_epi (Limits.factorThruImage P)).mp
  calc
    Limits.factorThruImage P ≫ (Limits.image.ι P ≫ Limits.factorThruImage P) ≫ Limits.image.ι P
      = (Limits.factorThruImage P ≫ Limits.image.ι P) ≫
          (Limits.factorThruImage P ≫ Limits.image.ι P) := by
        simp only [Category.assoc]
    _ = P ≫ P := by rw [Limits.image.fac P]
    _ = P := crossEffectProjector_idem n F B
    _ = Limits.factorThruImage P ≫ 𝟙 (Limits.image P) ≫ Limits.image.ι P := by
      rw [Category.id_comp, Limits.image.fac P]

/-- The **`n`-th Goodwillie derivative** $\partial_n F(S) : B\Sigma_n \to D$ of a functor
`F : C ⥤ D` evaluated at a reference/sphere object `S : C`, realized as the `n`-th cross-effect of
the `n`-th Taylor approximation `taylorApprox n F` equipped with its canonical
`Equiv.Perm (Fin n)` symmetry action. -/
def goodwillieDerivative (n : ℕ) (F : C ⥤ D) (S : C) :
    SingleObj (Equiv.Perm (Fin n)) ⥤ D where
  obj _ := crossEffect n (taylorApprox n F) (fun _ ↦ S)
  map σ :=
    Limits.image.ι (crossEffectProjector n (taylorApprox n F) (fun _ ↦ S)) ≫
      (taylorApprox n F).map (permCubeMap n S σ) ≫
        Limits.factorThruImage (crossEffectProjector n (taylorApprox n F) (fun _ ↦ S))
  map_id _ := by
    rw [SingleObj.id_as_one, permCubeMap_one, CategoryTheory.Functor.map_id]
    exact (congrArg
      (Limits.image.ι (crossEffectProjector n (taylorApprox n F) (fun _ ↦ S)) ≫ ·)
      (Category.id_comp _)).trans
      (crossEffect_ι_factorThruImage n (taylorApprox n F) (fun _ ↦ S))
  map_comp σ τ := by
    dsimp only [crossEffect_def]
    let P := crossEffectProjector n (taylorApprox n F) (fun _ ↦ S)
    calc
      Limits.image.ι P ≫ (taylorApprox n F).map (permCubeMap n S (σ ≫ τ)) ≫
          Limits.factorThruImage P
        = Limits.image.ι P ≫ ((taylorApprox n F).map (permCubeMap n S σ) ≫
            (taylorApprox n F).map (permCubeMap n S τ)) ≫ Limits.factorThruImage P := by
          rw [SingleObj.comp_as_mul, permCubeMap_mul, CategoryTheory.Functor.map_comp]
      _ = Limits.image.ι P ≫ (taylorApprox n F).map (permCubeMap n S σ) ≫
            P ≫ (taylorApprox n F).map (permCubeMap n S τ) ≫ Limits.factorThruImage P := by
          have hcomm : P ≫ (taylorApprox n F).map (permCubeMap n S τ) =
              (taylorApprox n F).map (permCubeMap n S τ) ≫ P :=
            crossEffectProjector_comm_permCubeMap n (taylorApprox n F) S τ
          have hfacP : P ≫ Limits.factorThruImage P = Limits.factorThruImage P := by
            apply (cancel_mono (Limits.image.ι P)).mp
            rw [Category.assoc, Limits.image.fac P, crossEffectProjector_idem]
          rw [Category.assoc ((taylorApprox n F).map (permCubeMap n S σ)),
            reassoc_of% hcomm, hfacP]
      _ = (Limits.image.ι P ≫ (taylorApprox n F).map (permCubeMap n S σ) ≫
            Limits.factorThruImage P) ≫
            (Limits.image.ι P ≫ (taylorApprox n F).map (permCubeMap n S τ) ≫
              Limits.factorThruImage P) := by
          symm
          calc
            (Limits.image.ι P ≫ (taylorApprox n F).map (permCubeMap n S σ) ≫
                Limits.factorThruImage P) ≫
                (Limits.image.ι P ≫ (taylorApprox n F).map (permCubeMap n S τ) ≫
                  Limits.factorThruImage P)
              = Limits.image.ι P ≫ (taylorApprox n F).map (permCubeMap n S σ) ≫
                  (Limits.factorThruImage P ≫ Limits.image.ι P) ≫
                    (taylorApprox n F).map (permCubeMap n S τ) ≫ Limits.factorThruImage P := by
                simp only [Category.assoc]
            _ = Limits.image.ι P ≫ (taylorApprox n F).map (permCubeMap n S σ) ≫
                  P ≫ (taylorApprox n F).map (permCubeMap n S τ) ≫ Limits.factorThruImage P := by
                rw [Limits.image.fac P]

/-- Monotonicity of `IsExcisive` across arbitrary degree bounds `m ≤ n`. -/
theorem isExcisive_of_le {m n : ℕ} (hmn : m ≤ n) {F : C ⥤ D} (hF : IsExcisive m F) :
    IsExcisive n F := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d with
  | zero => simpa using hF
  | succ d ih => exact isExcisive_succ_of_isExcisive ih

/-- If `F : C ⥤ D` is already `n`-excisive, the reflection
`toTaylorApprox n F : F ⟶ taylorApprox n F` is a natural isomorphism. -/
theorem isIso_toTaylorApprox_of_isExcisive {n : ℕ} {F : C ⥤ D} (hF : IsExcisive n F) :
    IsIso (toTaylorApprox n F) := by
  obtain ⟨r, hr, _⟩ := (taylorApprox_universal n F).2 F hF (𝟙 F)
  have hinv : r ≫ toTaylorApprox n F = 𝟙 (taylorApprox n F) := by
    refine NatTrans.ext (funext fun X ↦ ?_)
    have : Epi ((toTaylorApprox n F).app X) := ⟨fun _ _ h ↦ Limits.coequalizer.hom_ext h⟩
    refine (cancel_epi ((toTaylorApprox n F).app X)).mp ?_
    have happ := congrArg (fun τ : F ⟶ F ↦ τ.app X) hr
    dsimp only [NatTrans.comp_app, NatTrans.id_app] at happ ⊢
    rw [← Category.assoc, happ, Category.id_comp, Category.comp_id]
  exact ⟨⟨r, hr, hinv⟩⟩

/-- **Vanishing of higher Goodwillie derivatives**: if `F : C ⥤ D` is `m`-excisive and `m < n`,
then $\partial_n F(S) = 0$ for every `S : C`. -/
theorem goodwillieDerivative_isZero_of_isExcisive_lt {m n : ℕ} (hmn : m < n) {F : C ⥤ D}
    (hF : IsExcisive m F) (S : C) :
    IsZero ((goodwillieDerivative n F S).obj (SingleObj.star _)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  have hFk : IsExcisive k F := isExcisive_of_le (Nat.le_of_lt_succ hmn) hF
  have hFn : IsExcisive (k + 1) F := isExcisive_succ_of_isExcisive hFk
  have : IsIso (toTaylorApprox (k + 1) F) := isIso_toTaylorApprox_of_isExcisive hFn
  let e := asIso (toTaylorApprox (k + 1) F)
  dsimp only [goodwillieDerivative]
  rw [isZero_crossEffect_iff, crossEffectProjector_def]
  have hF0 : prefixKillProd (k + 1) (canonicalZeroObj C) (fun _ ↦ S) F (k + 1) = 0 :=
    (isZero_crossEffect_iff (k + 1) F (fun _ ↦ S)).mp
      (crossEffect_vanishes_of_isExcisive hFk (fun _ ↦ S))
  rw [← cancel_epi (e.hom.app _), comp_zero,
    ← prefixKillProd_natural e.hom (canonicalZeroObj C) (fun _ ↦ S) (k + 1), hF0, zero_comp]

/-- **Non-trivial $\Sigma_2$-derivative of the quadratic tensor-square functor**: over every
nontrivial commutative ring `R`, the second Goodwillie derivative of `tensorSquareFunctor R` at the
unit module `R` is non-zero and carries a non-identity transposition action of
`Equiv.swap (0 : Fin 2) 1`. -/
theorem goodwillieDerivative_two_tensorSquare_nontrivial (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsZero ((goodwillieDerivative 2 (tensorSquareFunctor R)
        (ModuleCat.of R R)).obj (SingleObj.star (Equiv.Perm (Fin 2)))) ∧
      (goodwillieDerivative 2 (tensorSquareFunctor R) (ModuleCat.of R R)).map
        (X := SingleObj.star (Equiv.Perm (Fin 2)))
        (Y := SingleObj.star (Equiv.Perm (Fin 2)))
        (Equiv.swap (0 : Fin 2) 1) ≠ 𝟙 _ := by
  obtain ⟨h2, _⟩ := tensorSquare_isTwoExcisive_not_oneExcisive R
  have : IsIso (toTaylorApprox 2 (tensorSquareFunctor R)) := isIso_toTaylorApprox_of_isExcisive h2
  let e := asIso (toTaylorApprox 2 (tensorSquareFunctor R))
  let M := ModuleCat.of R R
  let Z₀ := canonicalZeroObj (ModuleCat.{u} R)
  let B₂ : Fin 2 → ModuleCat.{u} R := fun _ ↦ M
  refine ⟨fun hz ↦ ?_, fun hswap_id ↦ ?_⟩
  · dsimp only [goodwillieDerivative] at hz
    have hP0 : crossEffectProjector 2 (taylorApprox 2 (tensorSquareFunctor R)) B₂ = 0 :=
      (isZero_crossEffect_iff 2 _ B₂).mp hz
    have hQ0 : crossEffectProjector 2 (tensorSquareFunctor R) B₂ = 0 := by
      rw [crossEffectProjector_def] at hP0 ⊢
      rw [← cancel_mono (e.hom.app _), zero_comp,
        prefixKillProd_natural e.hom Z₀ B₂ 2, hP0, comp_zero]
    -- Reuse the exact ι0 ⊗ₘ ι1 evaluation from `tensorSquare_isTwoExcisive_not_oneExcisive`:
    let ι0 : M ⟶ splitCubeObj Z₀ B₂ Finset.univ :=
      biproduct.ι (fun o : SplitCubeIdx (Finset.univ : Finset (Fin 2)) ↦
        splitCubeSummand Z₀ B₂ o.1) ⟨some 0, fun _ _ ↦ Finset.mem_univ _⟩
    let ι1 : M ⟶ splitCubeObj Z₀ B₂ Finset.univ :=
      biproduct.ι (fun o : SplitCubeIdx (Finset.univ : Finset (Fin 2)) ↦
        splitCubeSummand Z₀ B₂ o.1) ⟨some 1, fun _ _ ↦ Finset.mem_univ _⟩
    let π0 : splitCubeObj Z₀ B₂ Finset.univ ⟶ M :=
      biproduct.π (fun o : SplitCubeIdx (Finset.univ : Finset (Fin 2)) ↦
        splitCubeSummand Z₀ B₂ o.1) ⟨some 0, fun _ _ ↦ Finset.mem_univ _⟩
    let π1 : splitCubeObj Z₀ B₂ Finset.univ ⟶ M :=
      biproduct.π (fun o : SplitCubeIdx (Finset.univ : Finset (Fin 2)) ↦
        splitCubeSummand Z₀ B₂ o.1) ⟨some 1, fun _ _ ↦ Finset.mem_univ _⟩
    have hι0_ret0 : ι0 ≫ splitRetEndo Z₀ B₂ (Finset.univ.erase 0) = 0 := by
      have hnot : ¬ ∀ a : Fin 2, (some (0 : Fin 2) : Option (Fin 2)) = some a →
          a ∈ Finset.univ.erase 0 := fun h ↦ Finset.notMem_erase 0 Finset.univ (h 0 rfl)
      dsimp only [Z₀, B₂, ι0, splitRetEndo_def, splitProj_def]
      rw [biproduct.ι_desc_assoc, dite_eq_right hnot, zero_comp]
    have hι1_ret1 : ι1 ≫ splitRetEndo Z₀ B₂ (Finset.univ.erase 1) = 0 := by
      have hnot : ¬ ∀ a : Fin 2, (some (1 : Fin 2) : Option (Fin 2)) = some a →
          a ∈ Finset.univ.erase 1 := fun h ↦ Finset.notMem_erase 1 Finset.univ (h 1 rfl)
      dsimp only [Z₀, B₂, ι1, splitRetEndo_def, splitProj_def]
      rw [biproduct.ι_desc_assoc, dite_eq_right hnot, zero_comp]
    have hfix0 : (ι0 ⊗ₘ ι1) ≫
        (𝟙 _ - (tensorSquareFunctor R).map (splitRetEndo Z₀ B₂ (Finset.univ.erase 0))) =
        ι0 ⊗ₘ ι1 := by
      rw [Preadditive.comp_sub, Category.comp_id]
      have hzt : (ι0 ⊗ₘ ι1) ≫
          (tensorSquareFunctor R).map (splitRetEndo Z₀ B₂ (Finset.univ.erase 0)) = 0 := by
        dsimp only [tensorSquareFunctor_obj, tensorSquareFunctor_map]
        rw [MonoidalCategory.tensorHom_comp_tensorHom, hι0_ret0]
        ext : 1; refine TensorProduct.ext' fun _ _ ↦ by simp
      rw [hzt, sub_zero]
    have hfix1 : (ι0 ⊗ₘ ι1) ≫
        (𝟙 _ - (tensorSquareFunctor R).map (splitRetEndo Z₀ B₂ (Finset.univ.erase 1))) =
        ι0 ⊗ₘ ι1 := by
      rw [Preadditive.comp_sub, Category.comp_id]
      have hzt : (ι0 ⊗ₘ ι1) ≫
          (tensorSquareFunctor R).map (splitRetEndo Z₀ B₂ (Finset.univ.erase 1)) = 0 := by
        dsimp only [tensorSquareFunctor_obj, tensorSquareFunctor_map]
        rw [MonoidalCategory.tensorHom_comp_tensorHom, hι1_ret1]
        ext : 1; refine TensorProduct.ext' fun _ _ ↦ by simp
      rw [hzt, sub_zero]
    have hproj_eval : (ι0 ⊗ₘ ι1) ≫ crossEffectProjector 2 (tensorSquareFunctor R) B₂ =
        ι0 ⊗ₘ ι1 := by
      dsimp only [crossEffectProjector_def, prefixKillProd_succ, prefixKillProd_zero]
      rw [dite_eq_left (by decide : 0 < 2), dite_eq_left (by decide : 1 < 2), Category.id_comp,
        show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
      dsimp only [Z₀, B₂, tensorSquareFunctor_obj, tensorSquareFunctor_map] at hfix0 hfix1 ⊢
      rw [← Category.assoc, hfix0, hfix1]
    rw [hQ0, comp_zero] at hproj_eval
    have hid0 : 𝟙 (M ⊗ M) = 0 := by
      have hcid : (ι0 ⊗ₘ ι1) ≫ (π0 ⊗ₘ π1) = 𝟙 (M ⊗ M) := by
        rw [MonoidalCategory.tensorHom_comp_tensorHom, biproduct.ι_π_self, biproduct.ι_π_self,
          MonoidalCategory.id_tensorHom_id]
      rw [← hcid, ← hproj_eval, zero_comp]
    have heval := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hid0)
      (TensorProduct.tmul R (1 : R) (1 : R))
    exact (one_ne_zero (α := R)) (by simpa using congrArg (TensorProduct.lid R R) heval)
  · let P_T := crossEffectProjector 2 (taylorApprox 2 (tensorSquareFunctor R)) B₂
    let P_Q := crossEffectProjector 2 (tensorSquareFunctor R) B₂
    have hPT_act : P_T ≫
        (taylorApprox 2 (tensorSquareFunctor R)).map (permCubeMap 2 M (Equiv.swap 0 1)) =
        P_T := by
      have hconj : Limits.factorThruImage P_T ≫
          (Limits.image.ι P_T ≫
            (taylorApprox 2 (tensorSquareFunctor R)).map (permCubeMap 2 M (Equiv.swap 0 1)) ≫
              Limits.factorThruImage P_T) ≫ Limits.image.ι P_T =
          Limits.factorThruImage P_T ≫ 𝟙 (Limits.image P_T) ≫ Limits.image.ι P_T :=
        congrArg (fun f ↦ Limits.factorThruImage P_T ≫ f ≫ Limits.image.ι P_T) hswap_id
      calc
        P_T ≫ (taylorApprox 2 (tensorSquareFunctor R)).map (permCubeMap 2 M (Equiv.swap 0 1))
          = (P_T ≫
              (taylorApprox 2 (tensorSquareFunctor R)).map (permCubeMap 2 M (Equiv.swap 0 1))) ≫
              P_T := by
            rw [crossEffectProjector_comm_permCubeMap, Category.assoc, crossEffectProjector_idem,
              ← crossEffectProjector_comm_permCubeMap]
        _ = Limits.factorThruImage P_T ≫
              (Limits.image.ι P_T ≫
                (taylorApprox 2 (tensorSquareFunctor R)).map (permCubeMap 2 M (Equiv.swap 0 1)) ≫
                  Limits.factorThruImage P_T) ≫ Limits.image.ι P_T := by
            symm
            calc
              Limits.factorThruImage P_T ≫
                  (Limits.image.ι P_T ≫
                    (taylorApprox 2 (tensorSquareFunctor R)).map
                      (permCubeMap 2 M (Equiv.swap 0 1)) ≫
                      Limits.factorThruImage P_T) ≫ Limits.image.ι P_T
                = (Limits.factorThruImage P_T ≫ Limits.image.ι P_T) ≫
                    (taylorApprox 2 (tensorSquareFunctor R)).map
                      (permCubeMap 2 M (Equiv.swap 0 1)) ≫
                      (Limits.factorThruImage P_T ≫ Limits.image.ι P_T) := by
                  simp only [Category.assoc]
              _ = (P_T ≫
                    (taylorApprox 2 (tensorSquareFunctor R)).map
                      (permCubeMap 2 M (Equiv.swap 0 1))) ≫ P_T := by
                  rw [Limits.image.fac P_T, Category.assoc]
        _ = Limits.factorThruImage P_T ≫ 𝟙 (Limits.image P_T) ≫ Limits.image.ι P_T := hconj
        _ = P_T := by rw [Category.id_comp, Limits.image.fac P_T]
    have hPQ_act : P_Q ≫ (tensorSquareFunctor R).map (permCubeMap 2 M (Equiv.swap 0 1)) = P_Q := by
      rw [← cancel_mono (e.hom.app _)]
      have hnatP : P_Q ≫ e.hom.app _ = e.hom.app _ ≫ P_T :=
        prefixKillProd_natural e.hom Z₀ B₂ 2
      rw [Category.assoc, e.hom.naturality, ← Category.assoc, hnatP, Category.assoc, hPT_act]
    let ι0 : M ⟶ splitCubeObj Z₀ B₂ Finset.univ :=
      biproduct.ι (fun o : SplitCubeIdx (Finset.univ : Finset (Fin 2)) ↦
        splitCubeSummand Z₀ B₂ o.1) ⟨some 0, fun _ _ ↦ Finset.mem_univ _⟩
    let ι1 : M ⟶ splitCubeObj Z₀ B₂ Finset.univ :=
      biproduct.ι (fun o : SplitCubeIdx (Finset.univ : Finset (Fin 2)) ↦
        splitCubeSummand Z₀ B₂ o.1) ⟨some 1, fun _ _ ↦ Finset.mem_univ _⟩
    let π0 : splitCubeObj Z₀ B₂ Finset.univ ⟶ M :=
      biproduct.π (fun o : SplitCubeIdx (Finset.univ : Finset (Fin 2)) ↦
        splitCubeSummand Z₀ B₂ o.1) ⟨some 0, fun _ _ ↦ Finset.mem_univ _⟩
    let π1 : splitCubeObj Z₀ B₂ Finset.univ ⟶ M :=
      biproduct.π (fun o : SplitCubeIdx (Finset.univ : Finset (Fin 2)) ↦
        splitCubeSummand Z₀ B₂ o.1) ⟨some 1, fun _ _ ↦ Finset.mem_univ _⟩
    have hι0_ret0 : ι0 ≫ splitRetEndo Z₀ B₂ (Finset.univ.erase 0) = 0 := by
      have hnot : ¬ ∀ a : Fin 2, (some (0 : Fin 2) : Option (Fin 2)) = some a →
          a ∈ Finset.univ.erase 0 := fun h ↦ Finset.notMem_erase 0 Finset.univ (h 0 rfl)
      dsimp only [Z₀, B₂, ι0, splitRetEndo_def, splitProj_def]
      rw [biproduct.ι_desc_assoc, dite_eq_right hnot, zero_comp]
    have hι1_ret1 : ι1 ≫ splitRetEndo Z₀ B₂ (Finset.univ.erase 1) = 0 := by
      have hnot : ¬ ∀ a : Fin 2, (some (1 : Fin 2) : Option (Fin 2)) = some a →
          a ∈ Finset.univ.erase 1 := fun h ↦ Finset.notMem_erase 1 Finset.univ (h 1 rfl)
      dsimp only [Z₀, B₂, ι1, splitRetEndo_def, splitProj_def]
      rw [biproduct.ι_desc_assoc, dite_eq_right hnot, zero_comp]
    have hfix0 : (ι0 ⊗ₘ ι1) ≫
        (𝟙 _ - (tensorSquareFunctor R).map (splitRetEndo Z₀ B₂ (Finset.univ.erase 0))) =
        ι0 ⊗ₘ ι1 := by
      rw [Preadditive.comp_sub, Category.comp_id]
      have hzt : (ι0 ⊗ₘ ι1) ≫
          (tensorSquareFunctor R).map (splitRetEndo Z₀ B₂ (Finset.univ.erase 0)) = 0 := by
        dsimp only [tensorSquareFunctor_obj, tensorSquareFunctor_map]
        rw [MonoidalCategory.tensorHom_comp_tensorHom, hι0_ret0]
        ext : 1; refine TensorProduct.ext' fun _ _ ↦ by simp
      rw [hzt, sub_zero]
    have hfix1 : (ι0 ⊗ₘ ι1) ≫
        (𝟙 _ - (tensorSquareFunctor R).map (splitRetEndo Z₀ B₂ (Finset.univ.erase 1))) =
        ι0 ⊗ₘ ι1 := by
      rw [Preadditive.comp_sub, Category.comp_id]
      have hzt : (ι0 ⊗ₘ ι1) ≫
          (tensorSquareFunctor R).map (splitRetEndo Z₀ B₂ (Finset.univ.erase 1)) = 0 := by
        dsimp only [tensorSquareFunctor_obj, tensorSquareFunctor_map]
        rw [MonoidalCategory.tensorHom_comp_tensorHom, hι1_ret1]
        ext : 1; refine TensorProduct.ext' fun _ _ ↦ by simp
      rw [hzt, sub_zero]
    have hproj_eval : (ι0 ⊗ₘ ι1) ≫ P_Q = ι0 ⊗ₘ ι1 := by
      dsimp only [P_Q, crossEffectProjector_def, prefixKillProd_succ, prefixKillProd_zero]
      rw [dite_eq_left (by decide : 0 < 2), dite_eq_left (by decide : 1 < 2), Category.id_comp,
        show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl]
      dsimp only [Z₀, B₂, tensorSquareFunctor_obj, tensorSquareFunctor_map] at hfix0 hfix1 ⊢
      rw [← Category.assoc, hfix0, hfix1]
    have hswap0 : ι0 ≫ permCubeMap 2 M (Equiv.swap 0 1) = ι1 := by
      dsimp only [Z₀, B₂, ι0, ι1, permCubeMap]
      rw [biproduct.ι_desc]
      rfl
    have hswap1 : ι1 ≫ permCubeMap 2 M (Equiv.swap 0 1) = ι0 := by
      dsimp only [Z₀, B₂, ι0, ι1, permCubeMap]
      rw [biproduct.ι_desc]
      rfl
    have hlhs_eval : (ι0 ⊗ₘ ι1) ≫ P_Q ≫
        (tensorSquareFunctor R).map (permCubeMap 2 M (Equiv.swap 0 1)) ≫ (π0 ⊗ₘ π1) = 0 := by
      rw [← Category.assoc, hproj_eval]
      dsimp only [tensorSquareFunctor_obj, tensorSquareFunctor_map]
      rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, hswap0, hswap1,
        MonoidalCategory.tensorHom_comp_tensorHom]
      have h10 : ι1 ≫ π0 = 0 := biproduct.ι_π_ne _ (by decide)
      rw [h10]
      ext : 1; refine TensorProduct.ext' fun _ _ ↦ by simp
    have hrhs_eval : (ι0 ⊗ₘ ι1) ≫ P_Q ≫ (π0 ⊗ₘ π1) = 𝟙 (M ⊗ M) := by
      rw [← Category.assoc, hproj_eval, MonoidalCategory.tensorHom_comp_tensorHom,
        biproduct.ι_π_self, biproduct.ι_π_self, MonoidalCategory.id_tensorHom_id]
    rw [reassoc_of% hPQ_act, hrhs_eval] at hlhs_eval
    have heval := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hlhs_eval.symm)
      (TensorProduct.tmul R (1 : R) (1 : R))
    exact (one_ne_zero (α := R)) (by simpa using congrArg (TensorProduct.lid R R) heval)

end AlgebraicDerivatives

/-! ### 2. Quasicategorical Goodwillie Calculus and `n`-Homogeneous Functors -/

section QuasicategoricalCalculus

/-- Simplicial nerve $N(\mathcal{P}(\mathrm{Fin}\, m))$ of the `m`-cube poset lifted to
`SSet.{u + 1}`. -/
abbrev inftyCubeNerve (m : ℕ) : SSet.{u + 1} :=
  SSet.uliftFunctor.{u + 1, 0}.obj (nerve (Finset (Fin m)))

/-- A quasicategorical `m`-cube in `C : SSet.{u + 1}` is a map `inftyCubeNerve m ⟶ C`. -/
abbrev InftyCube (m : ℕ) (C : SSet.{u + 1}) : Type (u + 1) :=
  inftyCubeNerve.{u} m ⟶ C

/-- Corner subset $U \cup \{a \mid i = 1\} \cup \{b \mid j = 1\}$ of a `2`-face square in an
`m`-cube. -/
def faceSquareVertex {m : ℕ} (U : Finset (Fin m)) (a b : Fin m) (i j : Fin 2) :
    Finset (Fin m) :=
  (if i = 1 then {a} else ∅) ∪ (if j = 1 then {b} else ∅) ∪ U

/-- Monotonicity of `faceSquareVertex` in both coordinates `(i, j)`. -/
lemma faceSquareVertex_mono {m : ℕ} (U : Finset (Fin m)) (a b : Fin m)
    {i₁ i₂ j₁ j₂ : Fin 2} (hi : i₁ ≤ i₂) (hj : j₁ ≤ j₂) :
    faceSquareVertex U a b i₁ j₁ ⊆ faceSquareVertex U a b i₂ j₂ := by
  dsimp only [faceSquareVertex]
  refine Finset.union_subset_union_left (Finset.union_subset_union ?_ ?_)
  · fin_cases i₁ <;> fin_cases i₂ <;> simp_all
  · fin_cases j₁ <;> fin_cases j₂ <;> simp_all

/-- Canonical `2`-face square `(Δ[1] ⊗ Δ[1]) ⟶ inftyCubeNerve m` spanned by a subset
`U : Finset (Fin m)` and two distinct directions `a, b ∉ U`. -/
def inftyCubeFaceSquare {m : ℕ} (U : Finset (Fin m)) {a b : Fin m} (_ha : a ∉ U) (_hb : b ∉ U)
    (_hab : a ≠ b) :
    (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ inftyCubeNerve.{u} m where
  app k := ↾fun p ↦ ULift.up
    { obj r := faceSquareVertex U a b ((SSet.stdSimplex.objEquiv p.1).toOrderHom r)
        ((SSet.stdSimplex.objEquiv p.2).toOrderHom r)
      map {r s} h := homOfLE (faceSquareVertex_mono U a b
        ((SSet.stdSimplex.objEquiv p.1).toOrderHom.monotone (leOfHom h))
        ((SSet.stdSimplex.objEquiv p.2).toOrderHom.monotone (leOfHom h))) }
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext; intro p; apply ULift.ext
    exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

/-- A quasicategorical `m`-cube `X : InftyCube m C` is **strongly coCartesian** (Goodwillie,
*Geom. Topol.* 7 (2003), Definition 1.1; Lurie, *Higher Algebra*, 2017, Proposition 6.1.1.15) when
every `2`-face square is a pushout square in `C`. -/
def IsStronglyCocartesianInftyCube {m : ℕ} {C : SSet.{u + 1}} (X : InftyCube.{u} m C) : Prop :=
  ∀ (U : Finset (Fin m)) (a b : Fin m) (ha : a ∉ U) (hb : b ∉ U) (hab : a ≠ b),
    SSet.IsPushoutSquare (inftyCubeFaceSquare.{u} U ha hb hab ≫ X)

@[simp, grind =]
theorem isStronglyCocartesianInftyCube_iff {m : ℕ} {C : SSet.{u + 1}} (X : InftyCube.{u} m C) :
    IsStronglyCocartesianInftyCube X ↔
      ∀ (U : Finset (Fin m)) (a b : Fin m) (ha : a ∉ U) (hb : b ∉ U) (hab : a ≠ b),
        SSet.IsPushoutSquare (inftyCubeFaceSquare.{u} U ha hb hab ≫ X) :=
  Iff.rfl

/-- Every `1`-cube in `C : SSet.{u + 1}` is strongly coCartesian (there are no non-degenerate
`2`-faces). -/
theorem isStronglyCocartesianInftyCube_one {C : SSet.{u + 1}} (X : InftyCube.{u} 1 C) :
    IsStronglyCocartesianInftyCube X := fun _ a b _ _ hab ↦
  absurd (Subsingleton.elim a b) hab

/-- Any map preserving finite colimits preserves strongly coCartesian quasicategorical cubes. -/
theorem IsStronglyCocartesianInftyCube.comp_preservesFiniteColimits {m : ℕ} {C D : SSet.{u + 1}}
    {X : InftyCube.{u} m C} (hX : IsStronglyCocartesianInftyCube X) {F : C ⟶ D}
    (hF : SSet.PreservesFiniteColimits F) :
    IsStronglyCocartesianInftyCube (X ≫ F) := fun U a b ha hb hab ↦ by
  rw [← Category.assoc]
  exact hF.isPushoutSquare (hX U a b ha hb hab)

/-- The punctured poset $\mathcal{P}_0(\mathrm{Fin}\, m) = \{U \subseteq \mathrm{Fin}\, m \mid
U \ne \emptyset\}$. -/
abbrev PuncturedMinPoset (m : ℕ) : Type :=
  {U : Finset (Fin m) // U ≠ ∅}

/-- Simplicial nerve of `PuncturedMinPoset m` lifted to `SSet.{u + 1}`. -/
abbrev puncturedMinNerve (m : ℕ) : SSet.{u + 1} :=
  SSet.uliftFunctor.{u + 1, 0}.obj (nerve (PuncturedMinPoset m))

/-- Evaluation of a simplex in `Δ[0] ⋆ puncturedMinNerve m` at vertex `j : Fin (k + 1)`, sending
the cone point `0` to `∅` and punctured vertices to their underlying subset. -/
def cubeConeVertex {m k : ℕ}
    (d : (Δ[k] : SSet.{u + 1}).JoinData (Δ[0] : SSet.{u + 1}) (puncturedMinNerve.{u} m))
    (j : Fin (k + 1)) : Finset (Fin m) :=
  if h : SSet.yonedaEquiv d.p j = 1 then
    ((d.right.app (op ⦋0⦌)
      ⟨SSet.stdSimplex.obj₀Equiv.symm j,
        (SSet.obj₀Equiv_symm_mem_joinFiber_iff d.p 1 j).2 h⟩).down.obj 0).1
  else ∅

/-- Monotonicity of `cubeConeVertex` along `Fin (k + 1)`. -/
lemma cubeConeVertex_mono {m k : ℕ}
    (d : (Δ[k] : SSet.{u + 1}).JoinData (Δ[0] : SSet.{u + 1}) (puncturedMinNerve.{u} m))
    {a b : Fin (k + 1)} (hab : a ≤ b) :
    cubeConeVertex d a ⊆ cubeConeVertex d b := by
  dsimp only [cubeConeVertex]
  split_ifs with ha hb hb
  · let e : (Δ[k] : SSet.{u + 1}) _⦋1⦌ := SSet.stdSimplex.edge k a b hab
    have he : e ∈ (SSet.joinFiber d.p 1).obj (op ⦋1⦌) :=
      (SSet.mem_joinFiber_iff d.p 1 e).2 fun t ↦ by
        fin_cases t <;> simpa [e, SSet.stdSimplex.hom_app_apply]
    let arr := (d.right.app (op ⦋1⦌) ⟨e, he⟩).down
    have h0 : arr.obj 0 = (d.right.app (op ⦋0⦌)
        ⟨SSet.stdSimplex.obj₀Equiv.symm a,
          (SSet.obj₀Equiv_symm_mem_joinFiber_iff d.p 1 a).2 ha⟩).down.obj 0 := by
      have hn := congrArg (fun z ↦ z.down.obj 0)
        (NatTrans.naturality_apply d.right (SimplexCategory.δ 1).op ⟨e, he⟩)
      have hface : (Δ[k] : SSet.{u + 1}).map (SimplexCategory.δ 1).op e =
          SSet.stdSimplex.obj₀Equiv.symm a :=
        SSet.stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl
      exact hn.symm.trans
        (congrArg (fun w ↦ (d.right.app (op ⦋0⦌) w).down.obj 0) (Subtype.ext hface))
    have h1 : arr.obj 1 = (d.right.app (op ⦋0⦌)
        ⟨SSet.stdSimplex.obj₀Equiv.symm b,
          (SSet.obj₀Equiv_symm_mem_joinFiber_iff d.p 1 b).2 hb⟩).down.obj 0 := by
      have hn := congrArg (fun z ↦ z.down.obj 0)
        (NatTrans.naturality_apply d.right (SimplexCategory.δ 0).op ⟨e, he⟩)
      have hface : (Δ[k] : SSet.{u + 1}).map (SimplexCategory.δ 0).op e =
          SSet.stdSimplex.obj₀Equiv.symm b :=
        SSet.stdSimplex.ext _ _ fun t ↦ by fin_cases t; rfl
      exact hn.symm.trans
        (congrArg (fun w ↦ (d.right.app (op ⦋0⦌) w).down.obj 0) (Subtype.ext hface))
    rw [← h0, ← h1]
    exact leOfHom (arr.map' 0 1 (by decide))
  · have hle : SSet.yonedaEquiv d.p a ≤ SSet.yonedaEquiv d.p b :=
      (SSet.stdSimplex.asOrderHom (SSet.yonedaEquiv d.p)).monotone hab
    rw [ha] at hle
    exact absurd (le_antisymm (Fin.le_last _) hle) hb
  · exact Finset.empty_subset _
  · exact Subset.rfl

/-- Canonical limit-cone comparison map `Δ[0] ⋆ puncturedMinNerve m ⟶ inftyCubeNerve m` sending the
cone point to `∅` and `U ≠ ∅` to `U`. -/
def inftyCubeLimitConeMap (m : ℕ) :
    SSet.join (Δ[0] : SSet.{u + 1}) (puncturedMinNerve.{u} m) ⟶ inftyCubeNerve.{u} m where
  app := fun ⟨⟨k⟩⟩ ↦ ↾fun s ↦ ULift.up
    { obj j := cubeConeVertex (SSet.join.objEquiv s) j
      map {a b} h := homOfLE (cubeConeVertex_mono (SSet.join.objEquiv s) (leOfHom h)) }
  naturality := fun ⟨⟨k⟩⟩ ⟨⟨l⟩⟩ φ ↦ by
    apply ConcreteCategory.hom_ext; intro s; apply ULift.ext
    refine ComposableArrows.ext (fun j ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    change cubeConeVertex (SSet.join.objEquiv ((SSet.join _ _).map φ s)) j =
      cubeConeVertex (SSet.join.objEquiv s) (φ.unop.toOrderHom j)
    rw [SSet.join.objEquiv_map]
    have hp : SSet.yonedaEquiv ((SSet.join.objEquiv s).precomp (SSet.stdSimplex.map φ.unop)).p j =
        SSet.yonedaEquiv (SSet.join.objEquiv s).p (φ.unop.toOrderHom j) := by
      rw [SSet.JoinData.precomp_p, ← SSet.yonedaEquiv_naturality]; rfl
    dsimp only [cubeConeVertex]
    split_ifs with h₁ h₂ h₂
    · refine congrArg (fun z : puncturedMinNerve.{u} m _⦋0⦌ ↦ (z.down.obj 0).1) ?_
      rw [SSet.JoinData.precomp_right_app]; congr 1
    · exact absurd (hp.symm.trans h₁) h₂
    · exact absurd (hp.trans h₂) h₁
    · rfl

/-- Restriction of a quasicategorical `m`-cube `Y : InftyCube m D` to the punctured poset
`puncturedMinNerve m`. -/
def puncturedInftyCube {m : ℕ} {D : SSet.{u + 1}} (Y : InftyCube.{u} m D) :
    puncturedMinNerve.{u} m ⟶ D :=
  SSet.join.inr (Δ[0] : SSet.{u + 1}) (puncturedMinNerve.{u} m) ≫ inftyCubeLimitConeMap.{u} m ≫ Y

/-- Canonical cone vertex in `SSet.slice (puncturedInftyCube Y)` with apex `Y(∅)`. -/
def inftyCubeCone {m : ℕ} {D : SSet.{u + 1}} (Y : InftyCube.{u} m D) :
    (SSet.slice (puncturedInftyCube Y)) _⦋0⦌ :=
  SSet.slice.objEquiv.symm ⟨inftyCubeLimitConeMap.{u} m ≫ Y, rfl⟩

/-- A quasicategorical `m`-cube `Y : InftyCube m D` is **Cartesian** (Goodwillie, *Geom. Topol.* 7
(2003), Definition 1.4; Lurie, *Higher Algebra*, 2017, Definition 6.1.1.2) when `inftyCubeCone Y`
exhibits `Y(∅)` as a limit of `puncturedInftyCube Y`. -/
def IsCartesianInftyCube {m : ℕ} {D : SSet.{u + 1}} (Y : InftyCube.{u} m D) : Prop :=
  SSet.slice.IsLimit (puncturedInftyCube Y) (inftyCubeCone Y)

@[simp, grind =]
theorem isCartesianInftyCube_iff {m : ℕ} {D : SSet.{u + 1}} (Y : InftyCube.{u} m D) :
    IsCartesianInftyCube Y ↔ SSet.slice.IsLimit (puncturedInftyCube Y) (inftyCubeCone Y) :=
  Iff.rfl

/-- A functor `F : C ⟶ D` between large simplicial sets / quasicategories is **`n`-excisive** when
it sends every strongly coCartesian `(n + 1)`-cube in `C` to a Cartesian `(n + 1)`-cube in `D`. -/
def IsExcisiveInftyFunctor (n : ℕ) {C D : SSet.{u + 1}} (F : C ⟶ D) : Prop :=
  ∀ X : InftyCube.{u} (n + 1) C, IsStronglyCocartesianInftyCube X → IsCartesianInftyCube (X ≫ F)

@[simp, grind =]
theorem isExcisiveInftyFunctor_iff (n : ℕ) {C D : SSet.{u + 1}} (F : C ⟶ D) :
    IsExcisiveInftyFunctor n F ↔
      ∀ X : InftyCube.{u} (n + 1) C,
        IsStronglyCocartesianInftyCube X → IsCartesianInftyCube (X ≫ F) :=
  Iff.rfl

/-- A functor `F : C ⟶ D` is **reduced** when it preserves terminal vertices ($F(*) \simeq *_D$). -/
def IsReducedInftyFunctor {C D : SSet.{u + 1}} (F : C ⟶ D) : Prop :=
  ∀ x : C _⦋0⦌, C.IsTerminalVertex x → D.IsTerminalVertex (F.app (op ⦋0⦌) x)

@[simp, grind =]
theorem isReducedInftyFunctor_iff {C D : SSet.{u + 1}} (F : C ⟶ D) :
    IsReducedInftyFunctor F ↔
      ∀ x : C _⦋0⦌, C.IsTerminalVertex x → D.IsTerminalVertex (F.app (op ⦋0⦌) x) :=
  Iff.rfl

/-- A functor `F : C ⟶ D` is **finitary** when it is $\aleph_0$-accessible (preserves small
filtered colimits). -/
def IsFinitaryInftyFunctor {C D : SSet.{u + 1}} (F : C ⟶ D) : Prop :=
  SSet.IsKappaAccessibleFunctor Cardinal.aleph0.{u} F

@[simp, grind =]
theorem isFinitaryInftyFunctor_iff {C D : SSet.{u + 1}} (F : C ⟶ D) :
    IsFinitaryInftyFunctor F ↔ SSet.IsKappaAccessibleFunctor Cardinal.aleph0.{u} F :=
  Iff.rfl

/-- A functor `F : C ⟶ D` into a pointed quasicategory `D` is **`n`-homogeneous** (Goodwillie,
*Geom. Topol.* 7 (2003), §1; Lurie, *Higher Algebra*, 2017, Definition 6.1.2.7) when `F` is
`n`-excisive and, for every `k < n` and every `k`-excisive functor `G : C ⟶ D`, the mapping space
$\mathrm{Map}_{\mathrm{Fun}(C, D)}(F, G)$ is weakly contractible ($P_k F \simeq *_D$). -/
def IsHomogeneousInftyFunctor (n : ℕ) {C D : SSet.{u + 1}} (F : C ⟶ D) : Prop :=
  IsExcisiveInftyFunctor n F ∧
    ∀ (k : ℕ), k < n → ∀ (G : C ⟶ D), IsExcisiveInftyFunctor k G →
      SSet.IsWeaklyContractible
        (((ihom C).obj D).rightMappingSpace
          ((SSet.ihomObj₀Equiv C D).symm F) ((SSet.ihomObj₀Equiv C D).symm G) : SSet.{u + 1})

@[simp, grind =]
theorem isHomogeneousInftyFunctor_iff (n : ℕ) {C D : SSet.{u + 1}} (F : C ⟶ D) :
    IsHomogeneousInftyFunctor n F ↔
      IsExcisiveInftyFunctor n F ∧
        ∀ (k : ℕ), k < n → ∀ (G : C ⟶ D), IsExcisiveInftyFunctor k G →
          SSet.IsWeaklyContractible
            (((ihom C).obj D).rightMappingSpace
              ((SSet.ihomObj₀Equiv C D).symm F) ((SSet.ihomObj₀Equiv C D).symm G) : SSet.{u + 1}) :=
  Iff.rfl

/-- Full subcomplex of $\mathrm{Fun}(\mathcal{S}_*, \mathrm{Sp})$ spanned by finitary
`n`-homogeneous functors $\mathcal{S}_* \to \mathrm{Sp}$. -/
def finitaryHomogeneousSpectraSubcomplex (n : ℕ) :
    ((ihom SSet.pointedSpacesInfty.{u}).obj SSet.spectraInfty.{u}).Subcomplex where
  obj k := {σ | ∀ v : Fin (k.unop.len + 1),
    let F := SSet.ihomObj₀Equiv SSet.pointedSpacesInfty.{u} SSet.spectraInfty.{u}
      (((ihom SSet.pointedSpacesInfty.{u}).obj SSet.spectraInfty.{u}).map
        (SimplexCategory.const ⦋0⦌ k.unop v).op σ)
    IsFinitaryInftyFunctor F ∧ IsHomogeneousInftyFunctor n F}
  map {m k} f σ hσ v := by
    have hf : f ≫ (SimplexCategory.const ⦋0⦌ k.unop v).op =
        (SimplexCategory.const ⦋0⦌ m.unop (f.unop.toOrderHom v)).op :=
      Quiver.Hom.unop_inj (by ext j; fin_cases j; rfl)
    simpa only [← CategoryTheory.Functor.map_comp_apply, hf] using hσ (f.unop.toOrderHom v)

/-- The $\infty$-category $\mathrm{Homog}^{\mathrm{fin}}_n(\mathcal{S}_*, \mathrm{Sp})$ of finitary
`n`-homogeneous functors from pointed spaces $\mathcal{S}_*$ to spectra $\mathrm{Sp}$. -/
abbrev finitaryHomogeneousSpectraInfty (n : ℕ) : SSet.{u + 1} :=
  (finitaryHomogeneousSpectraSubcomplex.{u} n : SSet.{u + 1})

/-- `finitaryHomogeneousSpectraInfty.{u} n` is a quasicategory (full subcomplex of a functor
quasicategory into `SSet.spectraInfty.{u}`). -/
instance finitaryHomogeneousSpectraInfty.quasicategory (n : ℕ) :
    SSet.Quasicategory (finitaryHomogeneousSpectraInfty.{u} n) where
  hornFilling' m i σ₀ h₀ hm := by
    obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling h₀ hm
      (σ₀ ≫ (finitaryHomogeneousSpectraSubcomplex.{u} n).ι)
    have hle : SSet.Subcomplex.range σ ≤ finitaryHomogeneousSpectraSubcomplex.{u} n := by
      rintro k _ ⟨s, rfl⟩ v
      let w : Fin (m + 3) := (SSet.stdSimplex.objEquiv s).toOrderHom v
      have hw : SSet.stdSimplex.obj₀Equiv.symm w ∈ (Λ[m + 2, i]).obj (op ⦋0⦌) := by
        rw [SSet.horn_obj_eq_univ i 0 (by omega)]; trivial
      have hv : (((ihom SSet.pointedSpacesInfty.{u}).obj SSet.spectraInfty.{u}).map
          (SimplexCategory.const ⦋0⦌ k.unop v).op (σ.app k s)) =
          (σ₀.app (op ⦋0⦌) ⟨SSet.stdSimplex.obj₀Equiv.symm w, hw⟩).1 := by
        have hnat := NatTrans.naturality_apply σ (SimplexCategory.const ⦋0⦌ k.unop v).op s
        have hpt : (Δ[m + 2] : SSet.{u + 1}).map (SimplexCategory.const ⦋0⦌ k.unop v).op s =
            SSet.stdSimplex.obj₀Equiv.symm w :=
          SSet.stdSimplex.objEquiv.injective (by ext t; fin_cases t; rfl)
        have hcomm := ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋0⦌))
          ⟨SSet.stdSimplex.obj₀Equiv.symm w, hw⟩
        rw [← hnat, hpt]; exact hcomm.symm
      have hmem := (σ₀.app (op ⦋0⦌) ⟨SSet.stdSimplex.obj₀Equiv.symm w, hw⟩).2 0
      have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
      simpa only [hv, hid, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
        using hmem
    exact ⟨SSet.Subcomplex.lift σ hle,
      (cancel_mono (finitaryHomogeneousSpectraSubcomplex.{u} n).ι).1 (by simpa using hσ)⟩

/-- Classifying simplicial set $B\Sigma_n = N(\mathrm{SingleObj}(\Sigma_n))$ of the symmetric group
`Equiv.Perm (Fin n)`, lifted to `SSet.{u + 1}`. -/
abbrev classifyingSymmetricGroup (n : ℕ) : SSet.{u + 1} :=
  SSet.uliftFunctor.{u + 1, 0}.obj (nerve (SingleObj (Equiv.Perm (Fin n))))

/-- The $\infty$-category $\mathrm{Fun}(B\Sigma_n, \mathrm{Sp})$ of spectra with $\Sigma_n$-action
(symmetric spectra coefficients for degree-`n` Goodwillie derivatives). -/
abbrev symmetricSpectraInfty (n : ℕ) : SSet.{u + 1} :=
  (ihom (classifyingSymmetricGroup.{u} n)).obj SSet.spectraInfty.{u}

end QuasicategoricalCalculus

end GoodwillieCalculus
