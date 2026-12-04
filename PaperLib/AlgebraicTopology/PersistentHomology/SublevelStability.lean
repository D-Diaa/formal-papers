module

public import PaperLib.AlgebraicTopology.PersistentHomology.Interleaving
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import TauCeti.Topology.Order.Sublevel

/-!
# Multiparameter Sublevel Filtrations, Function-Rips Bifiltrations, and Stability

This module connects vector interleavings and extended interleaving distances to multiparameter
sublevel filtrations of topological spaces (`TauCeti.sublevelFunctor`), their persistent singular
homology diagrams (`PaperLib.AlgebraicTopology.sublevelPersistentHomologyFunctor`), and
Function–Vietoris–Rips bifiltrations (`PaperLib.PreAbstractSimplicialComplex.functionRipsFunctor`)
on pseudometric spaces.

## Main definitions

- `PaperLib.AlgebraicTopology.sublevelPersistentHomologyFunctor`: multiparameter sublevel
  persistent singular homology diagram `p ↦ Hₙ({x | f x ≤ p}; R)` out of any preordered set `P`.
- `PaperLib.CategoryTheory.sublevelInterleaving`,
  `PaperLib.CategoryTheory.sublevelDiagInterleaving`,
  `PaperLib.AlgebraicTopology.sublevelPersistentHomologyInterleaving`: explicit `v`-interleaving
  and diagonal `ε`-interleaving in `TopCat` and in persistent singular homology.
- `PaperLib.PreAbstractSimplicialComplex.functionRipsComplexOfPseudoMetric`,
  `PaperLib.PreAbstractSimplicialComplex.functionRips`,
  `PaperLib.PreAbstractSimplicialComplex.functionRipsFunctorOfPseudoMetric`,
  `PaperLib.PreAbstractSimplicialComplex.functionRipsFunctor`: Function–Vietoris–Rips abstract
  simplicial precomplexes and bifiltration functors on `ℝ × P`.
- `PaperLib.PreAbstractSimplicialComplex.functionRipsInterleaving`,
  `PaperLib.PreAbstractSimplicialComplex.functionRipsInterleavingOfFixedMetric`: metric-function
  `(δ, v)`-interleaving stability of Function–Vietoris–Rips bifiltrations under pairwise metric
  distortion and function perturbation.
- `PaperLib.PreAbstractSimplicialComplex.realFunctionRipsFunctorOfPseudoMetric`,
  `PaperLib.PreAbstractSimplicialComplex.realFunctionRipsFunctor`,
  `PaperLib.PreAbstractSimplicialComplex.realFunctionRipsDiagInterleavingOfPseudoMetric`:
  2-parameter `Fin 2 → ℝ` presentation and diagonal interleaving of real-valued
  Function–Vietoris–Rips bifiltrations.

## Main results

- `PaperLib.CategoryTheory.diagInterleavingDist_sublevelFunctor_le`,
  `PaperLib.AlgebraicTopology.diagInterleavingDist_sublevelPersistentHomology_le_sublevel`,
  `PaperLib.AlgebraicTopology.diagInterleavingDist_sublevelPersistentHomology_le`: `L^∞` diagonal
  interleaving stability of multiparameter sublevel filtrations and their persistent singular
  homology on `ι → ℝ`.
- `PaperLib.PreAbstractSimplicialComplex.functionRips_eq_bot_of_neg`,
  `PaperLib.PreAbstractSimplicialComplex.singleton_mem_functionRips_iff_of_nonneg`: negative-scale
  vanishing and singleton face characterization of Function–Vietoris–Rips precomplexes.
- `diagInterleavingDist_realFunctionRipsFunctorOfPseudoMetric_le` and
  `diagInterleavingDist_realFunctionRipsFunctor_le` (in `PaperLib.PreAbstractSimplicialComplex`):
  diagonal interleaving stability of real-valued Function–Vietoris–Rips bifiltrations.

## References

- A. Blumberg and M. Lesnick, *Universality of the homotopy interleaving distance*,
  Transactions of the American Mathematical Society 376 (2023), 8269–8307 (published online 2022),
  DOI `10.1090/tran/8738`.
- M. Lesnick, *The Theory of the Interleaving Distance on Multidimensional Persistence Modules*,
  Foundations of Computational Mathematics 15 (2015), 613–650, DOI `10.1007/s10208-015-9255-y`.
- M. B. Botnan and M. Lesnick, *An Introduction to Multiparameter Persistence*, in
  *Representations of Algebras and Related Structures*, EMS Series of Congress Reports (2023),
  DOI `10.4171/ecr/19/4`.
-/

public section

open scoped NNReal ENNReal

universe w v u

/-! ### Multiparameter sublevel persistent singular homology and topological stability -/

namespace PaperLib.AlgebraicTopology

open _root_.AlgebraicTopology _root_.CategoryTheory PaperLib.CategoryTheory

section SublevelPersistentHomology

variable {X : Type u} [TopologicalSpace X] {P : Type*} [Preorder P] (f : X → P)
variable (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
  [CategoryWithHomology C] (R : C) (n : ℕ)

/-- Multiparameter sublevel persistent singular homology diagram `p ↦ Hₙ({x | f x ≤ p}; R)` out of
a preordered parameter set `P`, defined by composing `TauCeti.sublevelFunctor f` with the
degree-`n` singular homology functor `AlgebraicTopology.singularHomologyFunctor` with coefficients
in `R`. -/
@[expose]
noncomputable def sublevelPersistentHomologyFunctor : Preorder.Diagram P C :=
  TauCeti.sublevelFunctor f ⋙ (singularHomologyFunctor C n).obj R

/-- Definitional unfolding of `PaperLib.AlgebraicTopology.sublevelPersistentHomologyFunctor`. -/
lemma sublevelPersistentHomologyFunctor_def :
    sublevelPersistentHomologyFunctor f C R n =
      TauCeti.sublevelFunctor f ⋙ (singularHomologyFunctor C n).obj R :=
  rfl

/-- Object evaluation of `PaperLib.AlgebraicTopology.sublevelPersistentHomologyFunctor` at `p`. -/
@[simp, grind =]
lemma sublevelPersistentHomologyFunctor_obj (p : P) :
    (sublevelPersistentHomologyFunctor f C R n).obj p =
      ((singularHomologyFunctor C n).obj R).obj (TopCat.of {x : X | f x ≤ p}) :=
  rfl

/-- Morphism action of `PaperLib.AlgebraicTopology.sublevelPersistentHomologyFunctor` on
`h : p ⟶ q`. -/
@[simp]
lemma sublevelPersistentHomologyFunctor_map {p q : P} (h : p ⟶ q) :
    (sublevelPersistentHomologyFunctor f C R n).map h =
      ((singularHomologyFunctor C n).obj R).map ((TauCeti.sublevelPair f (leOfHom h)).map) :=
  rfl

end SublevelPersistentHomology

end PaperLib.AlgebraicTopology

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory

section SublevelInterleaving

variable {X : Type u} [TopologicalSpace X]
variable {P : Type*} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P]

/-- Explicit `v`-interleaving in `TopCat` between the multiparameter sublevel filtration functors
`TauCeti.sublevelFunctor f` and `TauCeti.sublevelFunctor g` induced by `f x ≤ g x + v` and
`g x ≤ f x + v` for `0 ≤ v`. -/
@[expose]
def sublevelInterleaving {f g : X → P} {v : P} (hv : 0 ≤ v)
    (hfg : ∀ x : X, f x ≤ g x + v) (hgf : ∀ x : X, g x ≤ f x + v) :
    Interleaving (TauCeti.sublevelFunctor f) (TauCeti.sublevelFunctor g) hv where
  φ p := TopCat.ofHom (ContinuousMap.inclusion (show {x : X | f x ≤ p} ⊆ {x : X | g x ≤ p + v} from
    fun x hx ↦ (hgf x).trans (add_le_add_left hx v)))
  ψ p := TopCat.ofHom (ContinuousMap.inclusion (show {x : X | g x ≤ p} ⊆ {x : X | f x ≤ p + v} from
    fun x hx ↦ (hfg x).trans (add_le_add_left hx v)))
  naturality_φ _ := by ext; rfl
  naturality_ψ _ := by ext; rfl
  φ_ψ _ := by ext; rfl
  ψ_φ _ := by ext; rfl

/-- Definitional unfolding of `PaperLib.CategoryTheory.sublevelInterleaving`. -/
lemma sublevelInterleaving_def {f g : X → P} {v : P} (hv : 0 ≤ v)
    (hfg : ∀ x : X, f x ≤ g x + v) (hgf : ∀ x : X, g x ≤ f x + v) :
    sublevelInterleaving hv hfg hgf =
      { φ := fun p ↦ TopCat.ofHom (ContinuousMap.inclusion
          (show {x : X | f x ≤ p} ⊆ {x : X | g x ≤ p + v} from
            fun x hx ↦ (hgf x).trans (add_le_add_left hx v)))
        ψ := fun p ↦ TopCat.ofHom (ContinuousMap.inclusion
          (show {x : X | g x ≤ p} ⊆ {x : X | f x ≤ p + v} from
            fun x hx ↦ (hfg x).trans (add_le_add_left hx v)))
        naturality_φ := fun _ ↦ by ext; rfl
        naturality_ψ := fun _ ↦ by ext; rfl
        φ_ψ := fun _ ↦ by ext; rfl
        ψ_φ := fun _ ↦ by ext; rfl } :=
  rfl

/-- Forward shift component at `p` of `PaperLib.CategoryTheory.sublevelInterleaving`. -/
@[simp, grind =]
lemma sublevelInterleaving_φ {f g : X → P} {v : P} (hv : 0 ≤ v)
    (hfg : ∀ x : X, f x ≤ g x + v) (hgf : ∀ x : X, g x ≤ f x + v) (p : P) :
    (sublevelInterleaving hv hfg hgf).φ p =
      TopCat.ofHom (ContinuousMap.inclusion (show {x : X | f x ≤ p} ⊆ {x : X | g x ≤ p + v} from
        fun x hx ↦ (hgf x).trans (add_le_add_left hx v))) :=
  rfl

/-- Backward shift component at `p` of `PaperLib.CategoryTheory.sublevelInterleaving`. -/
@[simp, grind =]
lemma sublevelInterleaving_ψ {f g : X → P} {v : P} (hv : 0 ≤ v)
    (hfg : ∀ x : X, f x ≤ g x + v) (hgf : ∀ x : X, g x ≤ f x + v) (p : P) :
    (sublevelInterleaving hv hfg hgf).ψ p =
      TopCat.ofHom (ContinuousMap.inclusion (show {x : X | g x ≤ p} ⊆ {x : X | f x ≤ p + v} from
        fun x hx ↦ (hfg x).trans (add_le_add_left hx v))) :=
  rfl

end SublevelInterleaving

section SublevelDiagStability

variable {X : Type u} [TopologicalSpace X] {ι : Type*}

/-- Diagonal `ε`-interleaving in `TopCat` between multiparameter sublevel filtrations on `ι → ℝ`
when `|f x i - g x i| ≤ ε` coordinatewise. -/
@[expose]
def sublevelDiagInterleaving {f g : X → ι → ℝ} {ε : ℝ≥0}
    (hε : ∀ (x : X) (i : ι), |f x i - g x i| ≤ (ε : ℝ)) :
    Interleaving (TauCeti.sublevelFunctor f) (TauCeti.sublevelFunctor g)
      (monotone_shift_nonneg (Preorder.monotone_diagShiftRay ι) ε) :=
  sublevelInterleaving (monotone_shift_nonneg (Preorder.monotone_diagShiftRay ι) ε)
    (fun x i ↦ by
      have h := (le_abs_self (f x i - g x i)).trans (hε x i)
      simpa only [Pi.add_apply, Preorder.diagShiftRay_apply] using sub_le_iff_le_add'.mp h)
    (fun x i ↦ by
      have h := (neg_sub (f x i) (g x i) ▸ neg_le_abs (f x i - g x i)).trans (hε x i)
      simpa only [Pi.add_apply, Preorder.diagShiftRay_apply] using sub_le_iff_le_add'.mp h)

/-- Definitional unfolding of `PaperLib.CategoryTheory.sublevelDiagInterleaving`. -/
lemma sublevelDiagInterleaving_def {f g : X → ι → ℝ} {ε : ℝ≥0}
    (hε : ∀ (x : X) (i : ι), |f x i - g x i| ≤ (ε : ℝ)) :
    sublevelDiagInterleaving hε =
      sublevelInterleaving (monotone_shift_nonneg (Preorder.monotone_diagShiftRay ι) ε)
        (fun x i ↦ by
          have h := (le_abs_self (f x i - g x i)).trans (hε x i)
          simpa only [Pi.add_apply, Preorder.diagShiftRay_apply] using sub_le_iff_le_add'.mp h)
        (fun x i ↦ by
          have h := (neg_sub (f x i) (g x i) ▸ neg_le_abs (f x i - g x i)).trans (hε x i)
          simpa only [Pi.add_apply, Preorder.diagShiftRay_apply] using sub_le_iff_le_add'.mp h) :=
  rfl

/-- Forward shift component at `p` of `PaperLib.CategoryTheory.sublevelDiagInterleaving`. -/
@[simp, grind =]
lemma sublevelDiagInterleaving_φ {f g : X → ι → ℝ} {ε : ℝ≥0}
    (hε : ∀ (x : X) (i : ι), |f x i - g x i| ≤ (ε : ℝ)) (p : ι → ℝ) :
    (sublevelDiagInterleaving hε).φ p =
      TopCat.ofHom (ContinuousMap.inclusion
        (show {x : X | f x ≤ p} ⊆ {x : X | g x ≤ p + Preorder.diagShiftRay ι ε} from
          fun x hx i ↦ by
            have h := (neg_sub (f x i) (g x i) ▸ neg_le_abs (f x i - g x i)).trans (hε x i)
            exact (sub_le_iff_le_add'.mp h).trans (add_le_add_left (hx i) (ε : ℝ)))) :=
  rfl

/-- Backward shift component at `p` of `PaperLib.CategoryTheory.sublevelDiagInterleaving`. -/
@[simp, grind =]
lemma sublevelDiagInterleaving_ψ {f g : X → ι → ℝ} {ε : ℝ≥0}
    (hε : ∀ (x : X) (i : ι), |f x i - g x i| ≤ (ε : ℝ)) (p : ι → ℝ) :
    (sublevelDiagInterleaving hε).ψ p =
      TopCat.ofHom (ContinuousMap.inclusion
        (show {x : X | g x ≤ p} ⊆ {x : X | f x ≤ p + Preorder.diagShiftRay ι ε} from
          fun x hx i ↦ by
            have h := (le_abs_self (f x i - g x i)).trans (hε x i)
            exact (sub_le_iff_le_add'.mp h).trans (add_le_add_left (hx i) (ε : ℝ)))) :=
  rfl

/-- Topological `L^∞` stability of multiparameter sublevel filtrations: if `|f x i - g x i| ≤ ε`
for every `x : X` and `i : ι`, then the diagonal interleaving distance between
`TauCeti.sublevelFunctor f` and `TauCeti.sublevelFunctor g` is at most `ε`. -/
theorem diagInterleavingDist_sublevelFunctor_le {f g : X → ι → ℝ} {ε : ℝ≥0}
    (hε : ∀ (x : X) (i : ι), |f x i - g x i| ≤ (ε : ℝ)) :
    diagInterleavingDist (TauCeti.sublevelFunctor f) (TauCeti.sublevelFunctor g) ≤
      (ε : ℝ≥0∞) := by
  rw [diagInterleavingDist_def]
  exact interleavingDist_le_of_interleaving (sublevelDiagInterleaving hε)

end SublevelDiagStability

end PaperLib.CategoryTheory

namespace PaperLib.AlgebraicTopology

open _root_.AlgebraicTopology _root_.CategoryTheory PaperLib.CategoryTheory

section SublevelHomologyStability

variable {X : Type u} [TopologicalSpace X]
variable (C : Type v) [Category.{w} C] [Limits.HasCoproducts.{u} C] [Preadditive C]
  [CategoryWithHomology C] (R : C) (n : ℕ)

section GeneralPoset

variable {P : Type*} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P]

/-- Homological `v`-interleaving between multiparameter sublevel persistent singular homology
functors induced by `f x ≤ g x + v` and `g x ≤ f x + v` for `0 ≤ v`. -/
@[expose]
noncomputable def sublevelPersistentHomologyInterleaving {f g : X → P} {v : P} (hv : 0 ≤ v)
    (hfg : ∀ x : X, f x ≤ g x + v) (hgf : ∀ x : X, g x ≤ f x + v) :
    Interleaving (sublevelPersistentHomologyFunctor f C R n)
      (sublevelPersistentHomologyFunctor g C R n) hv :=
  (PaperLib.CategoryTheory.sublevelInterleaving hv hfg hgf).whiskerRight
    ((singularHomologyFunctor C n).obj R)

/-- Definitional unfolding of
`PaperLib.AlgebraicTopology.sublevelPersistentHomologyInterleaving`. -/
lemma sublevelPersistentHomologyInterleaving_def {f g : X → P} {v : P} (hv : 0 ≤ v)
    (hfg : ∀ x : X, f x ≤ g x + v) (hgf : ∀ x : X, g x ≤ f x + v) :
    sublevelPersistentHomologyInterleaving C R n hv hfg hgf =
      (PaperLib.CategoryTheory.sublevelInterleaving hv hfg hgf).whiskerRight
        ((singularHomologyFunctor C n).obj R) :=
  rfl

/-- Forward shift component at `p` of
`PaperLib.AlgebraicTopology.sublevelPersistentHomologyInterleaving`. -/
@[simp, grind =]
lemma sublevelPersistentHomologyInterleaving_φ {f g : X → P} {v : P} (hv : 0 ≤ v)
    (hfg : ∀ x : X, f x ≤ g x + v) (hgf : ∀ x : X, g x ≤ f x + v) (p : P) :
    (sublevelPersistentHomologyInterleaving C R n hv hfg hgf).φ p =
      ((singularHomologyFunctor C n).obj R).map
        ((PaperLib.CategoryTheory.sublevelInterleaving hv hfg hgf).φ p) :=
  rfl

/-- Backward shift component at `p` of
`PaperLib.AlgebraicTopology.sublevelPersistentHomologyInterleaving`. -/
@[simp, grind =]
lemma sublevelPersistentHomologyInterleaving_ψ {f g : X → P} {v : P} (hv : 0 ≤ v)
    (hfg : ∀ x : X, f x ≤ g x + v) (hgf : ∀ x : X, g x ≤ f x + v) (p : P) :
    (sublevelPersistentHomologyInterleaving C R n hv hfg hgf).ψ p =
      ((singularHomologyFunctor C n).obj R).map
        ((PaperLib.CategoryTheory.sublevelInterleaving hv hfg hgf).ψ p) :=
  rfl

end GeneralPoset

section DiagPoset

variable {ι : Type*}

/-- Persistent singular homology contracts the diagonal interleaving distance of multiparameter
sublevel filtrations on `ι → ℝ`. -/
theorem diagInterleavingDist_sublevelPersistentHomology_le_sublevel (f g : X → ι → ℝ) :
    diagInterleavingDist (sublevelPersistentHomologyFunctor f C R n)
      (sublevelPersistentHomologyFunctor g C R n) ≤
      diagInterleavingDist (TauCeti.sublevelFunctor f) (TauCeti.sublevelFunctor g) := by
  rw [diagInterleavingDist_def, diagInterleavingDist_def,
    sublevelPersistentHomologyFunctor_def, sublevelPersistentHomologyFunctor_def]
  exact interleavingDist_whiskerRight_le
    (Preorder.diagShiftRay ι) (Preorder.monotone_diagShiftRay ι)
    (TauCeti.sublevelFunctor f) (TauCeti.sublevelFunctor g) ((singularHomologyFunctor C n).obj R)

/-- Homological `L^∞` stability of multiparameter sublevel persistent singular homology on
`ι → ℝ`: if `|f x i - g x i| ≤ ε` coordinatewise, then the diagonal interleaving distance between
the persistent singular homology diagrams of `f` and `g` is at most `ε`. -/
theorem diagInterleavingDist_sublevelPersistentHomology_le {f g : X → ι → ℝ} {ε : ℝ≥0}
    (hε : ∀ (x : X) (i : ι), |f x i - g x i| ≤ (ε : ℝ)) :
    diagInterleavingDist (sublevelPersistentHomologyFunctor f C R n)
      (sublevelPersistentHomologyFunctor g C R n) ≤ (ε : ℝ≥0∞) :=
  (diagInterleavingDist_sublevelPersistentHomology_le_sublevel C R n f g).trans
    (PaperLib.CategoryTheory.diagInterleavingDist_sublevelFunctor_le hε)

end DiagPoset

end SublevelHomologyStability

end PaperLib.AlgebraicTopology

/-! ### Function–Vietoris–Rips bifiltrations and metric-function stability -/

namespace PaperLib.PreAbstractSimplicialComplex

open _root_.CategoryTheory PaperLib.CategoryTheory

attribute [local instance 2000]
  _root_.Preorder.smallCategory _root_.CategoryTheory.Category.toCategoryStruct

section FunctionRipsDefs

variable {X : Type*} {P : Type*} [Preorder P]

/-- Function–Vietoris–Rips abstract simplicial precomplex `VR(X, d, f)_{r, p}` associated to an
explicit pseudometric structure `d : PseudoMetricSpace X`, a function `f : X → P`, a metric scale
`r : ℝ`, and a function threshold `p : P`, whose faces are the nonempty finite subsets `σ` of `X`
satisfying `dist x y ≤ r` for all `x, y ∈ σ` and `f x ≤ p` for all `x ∈ σ`. -/
@[expose]
def functionRipsComplexOfPseudoMetric (d : PseudoMetricSpace X) (f : X → P) (r : ℝ) (p : P) :
    PreAbstractSimplicialComplex X where
  faces := {σ : Finset X |
    σ.Nonempty ∧ (∀ x ∈ σ, ∀ y ∈ σ, @dist X d.toDist x y ≤ r) ∧ ∀ x ∈ σ, f x ≤ p}
  isRelLowerSet_faces := fun {_} ⟨hσne, hdist, hf⟩ ↦
    ⟨hσne, fun _ hτσ hτne ↦
      ⟨hτne, fun x hx y hy ↦ hdist x (hτσ hx) y (hτσ hy), fun x hx ↦ hf x (hτσ hx)⟩⟩

/-- Definitional unfolding of
`PaperLib.PreAbstractSimplicialComplex.functionRipsComplexOfPseudoMetric`. -/
lemma functionRipsComplexOfPseudoMetric_def (d : PseudoMetricSpace X) (f : X → P) (r : ℝ) (p : P) :
    functionRipsComplexOfPseudoMetric d f r p =
      { faces := {σ : Finset X |
          σ.Nonempty ∧ (∀ x ∈ σ, ∀ y ∈ σ, @dist X d.toDist x y ≤ r) ∧ ∀ x ∈ σ, f x ≤ p}
        isRelLowerSet_faces := fun {_} ⟨hσne, hdist, hf⟩ ↦
          ⟨hσne, fun _ hτσ hτne ↦
            ⟨hτne, fun x hx y hy ↦ hdist x (hτσ hx) y (hτσ hy), fun x hx ↦ hf x (hτσ hx)⟩⟩ } :=
  rfl

/-- Face membership characterization for
`PaperLib.PreAbstractSimplicialComplex.functionRipsComplexOfPseudoMetric`. -/
@[grind =]
lemma mem_functionRipsComplexOfPseudoMetric_iff {d : PseudoMetricSpace X} {f : X → P} {r : ℝ}
    {p : P} {σ : Finset X} :
    σ ∈ functionRipsComplexOfPseudoMetric d f r p ↔
      σ.Nonempty ∧ (∀ x ∈ σ, ∀ y ∈ σ, @dist X d.toDist x y ≤ r) ∧ ∀ x ∈ σ, f x ≤ p :=
  Iff.rfl

/-- Monotonicity of
`PaperLib.PreAbstractSimplicialComplex.functionRipsComplexOfPseudoMetric` in `(r, p)`. -/
lemma functionRipsComplexOfPseudoMetric_mono (d : PseudoMetricSpace X) (f : X → P)
    {r₁ r₂ : ℝ} {p₁ p₂ : P} (hr : r₁ ≤ r₂) (hp : p₁ ≤ p₂) :
    functionRipsComplexOfPseudoMetric d f r₁ p₁ ≤ functionRipsComplexOfPseudoMetric d f r₂ p₂ :=
  fun _ ⟨hne, hdist, hf⟩ ↦
    ⟨hne, fun x hx y hy ↦ (hdist x hx y hy).trans hr, fun x hx ↦ (hf x hx).trans hp⟩

/-- At any negative metric scale `r < 0`, the Function–Vietoris–Rips precomplex
`functionRipsComplexOfPseudoMetric d f r p` has no faces and equals `⊥`. -/
theorem functionRipsComplexOfPseudoMetric_eq_bot_of_neg (d : PseudoMetricSpace X) (f : X → P)
    {r : ℝ} (hr : r < 0) (p : P) :
    functionRipsComplexOfPseudoMetric d f r p = ⊥ := by
  refine le_bot_iff.mp fun σ ⟨⟨x, hx⟩, hdist, _⟩ ↦ ?_
  have hxx : @dist X d.toDist x x ≤ r := hdist x hx x hx
  rw [@dist_self X d x] at hxx
  exact not_lt_of_ge hxx hr

/-- For any nonnegative metric scale `0 ≤ r`, a singleton `{x}` belongs to
`functionRipsComplexOfPseudoMetric d f r p` if and only if `f x ≤ p`. -/
theorem singleton_mem_functionRipsComplexOfPseudoMetric_iff_of_nonneg (d : PseudoMetricSpace X)
    (f : X → P) {r : ℝ} (hr : 0 ≤ r) {x : X} {p : P} :
    ({x} : Finset X) ∈ functionRipsComplexOfPseudoMetric d f r p ↔ f x ≤ p := by
  rw [mem_functionRipsComplexOfPseudoMetric_iff]
  refine ⟨fun ⟨_, _, hf⟩ ↦ hf x (Finset.mem_singleton_self x),
    fun hfx ↦ ⟨Finset.singleton_nonempty x, fun u hu v hv ↦ ?_, fun u hu ↦ ?_⟩⟩
  · rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv, @dist_self X d x]
    exact hr
  · rwa [Finset.mem_singleton.mp hu]

/-- Function–Vietoris–Rips bifiltration functor on `ℝ × P` associated to an explicit pseudometric
`d : PseudoMetricSpace X` and function `f : X → P`. -/
@[expose]
def functionRipsFunctorOfPseudoMetric (d : PseudoMetricSpace X) (f : X → P) :
    Preorder.Diagram (ℝ × P) (PreAbstractSimplicialComplex X) where
  obj q := functionRipsComplexOfPseudoMetric d f q.1 q.2
  map h := homOfLE (functionRipsComplexOfPseudoMetric_mono d f h.le.1 h.le.2)

/-- Definitional unfolding of
`PaperLib.PreAbstractSimplicialComplex.functionRipsFunctorOfPseudoMetric`. -/
lemma functionRipsFunctorOfPseudoMetric_def (d : PseudoMetricSpace X) (f : X → P) :
    functionRipsFunctorOfPseudoMetric d f =
      { obj := fun q ↦ functionRipsComplexOfPseudoMetric d f q.1 q.2
        map := fun h ↦ homOfLE (functionRipsComplexOfPseudoMetric_mono d f h.le.1 h.le.2) } :=
  rfl

/-- Object evaluation of
`PaperLib.PreAbstractSimplicialComplex.functionRipsFunctorOfPseudoMetric` at `q`. -/
@[simp, grind =]
lemma functionRipsFunctorOfPseudoMetric_obj (d : PseudoMetricSpace X) (f : X → P) (q : ℝ × P) :
    (functionRipsFunctorOfPseudoMetric d f).obj q = functionRipsComplexOfPseudoMetric d f q.1 q.2 :=
  rfl

/-- Morphism action of `PaperLib.PreAbstractSimplicialComplex.functionRipsFunctorOfPseudoMetric`
on `h : q₁ ⟶ q₂`. -/
@[simp]
lemma functionRipsFunctorOfPseudoMetric_map (d : PseudoMetricSpace X) (f : X → P)
    {q₁ q₂ : ℝ × P} (h : q₁ ⟶ q₂) :
    (functionRipsFunctorOfPseudoMetric d f).map h =
      homOfLE (functionRipsComplexOfPseudoMetric_mono d f h.le.1 h.le.2) :=
  rfl

section AmbientPseudoMetric

variable [instX : PseudoMetricSpace X]

/-- Function–Vietoris–Rips abstract simplicial precomplex `VR(X, f)_{r, p}` on a pseudometric
space `X`, consisting of nonempty finite subsets `σ` with pairwise distance at most `r` and
`f ≤ p` on `σ`. -/
@[expose]
def functionRips (f : X → P) (r : ℝ) (p : P) : PreAbstractSimplicialComplex X :=
  functionRipsComplexOfPseudoMetric instX f r p

/-- Definitional unfolding of `PaperLib.PreAbstractSimplicialComplex.functionRips`. -/
lemma functionRips_def (f : X → P) (r : ℝ) (p : P) :
    functionRips f r p = functionRipsComplexOfPseudoMetric instX f r p :=
  rfl

/-- Face membership characterization for `PaperLib.PreAbstractSimplicialComplex.functionRips`. -/
@[grind =]
lemma mem_functionRips_iff {f : X → P} {r : ℝ} {p : P} {σ : Finset X} :
    σ ∈ functionRips f r p ↔
      σ.Nonempty ∧ (∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ r) ∧ ∀ x ∈ σ, f x ≤ p :=
  Iff.rfl

/-- Monotonicity of `PaperLib.PreAbstractSimplicialComplex.functionRips` in `(r, p)`. -/
lemma functionRips_mono (f : X → P) {r₁ r₂ : ℝ} {p₁ p₂ : P} (hr : r₁ ≤ r₂) (hp : p₁ ≤ p₂) :
    functionRips f r₁ p₁ ≤ functionRips f r₂ p₂ :=
  functionRipsComplexOfPseudoMetric_mono instX f hr hp

/-- At any negative metric scale `r < 0`, `functionRips f r p` equals `⊥`. -/
theorem functionRips_eq_bot_of_neg (f : X → P) {r : ℝ} (hr : r < 0) (p : P) :
    functionRips f r p = ⊥ :=
  functionRipsComplexOfPseudoMetric_eq_bot_of_neg instX f hr p

/-- For any nonnegative metric scale `0 ≤ r`, `{x} ∈ functionRips f r p ↔ f x ≤ p`. -/
theorem singleton_mem_functionRips_iff_of_nonneg (f : X → P) {r : ℝ} (hr : 0 ≤ r) {x : X} {p : P} :
    ({x} : Finset X) ∈ functionRips f r p ↔ f x ≤ p :=
  singleton_mem_functionRipsComplexOfPseudoMetric_iff_of_nonneg instX f hr

/-- Function–Vietoris–Rips bifiltration functor on `ℝ × P` for a pseudometric space `X` and
function `f : X → P`. -/
@[expose]
def functionRipsFunctor (f : X → P) :
    Preorder.Diagram (ℝ × P) (PreAbstractSimplicialComplex X) :=
  functionRipsFunctorOfPseudoMetric instX f

/-- Definitional unfolding of `PaperLib.PreAbstractSimplicialComplex.functionRipsFunctor`. -/
lemma functionRipsFunctor_def (f : X → P) :
    functionRipsFunctor f = functionRipsFunctorOfPseudoMetric instX f :=
  rfl

/-- Object evaluation of `PaperLib.PreAbstractSimplicialComplex.functionRipsFunctor` at `q`. -/
@[simp, grind =]
lemma functionRipsFunctor_obj (f : X → P) (q : ℝ × P) :
    (functionRipsFunctor f).obj q = functionRips f q.1 q.2 :=
  rfl

/-- Morphism action of `PaperLib.PreAbstractSimplicialComplex.functionRipsFunctor` on
`h : q₁ ⟶ q₂`. -/
@[simp]
lemma functionRipsFunctor_map (f : X → P) {q₁ q₂ : ℝ × P} (h : q₁ ⟶ q₂) :
    (functionRipsFunctor f).map h = homOfLE (functionRips_mono f h.le.1 h.le.2) :=
  rfl

end AmbientPseudoMetric

end FunctionRipsDefs

section FunctionRipsStability

variable {X : Type*} {P : Type*} [AddCommMonoid P] [Preorder P] [IsOrderedAddMonoid P]

/-- Inclusion of Function–Vietoris–Rips precomplexes under one-sided pairwise metric distortion
`dist₂ x y ≤ dist₁ x y + δ` and function perturbation `g x ≤ f x + v`. -/
lemma functionRipsComplexOfPseudoMetric_le_shift {d₁ d₂ : PseudoMetricSpace X} {δ : ℝ}
    (hdist : ∀ x y : X, @dist X d₂.toDist x y ≤ @dist X d₁.toDist x y + δ)
    {f g : X → P} {v : P} (hgf : ∀ x : X, g x ≤ f x + v) (r : ℝ) (p : P) :
    functionRipsComplexOfPseudoMetric d₁ f r p ≤
      functionRipsComplexOfPseudoMetric d₂ g (r + δ) (p + v) :=
  fun _ ⟨hne, hd, hf⟩ ↦
    ⟨hne, fun x hx y hy ↦ (hdist x y).trans (add_le_add_left (hd x hx y hy) δ),
      fun x hx ↦ (hgf x).trans (add_le_add_left (hf x hx) v)⟩

/-- Metric-function `(δ, v)`-interleaving stability of Function–Vietoris–Rips bifiltrations: if two
pseudometrics `d₁, d₂` on `X` satisfy `|dist₁ x y - dist₂ x y| ≤ δ` (`δ : ℝ≥0`) and two functions
`f, g : X → P` satisfy `f x ≤ g x + v` and `g x ≤ f x + v` (`0 ≤ v`), then their
Function–Vietoris–Rips bifiltration functors on `ℝ × P` are `((δ : ℝ), v)`-interleaved. -/
@[expose]
def functionRipsInterleaving {d₁ d₂ : PseudoMetricSpace X} {δ : ℝ≥0}
    (hdist : ∀ x y : X, |@dist X d₁.toDist x y - @dist X d₂.toDist x y| ≤ (δ : ℝ))
    {f g : X → P} {v : P} (hv : 0 ≤ v)
    (hfg : ∀ x : X, f x ≤ g x + v) (hgf : ∀ x : X, g x ≤ f x + v) :
    Interleaving (functionRipsFunctorOfPseudoMetric d₁ f) (functionRipsFunctorOfPseudoMetric d₂ g)
      (Prod.mk_le_mk.mpr ⟨NNReal.coe_nonneg δ, hv⟩ : (0 : ℝ × P) ≤ ((δ : ℝ), v)) where
  φ q := homOfLE (functionRipsComplexOfPseudoMetric_le_shift
    (fun x y ↦ sub_le_iff_le_add'.mp ((neg_sub (@dist X d₁.toDist x y) (@dist X d₂.toDist x y) ▸
      neg_le_abs (@dist X d₁.toDist x y - @dist X d₂.toDist x y)).trans (hdist x y)))
    hgf q.1 q.2)
  ψ q := homOfLE (functionRipsComplexOfPseudoMetric_le_shift
    (fun x y ↦ sub_le_iff_le_add'.mp
      ((le_abs_self (@dist X d₁.toDist x y - @dist X d₂.toDist x y)).trans (hdist x y)))
    hfg q.1 q.2)
  naturality_φ _ := Subsingleton.elim _ _
  naturality_ψ _ := Subsingleton.elim _ _
  φ_ψ _ := Subsingleton.elim _ _
  ψ_φ _ := Subsingleton.elim _ _

/-- Definitional unfolding of `PaperLib.PreAbstractSimplicialComplex.functionRipsInterleaving`. -/
lemma functionRipsInterleaving_def {d₁ d₂ : PseudoMetricSpace X} {δ : ℝ≥0}
    (hdist : ∀ x y : X, |@dist X d₁.toDist x y - @dist X d₂.toDist x y| ≤ (δ : ℝ))
    {f g : X → P} {v : P} (hv : 0 ≤ v)
    (hfg : ∀ x : X, f x ≤ g x + v) (hgf : ∀ x : X, g x ≤ f x + v) :
    functionRipsInterleaving hdist hv hfg hgf =
      { φ := fun q ↦ homOfLE (functionRipsComplexOfPseudoMetric_le_shift
          (fun x y ↦ sub_le_iff_le_add'.mp
            ((neg_sub (@dist X d₁.toDist x y) (@dist X d₂.toDist x y) ▸
              neg_le_abs (@dist X d₁.toDist x y - @dist X d₂.toDist x y)).trans (hdist x y)))
          hgf q.1 q.2)
        ψ := fun q ↦ homOfLE (functionRipsComplexOfPseudoMetric_le_shift
          (fun x y ↦ sub_le_iff_le_add'.mp
            ((le_abs_self (@dist X d₁.toDist x y - @dist X d₂.toDist x y)).trans (hdist x y)))
          hfg q.1 q.2)
        naturality_φ := fun _ ↦ Subsingleton.elim _ _
        naturality_ψ := fun _ ↦ Subsingleton.elim _ _
        φ_ψ := fun _ ↦ Subsingleton.elim _ _
        ψ_φ := fun _ ↦ Subsingleton.elim _ _ } :=
  rfl

/-- Forward shift component at `q` of
`PaperLib.PreAbstractSimplicialComplex.functionRipsInterleaving`. -/
@[simp, grind =]
lemma functionRipsInterleaving_φ {d₁ d₂ : PseudoMetricSpace X} {δ : ℝ≥0}
    (hdist : ∀ x y : X, |@dist X d₁.toDist x y - @dist X d₂.toDist x y| ≤ (δ : ℝ))
    {f g : X → P} {v : P} (hv : 0 ≤ v)
    (hfg : ∀ x : X, f x ≤ g x + v) (hgf : ∀ x : X, g x ≤ f x + v) (q : ℝ × P) :
    (functionRipsInterleaving hdist hv hfg hgf).φ q =
      homOfLE (functionRipsComplexOfPseudoMetric_le_shift
        (fun x y ↦ sub_le_iff_le_add'.mp
          ((neg_sub (@dist X d₁.toDist x y) (@dist X d₂.toDist x y) ▸
            neg_le_abs (@dist X d₁.toDist x y - @dist X d₂.toDist x y)).trans (hdist x y)))
        hgf q.1 q.2) :=
  rfl

/-- Backward shift component at `q` of
`PaperLib.PreAbstractSimplicialComplex.functionRipsInterleaving`. -/
@[simp, grind =]
lemma functionRipsInterleaving_ψ {d₁ d₂ : PseudoMetricSpace X} {δ : ℝ≥0}
    (hdist : ∀ x y : X, |@dist X d₁.toDist x y - @dist X d₂.toDist x y| ≤ (δ : ℝ))
    {f g : X → P} {v : P} (hv : 0 ≤ v)
    (hfg : ∀ x : X, f x ≤ g x + v) (hgf : ∀ x : X, g x ≤ f x + v) (q : ℝ × P) :
    (functionRipsInterleaving hdist hv hfg hgf).ψ q =
      homOfLE (functionRipsComplexOfPseudoMetric_le_shift
        (fun x y ↦ sub_le_iff_le_add'.mp
          ((le_abs_self (@dist X d₁.toDist x y - @dist X d₂.toDist x y)).trans (hdist x y)))
        hfg q.1 q.2) :=
  rfl

/-- Specialization of `PaperLib.PreAbstractSimplicialComplex.functionRipsInterleaving` to a fixed
ambient pseudometric space `X` (`δ = 0`), yielding a `(0, v)`-interleaving between
`functionRipsFunctor f` and `functionRipsFunctor g`. -/
@[expose]
def functionRipsInterleavingOfFixedMetric [PseudoMetricSpace X] {f g : X → P} {v : P} (hv : 0 ≤ v)
    (hfg : ∀ x : X, f x ≤ g x + v) (hgf : ∀ x : X, g x ≤ f x + v) :
    Interleaving (functionRipsFunctor f) (functionRipsFunctor g)
      (Prod.mk_le_mk.mpr ⟨le_rfl, hv⟩ : (0 : ℝ × P) ≤ ((0 : ℝ), v)) :=
  functionRipsInterleaving (δ := 0) (fun x y ↦ by simp) hv hfg hgf

/-- Definitional unfolding of
`PaperLib.PreAbstractSimplicialComplex.functionRipsInterleavingOfFixedMetric`. -/
lemma functionRipsInterleavingOfFixedMetric_def [PseudoMetricSpace X] {f g : X → P} {v : P}
    (hv : 0 ≤ v) (hfg : ∀ x : X, f x ≤ g x + v) (hgf : ∀ x : X, g x ≤ f x + v) :
    functionRipsInterleavingOfFixedMetric hv hfg hgf =
      functionRipsInterleaving (δ := 0) (fun x y ↦ by simp) hv hfg hgf :=
  rfl

/-- Forward shift component at `q` of
`PaperLib.PreAbstractSimplicialComplex.functionRipsInterleavingOfFixedMetric`. -/
@[simp, grind =]
lemma functionRipsInterleavingOfFixedMetric_φ [PseudoMetricSpace X] {f g : X → P} {v : P}
    (hv : 0 ≤ v) (hfg : ∀ x : X, f x ≤ g x + v) (hgf : ∀ x : X, g x ≤ f x + v) (q : ℝ × P) :
    (functionRipsInterleavingOfFixedMetric hv hfg hgf).φ q =
      homOfLE (functionRipsComplexOfPseudoMetric_le_shift
        (fun x y ↦ (add_zero (dist x y)).symm.le) hgf q.1 q.2) :=
  rfl

/-- Backward shift component at `q` of
`PaperLib.PreAbstractSimplicialComplex.functionRipsInterleavingOfFixedMetric`. -/
@[simp, grind =]
lemma functionRipsInterleavingOfFixedMetric_ψ [PseudoMetricSpace X] {f g : X → P} {v : P}
    (hv : 0 ≤ v) (hfg : ∀ x : X, f x ≤ g x + v) (hgf : ∀ x : X, g x ≤ f x + v) (q : ℝ × P) :
    (functionRipsInterleavingOfFixedMetric hv hfg hgf).ψ q =
      homOfLE (functionRipsComplexOfPseudoMetric_le_shift
        (fun x y ↦ (add_zero (dist x y)).symm.le) hfg q.1 q.2) :=
  rfl

end FunctionRipsStability

section RealFunctionRipsDiagonalStability

variable {X : Type*}

/-- Presentation of the real-valued Function–Vietoris–Rips bifiltration
`(r, p) ↦ VR(X, d, f)_{r, p}` as a 2-parameter persistence diagram on `Fin 2 → ℝ`
(`p ↦ VR(X, d, f)_{p 0, p 1}`). -/
@[expose]
def realFunctionRipsFunctorOfPseudoMetric (d : PseudoMetricSpace X) (f : X → ℝ) :
    Preorder.Diagram (Fin 2 → ℝ) (PreAbstractSimplicialComplex X) where
  obj p := functionRipsComplexOfPseudoMetric d f (p 0) (p 1)
  map h := homOfLE (functionRipsComplexOfPseudoMetric_mono d f (h.le 0) (h.le 1))

/-- Definitional unfolding of
`PaperLib.PreAbstractSimplicialComplex.realFunctionRipsFunctorOfPseudoMetric`. -/
lemma realFunctionRipsFunctorOfPseudoMetric_def (d : PseudoMetricSpace X) (f : X → ℝ) :
    realFunctionRipsFunctorOfPseudoMetric d f =
      { obj := fun p ↦ functionRipsComplexOfPseudoMetric d f (p 0) (p 1)
        map := fun h ↦ homOfLE (functionRipsComplexOfPseudoMetric_mono d f (h.le 0) (h.le 1)) } :=
  rfl

/-- Object evaluation of
`PaperLib.PreAbstractSimplicialComplex.realFunctionRipsFunctorOfPseudoMetric` at `p`. -/
@[simp, grind =]
lemma realFunctionRipsFunctorOfPseudoMetric_obj (d : PseudoMetricSpace X) (f : X → ℝ)
    (p : Fin 2 → ℝ) :
    (realFunctionRipsFunctorOfPseudoMetric d f).obj p =
      functionRipsComplexOfPseudoMetric d f (p 0) (p 1) :=
  rfl

/-- Morphism action of
`PaperLib.PreAbstractSimplicialComplex.realFunctionRipsFunctorOfPseudoMetric` on `h : p ⟶ q`. -/
@[simp]
lemma realFunctionRipsFunctorOfPseudoMetric_map (d : PseudoMetricSpace X) (f : X → ℝ)
    {p q : Fin 2 → ℝ} (h : p ⟶ q) :
    (realFunctionRipsFunctorOfPseudoMetric d f).map h =
      homOfLE (functionRipsComplexOfPseudoMetric_mono d f (h.le 0) (h.le 1)) :=
  rfl

section AmbientRealFunctionRips

variable [instX : PseudoMetricSpace X]

/-- Ambient-pseudometric 2-parameter `Fin 2 → ℝ` presentation of the real-valued
Function–Vietoris–Rips bifiltration `p ↦ VR(X, f)_{p 0, p 1}`. -/
@[expose]
def realFunctionRipsFunctor (f : X → ℝ) :
    Preorder.Diagram (Fin 2 → ℝ) (PreAbstractSimplicialComplex X) :=
  realFunctionRipsFunctorOfPseudoMetric instX f

/-- Definitional unfolding of `PaperLib.PreAbstractSimplicialComplex.realFunctionRipsFunctor`. -/
lemma realFunctionRipsFunctor_def (f : X → ℝ) :
    realFunctionRipsFunctor f = realFunctionRipsFunctorOfPseudoMetric instX f :=
  rfl

/-- Object evaluation of `PaperLib.PreAbstractSimplicialComplex.realFunctionRipsFunctor` at `p`. -/
@[simp, grind =]
lemma realFunctionRipsFunctor_obj (f : X → ℝ) (p : Fin 2 → ℝ) :
    (realFunctionRipsFunctor f).obj p = functionRips f (p 0) (p 1) :=
  rfl

/-- Morphism action of `PaperLib.PreAbstractSimplicialComplex.realFunctionRipsFunctor` on
`h : p ⟶ q`. -/
@[simp]
lemma realFunctionRipsFunctor_map (f : X → ℝ) {p q : Fin 2 → ℝ} (h : p ⟶ q) :
    (realFunctionRipsFunctor f).map h = homOfLE (functionRips_mono f (h.le 0) (h.le 1)) :=
  rfl

end AmbientRealFunctionRips

/-- Diagonal `ε`-interleaving on `Fin 2 → ℝ` between real-valued Function–Vietoris–Rips
bifiltrations when `|dist₁ x y - dist₂ x y| ≤ ε` and `|f x - g x| ≤ ε`, obtained from
`functionRipsInterleaving` on `ℝ × ℝ`. -/
@[expose]
def realFunctionRipsDiagInterleavingOfPseudoMetric {d₁ d₂ : PseudoMetricSpace X}
    {f g : X → ℝ} {ε : ℝ≥0}
    (hdist : ∀ x y : X, |@dist X d₁.toDist x y - @dist X d₂.toDist x y| ≤ (ε : ℝ))
    (hf : ∀ x : X, |f x - g x| ≤ (ε : ℝ)) :
    Interleaving (realFunctionRipsFunctorOfPseudoMetric d₁ f)
      (realFunctionRipsFunctorOfPseudoMetric d₂ g)
      (PaperLib.CategoryTheory.monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin 2)) ε) :=
  let I := functionRipsInterleaving hdist (NNReal.coe_nonneg ε)
    (fun x ↦ sub_le_iff_le_add'.mp ((le_abs_self (f x - g x)).trans (hf x)))
    (fun x ↦ sub_le_iff_le_add'.mp
      ((neg_sub (f x) (g x) ▸ neg_le_abs (f x - g x)).trans (hf x)))
  { φ := fun p ↦ I.φ (p 0, p 1)
    ψ := fun p ↦ I.ψ (p 0, p 1)
    naturality_φ := fun _ ↦ Subsingleton.elim _ _
    naturality_ψ := fun _ ↦ Subsingleton.elim _ _
    φ_ψ := fun _ ↦ Subsingleton.elim _ _
    ψ_φ := fun _ ↦ Subsingleton.elim _ _ }

/-- Definitional unfolding of
`PaperLib.PreAbstractSimplicialComplex.realFunctionRipsDiagInterleavingOfPseudoMetric`. -/
lemma realFunctionRipsDiagInterleavingOfPseudoMetric_def {d₁ d₂ : PseudoMetricSpace X}
    {f g : X → ℝ} {ε : ℝ≥0}
    (hdist : ∀ x y : X, |@dist X d₁.toDist x y - @dist X d₂.toDist x y| ≤ (ε : ℝ))
    (hf : ∀ x : X, |f x - g x| ≤ (ε : ℝ)) :
    realFunctionRipsDiagInterleavingOfPseudoMetric hdist hf =
      let I := functionRipsInterleaving hdist (NNReal.coe_nonneg ε)
        (fun x ↦ sub_le_iff_le_add'.mp ((le_abs_self (f x - g x)).trans (hf x)))
        (fun x ↦ sub_le_iff_le_add'.mp
          ((neg_sub (f x) (g x) ▸ neg_le_abs (f x - g x)).trans (hf x)))
      { φ := fun p ↦ I.φ (p 0, p 1)
        ψ := fun p ↦ I.ψ (p 0, p 1)
        naturality_φ := fun _ ↦ Subsingleton.elim _ _
        naturality_ψ := fun _ ↦ Subsingleton.elim _ _
        φ_ψ := fun _ ↦ Subsingleton.elim _ _
        ψ_φ := fun _ ↦ Subsingleton.elim _ _ } :=
  rfl

/-- Forward shift component at `p` of
`PaperLib.PreAbstractSimplicialComplex.realFunctionRipsDiagInterleavingOfPseudoMetric`. -/
@[simp, grind =]
lemma realFunctionRipsDiagInterleavingOfPseudoMetric_φ {d₁ d₂ : PseudoMetricSpace X}
    {f g : X → ℝ} {ε : ℝ≥0}
    (hdist : ∀ x y : X, |@dist X d₁.toDist x y - @dist X d₂.toDist x y| ≤ (ε : ℝ))
    (hf : ∀ x : X, |f x - g x| ≤ (ε : ℝ)) (p : Fin 2 → ℝ) :
    (realFunctionRipsDiagInterleavingOfPseudoMetric hdist hf).φ p =
      homOfLE (functionRipsComplexOfPseudoMetric_le_shift
        (fun x y ↦ sub_le_iff_le_add'.mp
          ((neg_sub (@dist X d₁.toDist x y) (@dist X d₂.toDist x y) ▸
            neg_le_abs (@dist X d₁.toDist x y - @dist X d₂.toDist x y)).trans (hdist x y)))
        (fun x ↦ sub_le_iff_le_add'.mp
          ((neg_sub (f x) (g x) ▸ neg_le_abs (f x - g x)).trans (hf x)))
        (p 0) (p 1)) :=
  rfl

/-- Backward shift component at `p` of
`PaperLib.PreAbstractSimplicialComplex.realFunctionRipsDiagInterleavingOfPseudoMetric`. -/
@[simp, grind =]
lemma realFunctionRipsDiagInterleavingOfPseudoMetric_ψ {d₁ d₂ : PseudoMetricSpace X}
    {f g : X → ℝ} {ε : ℝ≥0}
    (hdist : ∀ x y : X, |@dist X d₁.toDist x y - @dist X d₂.toDist x y| ≤ (ε : ℝ))
    (hf : ∀ x : X, |f x - g x| ≤ (ε : ℝ)) (p : Fin 2 → ℝ) :
    (realFunctionRipsDiagInterleavingOfPseudoMetric hdist hf).ψ p =
      homOfLE (functionRipsComplexOfPseudoMetric_le_shift
        (fun x y ↦ sub_le_iff_le_add'.mp
          ((le_abs_self (@dist X d₁.toDist x y - @dist X d₂.toDist x y)).trans (hdist x y)))
        (fun x ↦ sub_le_iff_le_add'.mp ((le_abs_self (f x - g x)).trans (hf x)))
        (p 0) (p 1)) :=
  rfl

/-- Diagonal interleaving stability of real-valued Function–Vietoris–Rips bifiltrations: if two
pseudometrics `d₁, d₂` on `X` satisfy `|dist₁ x y - dist₂ x y| ≤ ε` and two real-valued functions
`f, g : X → ℝ` satisfy `|f x - g x| ≤ ε`, then their 2-parameter Function–Vietoris–Rips
bifiltrations have diagonal interleaving distance at most `ε`. -/
theorem diagInterleavingDist_realFunctionRipsFunctorOfPseudoMetric_le
    {d₁ d₂ : PseudoMetricSpace X} {f g : X → ℝ} {ε : ℝ≥0}
    (hdist : ∀ x y : X, |@dist X d₁.toDist x y - @dist X d₂.toDist x y| ≤ (ε : ℝ))
    (hf : ∀ x : X, |f x - g x| ≤ (ε : ℝ)) :
    diagInterleavingDist (realFunctionRipsFunctorOfPseudoMetric d₁ f)
      (realFunctionRipsFunctorOfPseudoMetric d₂ g) ≤ (ε : ℝ≥0∞) := by
  rw [diagInterleavingDist_def]
  exact interleavingDist_le_of_interleaving
    (realFunctionRipsDiagInterleavingOfPseudoMetric hdist hf)

/-- Specialization of `diagInterleavingDist_realFunctionRipsFunctorOfPseudoMetric_le` to a fixed
ambient pseudometric space `X`: if `|f x - g x| ≤ ε` for all `x : X`, then
`diagInterleavingDist (realFunctionRipsFunctor f) (realFunctionRipsFunctor g) ≤ ε`. -/
theorem diagInterleavingDist_realFunctionRipsFunctor_le [PseudoMetricSpace X]
    {f g : X → ℝ} {ε : ℝ≥0} (hf : ∀ x : X, |f x - g x| ≤ (ε : ℝ)) :
    diagInterleavingDist (realFunctionRipsFunctor f) (realFunctionRipsFunctor g) ≤ (ε : ℝ≥0∞) :=
  diagInterleavingDist_realFunctionRipsFunctorOfPseudoMetric_le (fun x y ↦ by simp) hf

end RealFunctionRipsDiagonalStability

section NonVacuityWitnesses

/-- On the nontrivial metric space `ℝ` with `f = id`, the 1-simplex `{0, 1}` is not a face of
`functionRips id 0 1` at metric scale `r = 0` because `dist 0 1 = 1 > 0`. -/
theorem pairZeroOneReal_notMem_functionRips_zero :
    ({(0 : ℝ), 1} : Finset ℝ) ∉ functionRips (id : ℝ → ℝ) 0 1 := by
  rw [mem_functionRips_iff]
  rintro ⟨_, hdist, _⟩
  have h01 : dist (0 : ℝ) 1 ≤ 0 := hdist 0 (by simp) 1 (by simp)
  norm_num [Real.dist_eq] at h01

/-- On the nontrivial metric space `ℝ` with `f = id`, the 1-simplex `{0, 1}` is a face of
`functionRips id 1 1` at metric scale `r = 1` and threshold `p = 1`. -/
theorem pairZeroOneReal_mem_functionRips_one :
    ({(0 : ℝ), 1} : Finset ℝ) ∈ functionRips (id : ℝ → ℝ) 1 1 := by
  rw [mem_functionRips_iff]
  refine ⟨⟨0, by simp⟩, fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩
  · rcases Finset.mem_insert.mp hx with rfl | hx1 <;> rcases Finset.mem_insert.mp hy with rfl | hy1
    · simp
    · rw [Finset.mem_singleton.mp hy1]; norm_num [Real.dist_eq]
    · rw [Finset.mem_singleton.mp hx1]; norm_num [Real.dist_eq]
    · rw [Finset.mem_singleton.mp hx1, Finset.mem_singleton.mp hy1]; simp
  · rcases Finset.mem_insert.mp hx with rfl | hx1
    · norm_num
    · rw [Finset.mem_singleton.mp hx1]; exact le_rfl

/-- Domain-authentic non-vacuity and non-triviality witness on `ℝ`: the Function–Vietoris–Rips
precomplex `functionRips (id : ℝ → ℝ) 0 1` contains `{0}` while excluding `{0, 1}`, and `{0, 1}`
enters at scale `r = 1`. -/
theorem exists_mem_and_notMem_functionRips_real :
    ∃ (σ τ : Finset ℝ),
      σ ∈ functionRips (id : ℝ → ℝ) 0 1 ∧
        τ ∉ functionRips (id : ℝ → ℝ) 0 1 ∧
        τ ∈ functionRips (id : ℝ → ℝ) 1 1 :=
  ⟨{0}, {0, 1}, (singleton_mem_functionRips_iff_of_nonneg id le_rfl).mpr zero_le_one,
    pairZeroOneReal_notMem_functionRips_zero, pairZeroOneReal_mem_functionRips_one⟩

end NonVacuityWitnesses

end PaperLib.PreAbstractSimplicialComplex

end
