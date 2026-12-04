module

public import PaperLib.AlgebraicTopology.SingularHomology.SphereDegree.Applications
public import PaperLib.AlgebraicTopology.SingularHomology.SphereDegree.Basic
public import PaperLib.AlgebraicTopology.SingularHomology.SphereDegree.CoeffChange
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.Cellular.Incidence
public import TauCeti.AlgebraicTopology.Cellular.Map
public import TauCeti.Topology.CWComplex.Classical.Product

import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.Homology.ModuleCat.HopfTrace
import TauCeti.AlgebraicTopology.Cellular.LocalDegree
import TauCeti.AlgebraicTopology.Cellular.Naturality
import TauCeti.AlgebraicTopology.Singular.Kunneth.Basic
import TauCeti.LinearAlgebra.Trace.Pi
import TauCeti.Topology.CWComplex.Classical.Sphere.Basic

/-!
# The Homological Lefschetz Number, Structural Laws, and Cellular Hopf Trace Formula

For a field `K` and a topological space `X` of finite CW type (`TauCeti.FiniteCWType X`), every
singular homology vector space `H_i(X; K)` is finite-dimensional and vanishes for all sufficiently
large `i`. Replacing dimensions in the singular Euler–Poincaré formula by linear traces of induced
endomorphisms defines the homological Lefschetz number `TauCeti.lefschetzNumber K f : K` of any
continuous self-map `f : C(X, X)`.

From this definition we establish:
1. **Structural laws**: `lefschetzNumber K (ContinuousMap.id X) = (eulerChar X : K)`, homotopy
   invariance, cyclic trace commutation
   `lefschetzNumber K (v.comp u) = lefschetzNumber K (u.comp v)`
   and invariance under homotopy-equivalence and homeomorphism conjugation, Künneth multiplicativity
   `lefschetzNumber K (f.prodMap g) = lefschetzNumber K f * lefschetzNumber K g`, evaluation to `1`
   on nonempty `K`-acyclic spaces, contractible spaces, and constant maps, and the sphere degree
   formula `lefschetzNumber K f = 1 + (-1 : K) ^ n * (sphereIntDegree f : K)` (`n ≥ 1`).
2. **Cellular Hopf trace formula**: for a finite classical CW complex `C ⊆ X` in a Hausdorff space
   `X` and a cellular self-map `f : C(C, C)`, `lefschetzNumber K f` equals both the alternating sum
   of traces of the cellular chain endomorphism `cellularChainComplexMap` and the alternating sum of
   diagonal matrix entries `TauCeti.cellularMapCoeff C K hf i e e` in the canonical cellular basis.
3. **Cell-disjointness vanishing and discrete fixed-point count**: if for every `i`-cell `e` the
   image `f(closedCell i e)` misses at least one point of `openCell i e` (in particular when
   `f(closedCell i e)` and `openCell i e` are disjoint), every diagonal cellular coefficient
   vanishes by local homology and hence `lefschetzNumber K f = 0`; in dimension `0`, on a
   finite discrete space `D`, `lefschetzNumber K g = (Nat.card {x : D | g x = x} : K)`.

## Main declarations

- `TauCeti.lefschetzNumber`: the `K`-valued homological Lefschetz number of `f : C(X, X)` on a space
  `X` of finite CW type.
- `TauCeti.lefschetzNumber_id`, `TauCeti.lefschetzNumber_eq_of_homotopy`,
  `TauCeti.lefschetzNumber_comp_comm`, `TauCeti.lefschetzNumber_eq_of_homotopyEquiv_comm`,
  `TauCeti.lefschetzNumber_prodMap`: Euler characteristic specialization, homotopy invariance,
  cyclic commutation, homotopy-equivalence conjugation, and Künneth multiplicativity.
- `TauCeti.lefschetzNumber_eq_one_of_isZero_reducedSingularHomology`,
  `TauCeti.lefschetzNumber_of_contractibleSpace`, `TauCeti.lefschetzNumber_const`,
  `TauCeti.lefschetzNumber_topCatSphere`: evaluations on `K`-acyclic spaces, contractible spaces,
  constant maps, and spheres `S^n` (`n ≥ 1`).
- `TauCeti.cellularMapCoeff`, `TauCeti.lefschetzNumber_eq_finsum_trace_cellularChainComplexMap`,
  `TauCeti.lefschetzNumber_eq_finsum_cellularMapCoeff`: cellular basis matrix entries and the
  cellular Hopf trace formula.
- `TauCeti.cellularMapCoeff_eq_zero_of_exists_mem_openCell_notMem`,
  `TauCeti.lefschetzNumber_eq_zero_of_forall_exists_mem_openCell_notMem`,
  `TauCeti.lefschetzNumber_eq_zero_of_forall_disjoint_openCell`,
  `TauCeti.lefschetzNumber_of_discreteTopology`: local-degree vanishing criterion and dimension-`0`
  fixed-point count.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology Module Topology Topology.RelCWComplex

universe w

namespace TauCeti

/-! ### Definition and finite-support truncation of the Lefschetz number -/

section Defs

@[reducible]
private def singularHomologyObj (K : Type w) [Ring K] (X : Type w) [TopologicalSpace X]
    (i : ℕ) : ModuleCat.{w} K :=
  ((singularHomologyFunctor (ModuleCat.{w} K) i).obj (ModuleCat.of K K)).obj (TopCat.of X)

@[reducible]
private def singularHomologyEndo (K : Type w) [Ring K] {X Y : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (i : ℕ) :
    singularHomologyObj K X i →ₗ[K] singularHomologyObj K Y i :=
  (((singularHomologyFunctor (ModuleCat.{w} K) i).obj (ModuleCat.of K K)).map
    (TopCat.ofHom f)).hom

private lemma trace_eq_zero_of_isZero {K : Type w} [CommRing K] {M : ModuleCat.{w} K}
    (hM : IsZero M) (φ : M →ₗ[K] M) : LinearMap.trace K M φ = 0 := by
  have : Subsingleton M := ModuleCat.isZero_iff_subsingleton.mp hM
  have hφ : φ = 0 := Subsingleton.elim _ _
  rw [hφ, map_zero]

/-- For any space `X` of finite CW type and any continuous self-map `f : C(X, X)`, only finitely
many degrees `i : ℕ` have nonzero signed homology trace. -/
theorem finite_support_trace_singularHomology (K : Type w) [Field K] {X : Type w}
    [TopologicalSpace X] [FiniteCWType X] (f : C(X, X)) :
    (Function.support fun i : ℕ ↦ (-1 : K) ^ i *
      LinearMap.trace K
        (((singularHomologyFunctor (ModuleCat.{w} K) i).obj (ModuleCat.of K K)).obj (TopCat.of X))
        ((((singularHomologyFunctor (ModuleCat.{w} K) i).obj (ModuleCat.of K K)).map
          (TopCat.ofHom f)).hom)).Finite := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (eventually_isZero_singularHomology_of_finiteCWType X (ModuleCat.of K K))
  refine (Finset.range N).finite_toSet.subset fun i hi ↦ Finset.mem_coe.mpr <|
    Finset.mem_range.mpr <| by_contra fun hle ↦ hi <| by
      dsimp only; rw [trace_eq_zero_of_isZero (hN i (Nat.le_of_not_lt hle)), mul_zero]

/-- The `K`-valued homological Lefschetz number `Λ_K(f)` of a continuous self-map `f : C(X, X)` on a
topological space `X` of finite CW type over a field `K`: the finite alternating sum of the linear
traces of `f_*` on singular homology `H_i(X; K)`, certified by
`TauCeti.finite_support_trace_singularHomology`. -/
def lefschetzNumber (K : Type w) [Field K] {X : Type w} [TopologicalSpace X] [FiniteCWType X]
    (f : C(X, X)) : K :=
  ∑ i ∈ (finite_support_trace_singularHomology K f).toFinset, (-1 : K) ^ i *
    LinearMap.trace K (((singularHomologyFunctor (ModuleCat.{w} K) i).obj
      (ModuleCat.of K K)).obj (TopCat.of X))
      ((((singularHomologyFunctor (ModuleCat.{w} K) i).obj (ModuleCat.of K K)).map
        (TopCat.ofHom f)).hom)

/-- Explicit definition of `TauCeti.lefschetzNumber`. -/
theorem lefschetzNumber_def (K : Type w) [Field K] {X : Type w} [TopologicalSpace X]
    [FiniteCWType X] (f : C(X, X)) :
    lefschetzNumber K f =
      ∑ i ∈ (finite_support_trace_singularHomology K f).toFinset, (-1 : K) ^ i *
        LinearMap.trace K (((singularHomologyFunctor (ModuleCat.{w} K) i).obj
          (ModuleCat.of K K)).obj (TopCat.of X))
          ((((singularHomologyFunctor (ModuleCat.{w} K) i).obj (ModuleCat.of K K)).map
            (TopCat.ofHom f)).hom) :=
  (rfl)

/-- Expression of `TauCeti.lefschetzNumber` as a finitely supported `finsum` over all `i : ℕ`. -/
theorem lefschetzNumber_eq_finsum (K : Type w) [Field K] {X : Type w} [TopologicalSpace X]
    [FiniteCWType X] (f : C(X, X)) :
    lefschetzNumber K f =
      ∑ᶠ i : ℕ, (-1 : K) ^ i *
        LinearMap.trace K (((singularHomologyFunctor (ModuleCat.{w} K) i).obj
          (ModuleCat.of K K)).obj (TopCat.of X))
          ((((singularHomologyFunctor (ModuleCat.{w} K) i).obj (ModuleCat.of K K)).map
            (TopCat.ofHom f)).hom) :=
  (finsum_eq_sum _ (finite_support_trace_singularHomology K f)).symm

/-- If `H_i(X; K)` vanishes for all `i ≥ N`, then `TauCeti.lefschetzNumber K f` equals the finite
sum of `(-1)^i * tr_K(f_* | H_i(X; K))` over `i ∈ Finset.range N`. -/
theorem lefschetzNumber_eq_sum_range (K : Type w) [Field K] {X : Type w} [TopologicalSpace X]
    [FiniteCWType X] (f : C(X, X)) {N : ℕ}
    (hN : ∀ i, N ≤ i → IsZero (((singularHomologyFunctor (ModuleCat.{w} K) i).obj
      (ModuleCat.of K K)).obj (TopCat.of X))) :
    lefschetzNumber K f =
      ∑ i ∈ Finset.range N, (-1 : K) ^ i *
        LinearMap.trace K (((singularHomologyFunctor (ModuleCat.{w} K) i).obj
          (ModuleCat.of K K)).obj (TopCat.of X))
          ((((singularHomologyFunctor (ModuleCat.{w} K) i).obj (ModuleCat.of K K)).map
            (TopCat.ofHom f)).hom) := by
  rw [lefschetzNumber_eq_finsum, finsum_eq_sum_of_support_subset _ (s := Finset.range N)]
  refine fun i hi ↦ Finset.mem_coe.mpr <| Finset.mem_range.mpr <| by_contra fun hle ↦ hi <| by
    dsimp only; rw [trace_eq_zero_of_isZero (hN i (Nat.le_of_not_lt hle)), mul_zero]

/-- If `H_i(X; K)` vanishes for all `i > N`, then `TauCeti.lefschetzNumber K f` equals the finite
sum over `i ∈ Finset.range (N + 1)`. -/
theorem lefschetzNumber_eq_sum_range_succ (K : Type w) [Field K] {X : Type w} [TopologicalSpace X]
    [FiniteCWType X] (f : C(X, X)) {N : ℕ}
    (hN : ∀ i, N < i → IsZero (((singularHomologyFunctor (ModuleCat.{w} K) i).obj
      (ModuleCat.of K K)).obj (TopCat.of X))) :
    lefschetzNumber K f =
      ∑ i ∈ Finset.range (N + 1), (-1 : K) ^ i *
        LinearMap.trace K (((singularHomologyFunctor (ModuleCat.{w} K) i).obj
          (ModuleCat.of K K)).obj (TopCat.of X))
          ((((singularHomologyFunctor (ModuleCat.{w} K) i).obj (ModuleCat.of K K)).map
            (TopCat.ofHom f)).hom) :=
  lefschetzNumber_eq_sum_range K f fun i hi ↦ hN i (Nat.lt_of_succ_le hi)

end Defs

/-! ### Structural properties of the Lefschetz number -/

section StructuralLaws

/-- **Identity and Euler characteristic.** On a space `X` of finite CW type, the Lefschetz number
of the identity map `ContinuousMap.id X` is the canonical image `(eulerChar X : K)` of the Euler
characteristic `eulerChar X ∈ ℤ`. -/
@[simp]
theorem lefschetzNumber_id (K : Type w) [Field K] (X : Type w) [TopologicalSpace X]
    [FiniteCWType X] :
    lefschetzNumber K (ContinuousMap.id X) = (eulerChar X : K) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (eventually_isZero_singularHomology_of_finiteCWType X (ModuleCat.of K K))
  rw [lefschetzNumber_eq_sum_range K (ContinuousMap.id X) hN,
    eulerChar_eq_finsum_finrank_singularHomology X K]
  have hsupp : (Function.support fun i : ℕ ↦
      (-1 : ℤ) ^ i * (finrank K (singularHomologyObj K X i) : ℤ)).Subset (Finset.range N) := by
    intro i hi
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hle
    have : Subsingleton (singularHomologyObj K X i) :=
      ModuleCat.isZero_iff_subsingleton.mp (hN i (Nat.le_of_not_lt hle))
    exact hi (by simp [Module.finrank_zero_of_subsingleton])
  rw [finsum_eq_sum_of_support_subset _ hsupp, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have : Module.Finite K (singularHomologyObj K X i) :=
    finite_singularHomology_of_finiteCWType X (ModuleCat.of K K) i
  have hid : singularHomologyEndo K (ContinuousMap.id X) i = LinearMap.id := by
    change (((singularHomologyFunctor (ModuleCat.{w} K) i).obj (ModuleCat.of K K)).map
      (𝟙 (TopCat.of X))).hom = LinearMap.id
    rw [CategoryTheory.Functor.map_id, ModuleCat.hom_id]
  change (-1 : K) ^ i * LinearMap.trace K _ (singularHomologyEndo K (ContinuousMap.id X) i) = _
  rw [hid, LinearMap.trace_id]
  push_cast
  rfl

/-- **Homotopy invariance.** A homotopy between continuous self-maps `f, g : C(X, X)` implies
`lefschetzNumber K f = lefschetzNumber K g`. -/
theorem lefschetzNumber_eq_of_homotopy (K : Type w) [Field K] {X : Type w} [TopologicalSpace X]
    [FiniteCWType X] {f g : C(X, X)} (H : f.Homotopy g) :
    lefschetzNumber K f = lefschetzNumber K g := by
  rw [lefschetzNumber_eq_finsum, lefschetzNumber_eq_finsum]
  refine finsum_congr fun i ↦ congrArg ((-1 : K) ^ i * LinearMap.trace K _ ·) ?_
  exact congrArg ModuleCat.Hom.hom
    (TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := TopCat.ofHom f) (g := TopCat.ofHom g) H (ModuleCat.of K K) i)

/-- Homotopic continuous self-maps of a space of finite CW type have equal Lefschetz numbers. -/
theorem lefschetzNumber_eq_of_homotopic (K : Type w) [Field K] {X : Type w} [TopologicalSpace X]
    [FiniteCWType X] {f g : C(X, X)} (h : f.Homotopic g) :
    lefschetzNumber K f = lefschetzNumber K g :=
  lefschetzNumber_eq_of_homotopy K h.some

/-- **Cyclic trace commutation.** For spaces `X` and `Y` of finite CW type and continuous maps
`u : C(X, Y)` and `v : C(Y, X)`, `lefschetzNumber K (v.comp u) = lefschetzNumber K (u.comp v)`. -/
theorem lefschetzNumber_comp_comm (K : Type w) [Field K] {X Y : Type w}
    [TopologicalSpace X] [FiniteCWType X] [TopologicalSpace Y] [FiniteCWType Y]
    (u : C(X, Y)) (v : C(Y, X)) :
    lefschetzNumber K (v.comp u) = lefschetzNumber K (u.comp v) := by
  rw [lefschetzNumber_eq_finsum, lefschetzNumber_eq_finsum]
  refine finsum_congr fun i ↦ congrArg ((-1 : K) ^ i * ·) ?_
  have : Module.Finite K (singularHomologyObj K X i) :=
    finite_singularHomology_of_finiteCWType X (ModuleCat.of K K) i
  have : Module.Finite K (singularHomologyObj K Y i) :=
    finite_singularHomology_of_finiteCWType Y (ModuleCat.of K K) i
  have hvu : singularHomologyEndo K (v.comp u) i =
      (singularHomologyEndo K v i).comp (singularHomologyEndo K u i) := by
    change (((singularHomologyFunctor (ModuleCat.{w} K) i).obj (ModuleCat.of K K)).map
      (TopCat.ofHom u ≫ TopCat.ofHom v)).hom = _
    rw [Functor.map_comp, ModuleCat.hom_comp]
  have huv : singularHomologyEndo K (u.comp v) i =
      (singularHomologyEndo K u i).comp (singularHomologyEndo K v i) := by
    change (((singularHomologyFunctor (ModuleCat.{w} K) i).obj (ModuleCat.of K K)).map
      (TopCat.ofHom v ≫ TopCat.ofHom u)).hom = _
    rw [Functor.map_comp, ModuleCat.hom_comp]
  change LinearMap.trace K _ (singularHomologyEndo K (v.comp u) i) =
    LinearMap.trace K _ (singularHomologyEndo K (u.comp v) i)
  rw [hvu, huv]
  exact LinearMap.trace_comp_comm' (singularHomologyEndo K u i) (singularHomologyEndo K v i)

/-- **Homotopy-equivalence conjugation.** If `e : X ≃ₕ Y` is a homotopy equivalence between spaces
of finite CW type and `e.toFun ∘ f` is homotopic via `H` to `g ∘ e.toFun`, then
`lefschetzNumber K f = lefschetzNumber K g`. -/
theorem lefschetzNumber_eq_of_homotopyEquiv_comm (K : Type w) [Field K] {X Y : Type w}
    [TopologicalSpace X] [FiniteCWType X] [TopologicalSpace Y] [FiniteCWType Y]
    (e : ContinuousMap.HomotopyEquiv X Y) {f : C(X, X)} {g : C(Y, Y)}
    (H : (e.toFun.comp f).Homotopy (g.comp e.toFun)) :
    lefschetzNumber K f = lefschetzNumber K g := by
  obtain ⟨Hl⟩ := e.left_inv
  obtain ⟨Hr⟩ := e.right_inv
  have h1 : f.Homotopy (e.invFun.comp (e.toFun.comp f)) := by
    simpa only [ContinuousMap.id_comp, ContinuousMap.comp_assoc] using
      Hl.symm.comp (ContinuousMap.Homotopy.refl f)
  have h2 : (e.invFun.comp (e.toFun.comp f)).Homotopy (e.invFun.comp (g.comp e.toFun)) :=
    (ContinuousMap.Homotopy.refl e.invFun).comp H
  have h3 : ((g.comp e.toFun).comp e.invFun).Homotopy g := by
    simpa only [ContinuousMap.comp_id, ContinuousMap.comp_assoc] using
      (ContinuousMap.Homotopy.refl g).comp Hr
  exact (lefschetzNumber_eq_of_homotopy K (h1.trans h2)).trans <|
    (lefschetzNumber_comp_comm K (g.comp e.toFun) e.invFun).trans <|
    lefschetzNumber_eq_of_homotopy K h3

/-- Homotopy-equivalence conjugation invariance of `TauCeti.lefschetzNumber` in `Homotopic` form. -/
theorem lefschetzNumber_eq_of_homotopyEquiv_homotopic (K : Type w) [Field K] {X Y : Type w}
    [TopologicalSpace X] [FiniteCWType X] [TopologicalSpace Y] [FiniteCWType Y]
    (e : ContinuousMap.HomotopyEquiv X Y) {f : C(X, X)} {g : C(Y, Y)}
    (h : (e.toFun.comp f).Homotopic (g.comp e.toFun)) :
    lefschetzNumber K f = lefschetzNumber K g :=
  lefschetzNumber_eq_of_homotopyEquiv_comm K e h.some

/-- Conjugating `g : C(Y, Y)` by a homotopy equivalence `e : X ≃ₕ Y` preserves the Lefschetz
number. -/
theorem lefschetzNumber_conj_homotopyEquiv (K : Type w) [Field K] {X Y : Type w}
    [TopologicalSpace X] [FiniteCWType X] [TopologicalSpace Y] [FiniteCWType Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (g : C(Y, Y)) :
    lefschetzNumber K (e.invFun.comp (g.comp e.toFun)) = lefschetzNumber K g := by
  obtain ⟨Hr⟩ := e.right_inv
  refine lefschetzNumber_eq_of_homotopyEquiv_comm K e ?_
  simpa only [ContinuousMap.id_comp, ContinuousMap.comp_assoc] using
    Hr.comp (ContinuousMap.Homotopy.refl (g.comp e.toFun))

/-- Conjugating `g : C(Y, Y)` by a homeomorphism `e : X ≃ₜ Y` preserves the Lefschetz number. -/
theorem lefschetzNumber_conj_homeomorph (K : Type w) [Field K] {X Y : Type w}
    [TopologicalSpace X] [FiniteCWType X] [TopologicalSpace Y] [FiniteCWType Y]
    (e : X ≃ₜ Y) (g : C(Y, Y)) :
    lefschetzNumber K ((e.symm : C(Y, X)).comp (g.comp (e : C(X, Y)))) = lefschetzNumber K g :=
  lefschetzNumber_conj_homotopyEquiv K e.toHomotopyEquiv g

/-- If a homeomorphism `e : X ≃ₜ Y` intertwines `f : C(X, X)` and `g : C(Y, Y)`, then
`lefschetzNumber K f = lefschetzNumber K g`. -/
theorem lefschetzNumber_eq_of_homeomorph_comm (K : Type w) [Field K] {X Y : Type w}
    [TopologicalSpace X] [FiniteCWType X] [TopologicalSpace Y] [FiniteCWType Y]
    (e : X ≃ₜ Y) {f : C(X, X)} {g : C(Y, Y)}
    (h : (e : C(X, Y)).comp f = g.comp (e : C(X, Y))) :
    lefschetzNumber K f = lefschetzNumber K g :=
  lefschetzNumber_eq_of_homotopyEquiv_comm K e.toHomotopyEquiv
    (h ▸ ContinuousMap.Homotopy.refl _)

private lemma trace_gradedTensorHom (K : Type w) [Field K]
    (A B : GradedObject ℕ (ModuleCat.{w} K))
    [∀ p, Module.Finite K (A p)] [∀ q, Module.Finite K (B q)]
    (φ : A ⟶ A) (ψ : B ⟶ B) (n : ℕ) :
    LinearMap.trace K ↥(GradedObject.Monoidal.tensorObj A B n)
        (GradedObject.Monoidal.tensorHom φ ψ n).hom =
      ∑ pq ∈ Finset.antidiagonal n,
        LinearMap.trace K (A pq.1) (φ pq.1).hom * LinearMap.trace K (B pq.2) (ψ pq.2).hom := by
  classical
  let idx := (fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {n}
  let eIdx : idx ≃ Finset.antidiagonal n := Equiv.subtypeEquivRight fun x ↦ by simp [idx]
  let _ : Fintype idx := Fintype.ofEquiv _ eIdx.symm
  let M : idx → Type w := fun i ↦ ↥(A i.1.1 ⊗ B i.1.2)
  have (i : idx) : Module.Finite K (M i) :=
    inferInstanceAs (Module.Finite K (TensorProduct K (A i.1.1) (B i.1.2)))
  let isoDS : GradedObject.Monoidal.tensorObj A B n ≅ ModuleCat.of K ((i : idx) → M i) :=
    (ModuleCat.coprodIsoDirectSum fun i : idx ↦ A i.1.1 ⊗ B i.1.2) ≪≫
      (DirectSum.linearEquivFunOnFintype K idx M).toModuleIso
  let T : ((i : idx) → M i) →ₗ[K] ((i : idx) → M i) :=
    LinearMap.piMap fun i : idx ↦ ((φ i.1.1 ⊗ₘ ψ i.1.2).hom : M i →ₗ[K] M i)
  have hconj : isoDS.toLinearEquiv.conj (GradedObject.Monoidal.tensorHom φ ψ n).hom = T := by
    have hinter : isoDS.hom ≫ ModuleCat.ofHom T =
        GradedObject.Monoidal.tensorHom φ ψ n ≫ isoDS.hom := by
      refine GradedObject.Monoidal.tensorObj_ext _ _ fun p q hpq ↦ ?_
      rw [GradedObject.Monoidal.ι_tensorHom_assoc]
      let i₀ : idx := ⟨(p, q), hpq⟩
      have hι : GradedObject.Monoidal.ιTensorObj A B p q n hpq ≫ isoDS.hom =
          ModuleCat.ofHom (LinearMap.single K M i₀) := by
        ext x j
        change DirectSum.linearEquivFunOnFintype K idx M
          ((ModuleCat.coprodIsoDirectSum fun i : idx ↦ A i.1.1 ⊗ B i.1.2).hom
            (Sigma.ι (fun i : idx ↦ A i.1.1 ⊗ B i.1.2) i₀ x)) j =
          LinearMap.single K M i₀ x j
        rw [ModuleCat.ι_coprodIsoDirectSum_hom_apply, DirectSum.linearEquivFunOnFintype_lof]
        rfl
      rw [← Category.assoc, hι]
      ext x j
      change T (Pi.single i₀ x) j = Pi.single i₀ ((φ p ⊗ₘ ψ q).hom x) j
      rcases eq_or_ne j i₀ with rfl | hj <;> simp [T, i₀, *]
    refine LinearMap.ext fun v ↦ ?_
    have hev := ConcreteCategory.congr_hom hinter (isoDS.inv v)
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at hev
    exact hev.symm
  rw [← LinearMap.trace_conj' _ isoDS.toLinearEquiv, hconj, LinearMap.trace_piMap,
    ← Finset.sum_coe_sort (Finset.antidiagonal n)]
  exact Fintype.sum_equiv eIdx _ _ fun i ↦
    LinearMap.trace_tensorProduct' (φ i.1.1).hom (ψ i.1.2).hom

/-- **Künneth multiplicativity on products.** For spaces `X` and `Y` of finite CW type and
continuous self-maps `f : C(X, X)` and `g : C(Y, Y)`,
`lefschetzNumber K (f.prodMap g) = lefschetzNumber K f * lefschetzNumber K g`. -/
theorem lefschetzNumber_prodMap (K : Type w) [Field K] {X Y : Type w}
    [TopologicalSpace X] [FiniteCWType X] [TopologicalSpace Y] [FiniteCWType Y]
    (f : C(X, X)) (g : C(Y, Y)) :
    lefschetzNumber K (f.prodMap g) = lefschetzNumber K f * lefschetzNumber K g := by
  have hfinX (p : ℕ) : Module.Finite K (singularHomologyObj K X p) :=
    finite_singularHomology_of_finiteCWType X (ModuleCat.of K K) p
  have hfinY (q : ℕ) : Module.Finite K (singularHomologyObj K Y q) :=
    finite_singularHomology_of_finiteCWType Y (ModuleCat.of K K) q
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp <|
    ((eventually_isZero_singularHomology_of_finiteCWType X (ModuleCat.of K K)).and
      (eventually_isZero_singularHomology_of_finiteCWType Y (ModuleCat.of K K))).and
      (eventually_isZero_singularHomology_of_finiteCWType (X × Y) (ModuleCat.of K K))
  have htr_prod (n : ℕ) :
      LinearMap.trace K (singularHomologyObj K (X × Y) n)
          (singularHomologyEndo K (f.prodMap g) n) =
        ∑ pq ∈ Finset.antidiagonal n,
          LinearMap.trace K (singularHomologyObj K X pq.1) (singularHomologyEndo K f pq.1) *
            LinearMap.trace K (singularHomologyObj K Y pq.2) (singularHomologyEndo K g pq.2) := by
    let X₀ := TopCat.of X
    let Y₀ := TopCat.of Y
    let R₀ : ModuleCat.{w} K := 𝟙_ (ModuleCat.{w} K)
    let A : GradedObject ℕ _ := fun p ↦ ((singularHomologyFunctor _ p).obj R₀).obj X₀
    let B : GradedObject ℕ _ := fun q ↦ ((singularHomologyFunctor _ q).obj R₀).obj Y₀
    let φ : A ⟶ A := fun p ↦ ((singularHomologyFunctor _ p).obj R₀).map (TopCat.ofHom f)
    let ψ : B ⟶ B := fun q ↦ ((singularHomologyFunctor _ q).obj R₀).map (TopCat.ofHom g)
    let eTop : X₀ ⊗ Y₀ ≅ TopCat.of (X × Y) := eqToIso rfl
    have heTop_nat : (TopCat.ofHom f ⊗ₘ TopCat.ofHom g) ≫ eTop.hom =
        eTop.hom ≫ TopCat.ofHom (f.prodMap g) := rfl
    let isoK : GradedObject.Monoidal.tensorObj A B n ≅ singularHomologyObj K (X × Y) n :=
      TopCat.singularHomologyKunnethIso X₀ Y₀ R₀ R₀ n ≪≫
        ((singularHomologyFunctor (ModuleCat.{w} K) n).mapIso (λ_ R₀)).app (X₀ ⊗ Y₀) ≪≫
        ((singularHomologyFunctor (ModuleCat.{w} K) n).obj R₀).mapIso eTop
    have hnatK : GradedObject.Monoidal.tensorHom φ ψ n ≫ isoK.hom =
        isoK.hom ≫
          ((singularHomologyFunctor (ModuleCat.{w} K) n).obj R₀).map
            (TopCat.ofHom (f.prodMap g)) := by
      let m₁ := (TopCat.singularHomologyKunnethIso X₀ Y₀ R₀ R₀ n).hom
      let m₂ := (((singularHomologyFunctor (ModuleCat.{w} K) n).mapIso (λ_ R₀)).app (X₀ ⊗ Y₀)).hom
      let m₃ := ((singularHomologyFunctor (ModuleCat.{w} K) n).obj R₀).map eTop.hom
      have h1 : GradedObject.Monoidal.tensorHom φ ψ n ≫ m₁ =
          m₁ ≫ ((singularHomologyFunctor (ModuleCat.{w} K) n).obj (R₀ ⊗ R₀)).map
            (TopCat.ofHom f ⊗ₘ TopCat.ofHom g) := by
        dsimp only [m₁]
        rw [TopCat.singularHomologyKunnethIso_hom]
        exact TopCat.singularHomologyKunneth_naturality (TopCat.ofHom f) (TopCat.ofHom g) R₀ R₀ n
      have h2 : ((singularHomologyFunctor (ModuleCat.{w} K) n).obj (R₀ ⊗ R₀)).map
            (TopCat.ofHom f ⊗ₘ TopCat.ofHom g) ≫ m₂ =
          m₂ ≫ ((singularHomologyFunctor (ModuleCat.{w} K) n).obj R₀).map
            (TopCat.ofHom f ⊗ₘ TopCat.ofHom g) := by
        dsimp only [m₂, Iso.app_hom, Functor.mapIso_hom, R₀, X₀, Y₀]
        exact ((singularHomologyFunctor (ModuleCat.{w} K) n).map
          (λ_ (𝟙_ (ModuleCat.{w} K))).hom).naturality (TopCat.ofHom f ⊗ₘ TopCat.ofHom g)
      have h3 : ((singularHomologyFunctor (ModuleCat.{w} K) n).obj R₀).map
            (TopCat.ofHom f ⊗ₘ TopCat.ofHom g) ≫ m₃ =
          m₃ ≫ ((singularHomologyFunctor (ModuleCat.{w} K) n).obj R₀).map
            (TopCat.ofHom (f.prodMap g)) := by
        dsimp only [m₃]
        rw [← Functor.map_comp, ← Functor.map_comp, heTop_nat]
      change GradedObject.Monoidal.tensorHom φ ψ n ≫ (m₁ ≫ m₂ ≫ m₃) =
        (m₁ ≫ m₂ ≫ m₃) ≫ _
      rw [← Category.assoc, h1, Category.assoc m₁, ← Category.assoc _ m₂, h2, Category.assoc m₂,
        h3, Category.assoc, Category.assoc]
    have hconj_map : isoK.toLinearEquiv.conj (GradedObject.Monoidal.tensorHom φ ψ n).hom =
        singularHomologyEndo K (f.prodMap g) n := by
      refine LinearMap.ext fun v ↦ ?_
      have hev := ConcreteCategory.congr_hom hnatK (isoK.inv v)
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, Iso.inv_hom_id_apply] at hev
      exact hev
    rw [← hconj_map, LinearMap.trace_conj', trace_gradedTensorHom K A B φ ψ n]
    rfl
  rw [lefschetzNumber_eq_sum_range K (f.prodMap g) (N := N + N) (fun n hn ↦ (hN n (by omega)).2),
    lefschetzNumber_eq_sum_range K f (N := N) (fun p hp ↦ (hN p hp).1.1),
    lefschetzNumber_eq_sum_range K g (N := N) (fun q hq ↦ (hN q hq).1.2), Finset.sum_mul_sum]
  let term : ℕ × ℕ → K := fun pq ↦
    ((-1 : K) ^ pq.1 * LinearMap.trace K _ (singularHomologyEndo K f pq.1)) *
      ((-1 : K) ^ pq.2 * LinearMap.trace K _ (singularHomologyEndo K g pq.2))
  have hterm0 (p q : ℕ) (h : N ≤ p ∨ N ≤ q) : term (p, q) = 0 := by
    rcases h with hp | hq <;> [simp [term, trace_eq_zero_of_isZero (hN p hp).1.1];
      simp [term, trace_eq_zero_of_isZero (hN q hq).1.2]]
  refine (Finset.sum_congr rfl fun n _ ↦ ?_).trans
    (sum_range_add_antidiagonal_of_support N N term hterm0)
  change (-1 : K) ^ n * LinearMap.trace K _ (singularHomologyEndo K (f.prodMap g) n) = _
  rw [htr_prod n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  rw [← Finset.mem_antidiagonal.mp hpq, pow_add]; dsimp only [term]; ring

private lemma trace_zero_singularHomology_of_pathConnectedSpace (K : Type w) [Field K]
    {X : Type w} [TopologicalSpace X] [PathConnectedSpace (TopCat.of X)] (f : C(X, X)) :
    LinearMap.trace K (singularHomologyObj K X 0) (singularHomologyEndo K f 0) = 1 := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty (TopCat.of X))
  have hid : singularHomologyEndo K f 0 = LinearMap.id := by
    have h := singularHomology₀_map_eq_id_of_pathConnectedSpace (ModuleCat.of K K) (TopCat.ofHom f)
    exact congrArg ModuleCat.Hom.hom h
  let iso₀ : singularHomologyObj K X 0 ≅ ModuleCat.of K K :=
    ⟨(TopCat.of X).singularHomology₀ε _, singularHomology₀Section _ x₀,
      singularHomology₀ε_singularHomology₀Section _ x₀,
      singularHomology₀Section_singularHomology₀ε _ x₀⟩
  have : Module.Finite K (singularHomologyObj K X 0) := .equiv iso₀.symm.toLinearEquiv
  have hfinrank : finrank K (singularHomologyObj K X 0) = 1 :=
    iso₀.toLinearEquiv.finrank_eq.trans (Module.finrank_self K)
  rw [hid, LinearMap.trace_id, hfinrank, Nat.cast_one]

/-- **Nonempty `K`-acyclic evaluation.** If `X` is a nonempty space of finite CW type whose reduced
singular homology `H̃_i(X; K)` vanishes in every degree `i : ℕ`, then `lefschetzNumber K f = 1` for
every continuous self-map `f : C(X, X)`. -/
theorem lefschetzNumber_eq_one_of_isZero_reducedSingularHomology (K : Type w) [Field K]
    {X : Type w} [TopologicalSpace X] [Nonempty X] [FiniteCWType X]
    (hacyc : ∀ i, IsZero ((reducedSingularHomologyFunctor (ModuleCat.of K K) i).obj (TopCat.of X)))
    (f : C(X, X)) : lefschetzNumber K f = 1 := by
  have : PathConnectedSpace (TopCat.of X) :=
    pathConnectedSpace_of_isZero_reducedSingularHomologyFunctor_zero (X := TopCat.of X) (hacyc 0)
  rw [lefschetzNumber_eq_sum_range K f (N := 1) fun i hi ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hi)
    exact (hacyc (m + 1)).of_iso
      ((reducedSingularHomologySuccIso (ModuleCat.of K K) m).app (TopCat.of X)).symm]
  rw [Finset.sum_range_one, pow_zero, one_mul]
  exact trace_zero_singularHomology_of_pathConnectedSpace K f

/-- **Contractible evaluation.** Every continuous self-map `f : C(X, X)` of a contractible space
has `lefschetzNumber K f = 1`. -/
theorem lefschetzNumber_of_contractibleSpace (K : Type w) [Field K] {X : Type w}
    [TopologicalSpace X] [ContractibleSpace X] (f : C(X, X)) : lefschetzNumber K f = 1 :=
  lefschetzNumber_eq_one_of_isZero_reducedSingularHomology K
    (isZero_reducedSingularHomologyFunctor_of_contractibleSpace (ModuleCat.of K K) (TopCat.of X)) f

/-- **Constant map evaluation.** Every constant self-map `ContinuousMap.const X x₀` of a space of
finite CW type has `lefschetzNumber K (ContinuousMap.const X x₀) = 1`. -/
theorem lefschetzNumber_const (K : Type w) [Field K] {X : Type w} [TopologicalSpace X]
    [FiniteCWType X] (x₀ : X) :
    lefschetzNumber K (ContinuousMap.const X x₀) = 1 := by
  let c : C(X, PUnit.{w + 1}) := ContinuousMap.const X PUnit.unit
  let j : C(PUnit.{w + 1}, X) := ContinuousMap.const PUnit.{w + 1} x₀
  have hfac : ContinuousMap.const X x₀ = j.comp c := rfl
  rw [hfac, lefschetzNumber_comp_comm K c j]
  exact lefschetzNumber_of_contractibleSpace K (c.comp j)

/-- Every Euclidean disk boundary `TopCat.diskBoundary n` (including every sphere
`TopCat.sphere d = TopCat.diskBoundary (d + 1)`) has finite CW type. -/
instance instFiniteCWTypeTopCatDiskBoundary (n : ℕ) :
    FiniteCWType (TopCat.diskBoundary.{w} n) := by
  have : FiniteDimensional ℝ (EuclideanSpace ℝ (ULift.{w} (Fin n))) := inferInstance
  exact (diskBoundaryHomeomorph n).finiteCWType

/-- Every Euclidean sphere `TopCat.sphere n` has finite CW type. -/
instance instFiniteCWTypeTopCatSphere (n : ℕ) : FiniteCWType (TopCat.sphere.{w} n) :=
  instFiniteCWTypeTopCatDiskBoundary (n + 1)

/-- **Sphere degree formula in positive dimension (`m + 1` form).** For every `m : ℕ` and every
continuous self-map `f` of `TopCat.sphere (m + 1)`,
`lefschetzNumber K f = 1 + (-1 : K) ^ (m + 1) * (sphereIntDegree f : K)`. -/
theorem lefschetzNumber_topCatSphere_succ (K : Type w) [Field K] {m : ℕ}
    (f : C(TopCat.sphere.{w} (m + 1), TopCat.sphere.{w} (m + 1))) :
    lefschetzNumber K f = 1 + (-1 : K) ^ (m + 1) * (sphereIntDegree f : K) := by
  have hvan (i : ℕ) (hi0 : i ≠ 0) (him : i ≠ m + 1) :
      IsZero (singularHomologyObj K (TopCat.sphere.{w} (m + 1)) i) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    exact isZero_singularHomologyFunctor_topCatSphere_of_ne (ModuleCat.of K K) him
  rw [lefschetzNumber_eq_sum_range K f (N := m + 2) fun i hi ↦ hvan i (by omega) (by omega)]
  have h0 : (-1 : K) ^ 0 * LinearMap.trace K
      (singularHomologyObj K (TopCat.sphere.{w} (m + 1)) 0) (singularHomologyEndo K f 0) = 1 := by
    rw [pow_zero, one_mul]
    exact trace_zero_singularHomology_of_pathConnectedSpace K f
  have htop : (-1 : K) ^ (m + 1) * LinearMap.trace K
      (singularHomologyObj K (TopCat.sphere.{w} (m + 1)) (m + 1))
      (singularHomologyEndo K f (m + 1)) = (-1 : K) ^ (m + 1) * (sphereIntDegree f : K) := by
    congr 1
    have hsmul : singularHomologyEndo K f (m + 1) = sphereDegree K f • LinearMap.id := by
      have h := singularHomologyFunctor_map_topCatSphere_eq_sphereDegree_smul m
        (ModuleCat.of K K) f
      exact (congrArg ModuleCat.Hom.hom h).trans (ModuleCat.hom_smul _ _)
    have : Module.Finite K (singularHomologyObj K (TopCat.sphere.{w} (m + 1)) (m + 1)) :=
      finite_singularHomology_of_finiteCWType _ _ (m + 1)
    have hfinrank : finrank K (singularHomologyObj K (TopCat.sphere.{w} (m + 1)) (m + 1)) = 1 := by
      rw [ModuleCat.finrank_singularHomology_sphere (ModuleCat.of K K) (m + 1) (m + 1),
        ite_eq_left rfl, ite_eq_right m.succ_ne_zero, add_zero]
      exact Module.finrank_self K
    rw [hsmul, map_smul, LinearMap.trace_id, hfinrank, Nat.cast_one, smul_eq_mul, mul_one,
      sphereDegree_eq_intCast]
  refine sum_range_eq_of_eq_zero_off_pair (a := 0) (b := m + 1) (by omega) (by omega)
    m.succ_ne_zero.symm (fun j _ hj0 hjm ↦ ?_) (by rw [h0, htop])
  rw [trace_eq_zero_of_isZero (hvan j hj0 hjm), mul_zero]

/-- **Sphere degree formula (`n ≥ 1` form).** For every `n ≥ 1` and every continuous self-map `f`
of `TopCat.sphere n`, `lefschetzNumber K f = 1 + (-1 : K) ^ n * (sphereIntDegree f : K)`. -/
theorem lefschetzNumber_topCatSphere (K : Type w) [Field K] {n : ℕ} (hn : 1 ≤ n)
    (f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) :
    lefschetzNumber K f = 1 + (-1 : K) ^ n * (sphereIntDegree f : K) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact lefschetzNumber_topCatSphere_succ K f

end StructuralLaws

/-! ### Cellular Hopf trace formula, local-degree vanishing, and discrete fixed-point count -/

section CellularHopfTrace

section Ring

variable {X : Type w} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]
  (R : Type w) [Ring R]

/-- The `(e', e)` matrix entry `c_{i, e', e}(f) ∈ R` of the induced cellular chain map
`cellularChainGroupMap C C hf (ModuleCat.of R R) i` in the canonical cellular basis
`TauCeti.cellularChainBasis C R i`. -/
def cellularMapCoeff {f : C(C, C)} (hf : IsCellular C C (TopCat.ofHom f)) (i : ℕ)
    (e' e : cell C i) : R :=
  (cellularChainBasis C R i).repr
    (cellularChainGroupMap C C hf (ModuleCat.of R R) i (cellularChainBasis C R i e)) e'

/-- Explicit definition of `TauCeti.cellularMapCoeff`. -/
theorem cellularMapCoeff_def {f : C(C, C)} (hf : IsCellular C C (TopCat.ofHom f)) (i : ℕ)
    (e' e : cell C i) :
    cellularMapCoeff C R hf i e' e =
      (cellularChainBasis C R i).repr
        (cellularChainGroupMap C C hf (ModuleCat.of R R) i (cellularChainBasis C R i e)) e' :=
  (rfl)

/-- On the identity cellular map, `cellularMapCoeff` is `1` on the diagonal. -/
@[simp]
theorem cellularMapCoeff_id (i : ℕ) (e : cell C i) :
    cellularMapCoeff C R (isCellular_id C) i e e = 1 := by
  rw [cellularMapCoeff_def, cellularChainGroupMap_id, ModuleCat.id_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same]

/-- In a degree `i` with a single cell `e`, the diagonal cellular coefficient `cellularMapCoeff`
recovers the scalar action under `TauCeti.cellularChainCoord C R e`. -/
theorem cellularMapCoeff_eq_cellularChainCoord {i : ℕ} [Subsingleton (cell C i)] (e : cell C i)
    {f : C(C, C)} (hf : IsCellular C C (TopCat.ofHom f)) :
    cellularMapCoeff C R hf i e e =
      cellularChainCoord C R e
        (((cellularChainComplexMap C C hf (ModuleCat.of R R : ModuleCat.{w} R)).f i)
          ((cellularChainCoord C R e).symm 1)) := by
  rw [cellularChainCoord_symm_apply, one_smul, cellularChainComplexMap_f,
    ModuleCat.comp_apply, ModuleCat.comp_apply]
  have h1 : eqToHom (cellularChainComplex_X C (ModuleCat.of R R : ModuleCat.{w} R) i)
      (eqToHom (cellularChainComplex_X C (ModuleCat.of R R : ModuleCat.{w} R) i).symm
        (cellularChainBasis C R i e)) =
      cellularChainBasis C R i e := by
    rw [← ModuleCat.comp_apply, eqToHom_trans, eqToHom_refl, ModuleCat.id_apply]
  rw [h1]
  let w := cellularChainGroupMap C C hf (ModuleCat.of R R) i (cellularChainBasis C R i e)
  have hw : w = cellularMapCoeff C R hf i e e • cellularChainBasis C R i e := by
    conv_lhs => rw [← (cellularChainBasis C R i).linearCombination_repr w]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    by_cases hmem : e ∈ ((cellularChainBasis C R i).repr w).support
    · rw [Finset.sum_eq_single e (fun b _ hb ↦ absurd (Subsingleton.elim b e) hb)
        (fun h ↦ absurd hmem h)]
      rfl
    · rw [Finset.sum_eq_zero fun b hb ↦ absurd (Subsingleton.elim b e ▸ hb) hmem,
        cellularMapCoeff_def, show ((cellularChainBasis C R i).repr w) e = 0 from
          Finsupp.notMem_support_iff.mp hmem, zero_smul]
  change _ = cellularChainCoord C R e
    (eqToHom (cellularChainComplex_X C (ModuleCat.of R R : ModuleCat.{w} R) i).symm w)
  rw [hw, map_smul, map_smul, cellularChainCoord_cellularChainBasis, smul_eq_mul, mul_one]

/-- **Single-cell local-degree vanishing.** If `f` is cellular and `f(closedCell i e)` misses at
least one point `p ∈ openCell i e`, then the diagonal cellular coefficient
`cellularMapCoeff C R hf i e e` vanishes. -/
theorem cellularMapCoeff_eq_zero_of_exists_mem_openCell_notMem {f : C(C, C)}
    (hf : IsCellular C C (TopCat.ofHom f)) {i : ℕ} (e : cell C i)
    (hmiss : ∃ p ∈ openCell i e, p ∉ Subtype.val '' (f '' {x : C | (x : X) ∈ closedCell i e})) :
    cellularMapCoeff C R hf i e e = 0 := by
  obtain ⟨p, hp, hp_notMem⟩ := hmiss
  have hp_skel : p ∈ (skeletonLT C ((i + 1 : ℕ) : ℕ∞) : Set X) := by
    exact_mod_cast openCell_subset_skeletonLT i e hp
  let x₀ : skeletonObj C (i + 1) := ⟨p, hp_skel⟩
  have hx₀ : (x₀ : X) ∈ openCell i e := hp
  have hnot := notMem_skeletonLT_of_mem_openCell i hx₀
  let πloc := TopPair.singularHomologyMap (skeletonPairToComplSingleton C x₀ hnot)
    (ModuleCat.of R R) i
  let w := cellularChainGroupMap C C hf (ModuleCat.of R R) i (cellularChainBasis C R i e)
  have hproj_basis : πloc w =
      cellularMapCoeff C R hf i e e • cellLocalClass C (ModuleCat.of R R) x₀ hx₀ 1 := by
    have hw := ((cellularChainBasis C R i).linearCombination_repr w).symm
    conv_lhs => rw [hw]
    rw [Finsupp.linearCombination_apply, map_finsuppSum, Finsupp.sum, Finset.sum_eq_single e]
    · rw [map_smul,
        singularHomologyMap_skeletonPairToComplSingleton_cellularChainBasis_self C R x₀ hx₀]
      rfl
    · intro e' _ he'
      rw [map_smul,
        singularHomologyMap_skeletonPairToComplSingleton_cellularChainBasis_of_ne C R x₀ hx₀ he',
        smul_zero]
    · intro he
      have he0 : ((cellularChainBasis C R i).repr w) e = 0 := Finsupp.notMem_support_iff.mp he
      rw [he0, zero_smul, map_zero]
  let Φ := characteristicCellPairMap C e ≫ skeletonPairMap C C hf i ≫
    skeletonPairToComplSingleton C x₀ hnot
  have hΦ_eq : πloc w = TopPair.singularHomologyMap Φ (ModuleCat.of R R) i
      ((singularHomologyDiskBoundaryPairIso (ModuleCat.of R R) i).inv 1) := by
    dsimp only [w, πloc, Φ]
    rw [cellularChainGroupMap_def, cellularChainBasis_apply, ← ModuleCat.comp_apply,
      ← ModuleCat.comp_apply, ← ModuleCat.comp_apply, ← Category.assoc, ← Category.assoc,
      ι_cellularChainGroupIso_inv_eq_singularHomologyMap_characteristicCellPairMap,
      Category.assoc, Category.assoc, ← TopPair.singularHomologyMap_comp,
      ← TopPair.singularHomologyMap_comp, ModuleCat.comp_apply]
  have hΦ_miss (z : TopCat.disk.{w} i) :
      TopPair.Hom.fst Φ z ∈ ({x₀}ᶜ : Set (skeletonObj C (i + 1))) := by
    intro hz
    let u : skeletonObj C (i + 1) := TopPair.Hom.fst (characteristicCellPairMap C e) z
    have hu_closed : (u : X) ∈ closedCell i e := by
      have hcoe : (u : X) =
          map i e ((EuclideanSpace.equiv (Fin i) ℝ).unitBallHomeomorph z.down) :=
        coe_characteristicCellPairMap_fst_apply C e z
      rw [hcoe]
      exact ⟨_, (EuclideanSpace.equiv (Fin i) ℝ).image_unitBallHomeomorph_closedBall ▸
        Set.mem_image_of_mem _ z.down.2, rfl⟩
    let uC : C := ⟨u.1, (skeletonLT C ((i + 1 : ℕ) : ℕ∞)).subset_complex u.2⟩
    have hval : Subtype.val (TopPair.Hom.fst Φ z : skeletonObj C (i + 1)) = (f uC : X) := by
      let v : skeletonObj C (i + 1) := TopPair.Hom.fst (skeletonPairMap C C hf i) u
      have hv : (v : X) = (f uC : X) := by
        have hsm := ConcreteCategory.congr_hom (skeletonPairMap_fst C C hf i) u
        exact (congrArg Subtype.val hsm).trans
          (congrArg Subtype.val (skeletonMap_apply C C hf (i + 1) u))
      have hfstΦ : (TopPair.Hom.fst Φ z : skeletonObj C (i + 1)) =
          TopPair.Hom.fst (skeletonPairToComplSingleton C x₀ hnot) v := by
        dsimp only [Φ, v, u]; rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp]; rfl
      have hidv := ConcreteCategory.congr_hom
        (skeletonPairToComplSingleton_fst C x₀ hnot) v
      exact (congrArg Subtype.val (hfstΦ.trans hidv)).trans hv
    have hfp : (f uC : X) = p := hval.symm.trans (congrArg Subtype.val hz)
    exact hp_notMem ⟨f uC, ⟨uC, hu_closed, rfl⟩, hfp⟩
  have hΦ_zero : TopPair.singularHomologyMap Φ (ModuleCat.of R R) i = 0 :=
    TopPair.singularHomologyMap_eq_zero_of_fac Φ (ModuleCat.of R R)
      (TopCat.ofHom ⟨fun z ↦ ⟨TopPair.Hom.fst Φ z, hΦ_miss z⟩,
        (TopPair.Hom.fst Φ).hom.continuous.subtype_mk _⟩) rfl i
  have hzero :
      cellularMapCoeff C R hf i e e • cellLocalClass C (ModuleCat.of R R) x₀ hx₀ 1 = 0 := by
    rw [← hproj_basis, hΦ_eq, hΦ_zero]
    rfl
  have hiso := congrArg (inv (cellLocalClass C (ModuleCat.of R R) x₀ hx₀)) hzero
  rwa [map_smul, map_zero, ← ModuleCat.comp_apply, IsIso.hom_inv_id, ModuleCat.id_apply,
    smul_eq_mul, mul_one] at hiso

/-- If `f(closedCell i e)` is disjoint from `openCell i e`, then
`cellularMapCoeff C R hf i e e = 0`. -/
theorem cellularMapCoeff_eq_zero_of_disjoint_openCell {f : C(C, C)}
    (hf : IsCellular C C (TopCat.ofHom f)) {i : ℕ} (e : cell C i)
    (hdisj : Disjoint (Subtype.val '' (f '' {x : C | (x : X) ∈ closedCell i e})) (openCell i e)) :
    cellularMapCoeff C R hf i e e = 0 := by
  have hp : map i e 0 ∈ openCell i e := ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩
  exact cellularMapCoeff_eq_zero_of_exists_mem_openCell_notMem C R hf e
    ⟨map i e 0, hp, hdisj.notMem_of_mem_right hp⟩

end Ring

section CommRing

variable {X : Type w} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]
  (R : Type w) [CommRing R]

/-- Over a commutative ring `R`, when `cell C i` is finite, `cellularMapCoeff` agrees with
`LinearMap.toMatrix` in `cellularChainBasis C R i`. -/
theorem cellularMapCoeff_eq_toMatrix_apply {i : ℕ} [Fintype (cell C i)] [DecidableEq (cell C i)]
    {f : C(C, C)} (hf : IsCellular C C (TopCat.ofHom f)) (e' e : cell C i) :
    cellularMapCoeff C R hf i e' e =
      LinearMap.toMatrix (cellularChainBasis C R i) (cellularChainBasis C R i)
        (cellularChainGroupMap C C hf (ModuleCat.of R R) i).hom e' e :=
  (LinearMap.toMatrix_apply (cellularChainBasis C R i) (cellularChainBasis C R i)
    (cellularChainGroupMap C C hf (ModuleCat.of R R) i).hom e' e).symm

end CommRing

section Field

variable {X : Type w} [TopologicalSpace X] [T2Space X] (C : Set X) [CWComplex C]
  [RelCWComplex.Finite C] (K : Type w) [Field K]

/-- In each degree `i : ℕ`, the trace of `(cellularChainComplexMap C C hf (ModuleCat.of K K)).f i`
equals the finite sum `∑ᶠ e : cell C i, cellularMapCoeff C K hf i e e` of its diagonal matrix
entries in the canonical cellular basis. -/
theorem trace_cellularChainComplexMap_f_eq_finsum_cellularMapCoeff {f : C(C, C)}
    (hf : IsCellular C C (TopCat.ofHom f)) (i : ℕ) :
    LinearMap.trace K ↥((cellularChainComplex C (ModuleCat.of K K : ModuleCat.{w} K)).X i)
        (((cellularChainComplexMap C C hf (ModuleCat.of K K : ModuleCat.{w} K)).f i).hom) =
      ∑ᶠ e : cell C i, cellularMapCoeff C K hf i e e := by
  classical
  have : _root_.Finite (cell C i) := FiniteType.finite_cell i
  let _ := Fintype.ofFinite (cell C i)
  let eX := (eqToIso
    (cellularChainComplex_X C (ModuleCat.of K K : ModuleCat.{w} K) i)).toLinearEquiv
  have hconj : eX.conj
      (((cellularChainComplexMap C C hf (ModuleCat.of K K : ModuleCat.{w} K)).f i).hom) =
      (cellularChainGroupMap C C hf (ModuleCat.of K K) i).hom := by
    ext v
    change eqToHom (cellularChainComplex_X C (ModuleCat.of K K : ModuleCat.{w} K) i)
      (((cellularChainComplexMap C C hf (ModuleCat.of K K : ModuleCat.{w} K)).f i)
        (eqToHom (cellularChainComplex_X C (ModuleCat.of K K : ModuleCat.{w} K) i).symm v)) =
      (cellularChainGroupMap C C hf (ModuleCat.of K K) i) v
    rw [cellularChainComplexMap_f]
    simp only [← ModuleCat.comp_apply, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id, eqToHom_trans_assoc, Category.id_comp]
  rw [← LinearMap.trace_conj' _ eX, hconj,
    LinearMap.trace_eq_matrix_trace K (cellularChainBasis C K i), Matrix.trace,
    finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Matrix.diag_apply, ← cellularMapCoeff_eq_toMatrix_apply]

/-- **Cellular Hopf trace formula (truncated form).** For a finite CW complex `C` with no cells
above degree `N` (`∀ i > N, IsEmpty (cell C i)`) and a cellular self-map `f : C(C, C)`,
`lefschetzNumber K f` equals the alternating sum up to `N` of the traces on the cellular chain
groups. -/
theorem lefschetzNumber_eq_sum_range_trace_cellularChainComplexMap {f : C(C, C)}
    (hf : IsCellular C C (TopCat.ofHom f)) {N : ℕ} (hN : ∀ i, N < i → IsEmpty (cell C i)) :
    lefschetzNumber K f =
      ∑ i ∈ Finset.range (N + 1), (-1 : K) ^ i *
        LinearMap.trace K ↥((cellularChainComplex C (ModuleCat.of K K : ModuleCat.{w} K)).X i)
          (((cellularChainComplexMap C C hf (ModuleCat.of K K : ModuleCat.{w} K)).f i).hom) := by
  classical
  have hfin_cell (i : ℕ) : _root_.Finite (cell C i) := FiniteType.finite_cell i
  have hfin_X (i : ℕ) :
      Module.Finite K ↥((cellularChainComplex C (ModuleCat.of K K : ModuleCat.{w} K)).X i) := by
    let _ := Fintype.ofFinite (cell C i)
    have : Module.Finite K ↥(cellularChainGroup C (ModuleCat.of K K) i) :=
      Module.Finite.of_basis (cellularChainBasis C K i)
    exact Module.Finite.equiv (eqToIso
      (cellularChainComplex_X C (ModuleCat.of K K : ModuleCat.{w} K) i)).symm.toLinearEquiv
  have hd0 : (cellularChainComplex C (ModuleCat.of K K : ModuleCat.{w} K)).d (N + 1) N = 0 := by
    have : IsEmpty (cell C (N + 1)) := hN (N + 1) (Nat.lt_succ_self N)
    have hz : IsZero ((cellularChainComplex C (ModuleCat.of K K : ModuleCat.{w} K)).X (N + 1)) :=
      (isZero_cellularChainGroup C (N + 1) (ModuleCat.of K K : ModuleCat.{w} K)).of_iso
        (eqToIso (cellularChainComplex_X C (ModuleCat.of K K : ModuleCat.{w} K) (N + 1)))
    exact hz.eq_of_src _ _
  have hhopf := ChainComplex.sum_range_trace_f_eq_sum_range_trace_homologyMap
    (cellularChainComplexMap C C hf (ModuleCat.of K K : ModuleCat.{w} K))
    (fun i _ ↦ hfin_X i) hd0
  rw [hhopf, lefschetzNumber_eq_sum_range_succ K f fun i hi ↦ by
    have : IsEmpty (cell C i) := hN i hi
    exact isZero_singularHomology_of_isEmpty_cell C (ModuleCat.of K K : ModuleCat.{w} K) i]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((-1 : K) ^ i * ·) ?_
  let isoH := cellularSingularHomologyIsoOfCWComplex C (ModuleCat.of K K : ModuleCat.{w} K) i
  have hnat := cellularSingularHomologyIsoOfCWComplex_hom_naturality C C hf
    (ModuleCat.of K K : ModuleCat.{w} K) i
  have hconj : isoH.toLinearEquiv.conj
      (HomologicalComplex.homologyMap
        (cellularChainComplexMap C C hf (ModuleCat.of K K : ModuleCat.{w} K)) i).hom =
      singularHomologyEndo K f i := by
    refine LinearMap.ext fun v ↦ ?_
    have hev := ConcreteCategory.congr_hom hnat (isoH.inv v)
    dsimp only [isoH] at hev ⊢
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      Iso.inv_hom_id_apply (cellularSingularHomologyIsoOfCWComplex C _ i) v] at hev
    exact hev
  change LinearMap.trace K _ (singularHomologyEndo K f i) = _
  rw [← hconj, LinearMap.trace_conj']

/-- **Cellular Hopf trace formula (chain-trace form).** For a finite CW complex `C` in a Hausdorff
space `X` and a cellular self-map `f : C(C, C)`, `lefschetzNumber K f` equals the finitely supported
alternating sum of the traces of `(cellularChainComplexMap C C hf (ModuleCat.of K K)).f i`. -/
theorem lefschetzNumber_eq_finsum_trace_cellularChainComplexMap {f : C(C, C)}
    (hf : IsCellular C C (TopCat.ofHom f)) :
    lefschetzNumber K f =
      ∑ᶠ i : ℕ, (-1 : K) ^ i *
        LinearMap.trace K ↥((cellularChainComplex C (ModuleCat.of K K : ModuleCat.{w} K)).X i)
          (((cellularChainComplexMap C C hf (ModuleCat.of K K : ModuleCat.{w} K)).f i).hom) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (FiniteDimensional.eventually_isEmpty_cell (C := C) (D := ∅))
  rw [lefschetzNumber_eq_sum_range_trace_cellularChainComplexMap C K hf (N := N)
    fun i hi ↦ hN i hi.le]
  refine (finsum_eq_sum_of_support_subset _ (s := Finset.range (N + 1)) fun i hi ↦ ?_).symm
  refine Finset.mem_coe.mpr <| Finset.mem_range.mpr <| by_contra fun hle ↦ hi <| by
    have : IsEmpty (cell C i) := hN i (by omega)
    dsimp only; rw [trace_eq_zero_of_isZero ((isZero_cellularChainGroup C i _).of_iso
      (eqToIso (cellularChainComplex_X C (ModuleCat.of K K : ModuleCat.{w} K) i))), mul_zero]

/-- **Cellular Hopf trace formula (matrix-entry form).** For a finite CW complex `C` in a Hausdorff
space `X` and a cellular self-map `f : C(C, C)`, `lefschetzNumber K f` equals the alternating sum
over `i : ℕ` and `e : cell C i` of the diagonal cellular basis entries
`cellularMapCoeff C K hf i e e`. -/
theorem lefschetzNumber_eq_finsum_cellularMapCoeff {f : C(C, C)}
    (hf : IsCellular C C (TopCat.ofHom f)) :
    lefschetzNumber K f =
      ∑ᶠ i : ℕ, (-1 : K) ^ i * ∑ᶠ e : cell C i, cellularMapCoeff C K hf i e e := by
  rw [lefschetzNumber_eq_finsum_trace_cellularChainComplexMap C K hf]
  refine finsum_congr fun i ↦ congrArg ((-1 : K) ^ i * ·) ?_
  exact trace_cellularChainComplexMap_f_eq_finsum_cellularMapCoeff C K hf i

/-- If for every `i`-cell `e` of `C`, `f(closedCell i e)` misses a point of `openCell i e`, then
the cellular chain trace in degree `i` vanishes. -/
theorem trace_cellularChainComplexMap_f_eq_zero_of_forall_exists_mem_openCell_notMem {f : C(C, C)}
    (hf : IsCellular C C (TopCat.ofHom f)) (i : ℕ)
    (hmiss : ∀ e : cell C i, ∃ p ∈ openCell i e,
      p ∉ Subtype.val '' (f '' {x : C | (x : X) ∈ closedCell i e})) :
    LinearMap.trace K ↥((cellularChainComplex C (ModuleCat.of K K : ModuleCat.{w} K)).X i)
      (((cellularChainComplexMap C C hf (ModuleCat.of K K : ModuleCat.{w} K)).f i).hom) = 0 := by
  rw [trace_cellularChainComplexMap_f_eq_finsum_cellularMapCoeff C K hf i]
  have hz : ∀ e : cell C i, cellularMapCoeff C K hf i e e = 0 :=
    fun e ↦ cellularMapCoeff_eq_zero_of_exists_mem_openCell_notMem C K hf e (hmiss e)
  simp_rw [hz, finsum_zero]

/-- **Cell-disjointness vanishing criterion (missed-point form).** If `f : C(C, C)` is cellular on
a finite CW complex `C` and for every dimension `i : ℕ` and every `i`-cell `e`, `f(closedCell i e)`
misses at least one point of `openCell i e`, then `lefschetzNumber K f = 0`. -/
theorem lefschetzNumber_eq_zero_of_forall_exists_mem_openCell_notMem {f : C(C, C)}
    (hf : IsCellular C C (TopCat.ofHom f))
    (hmiss : ∀ (i : ℕ) (e : cell C i), ∃ p ∈ openCell i e,
      p ∉ Subtype.val '' (f '' {x : C | (x : X) ∈ closedCell i e})) :
    lefschetzNumber K f = 0 := by
  rw [lefschetzNumber_eq_finsum_trace_cellularChainComplexMap C K hf]
  have hz : ∀ i : ℕ, (-1 : K) ^ i *
      LinearMap.trace K ↥((cellularChainComplex C (ModuleCat.of K K : ModuleCat.{w} K)).X i)
        (((cellularChainComplexMap C C hf (ModuleCat.of K K : ModuleCat.{w} K)).f i).hom) = 0 :=
    fun i ↦ by
      rw [trace_cellularChainComplexMap_f_eq_zero_of_forall_exists_mem_openCell_notMem C K hf i
        (hmiss i), mul_zero]
  simp_rw [hz, finsum_zero]

/-- **Cell-disjointness vanishing criterion (disjoint open-cell form).** If `f : C(C, C)` is
cellular on a finite CW complex `C` and `f(closedCell i e)` is disjoint from `openCell i e` for
every `i` and `e`, then `lefschetzNumber K f = 0`. -/
theorem lefschetzNumber_eq_zero_of_forall_disjoint_openCell {f : C(C, C)}
    (hf : IsCellular C C (TopCat.ofHom f))
    (hdisj : ∀ (i : ℕ) (e : cell C i),
      Disjoint (Subtype.val '' (f '' {x : C | (x : X) ∈ closedCell i e})) (openCell i e)) :
    lefschetzNumber K f = 0 :=
  lefschetzNumber_eq_zero_of_forall_exists_mem_openCell_notMem C K hf fun i e ↦
    ⟨map i e 0, ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩,
      (hdisj i e).notMem_of_mem_right ⟨0, Metric.mem_ball_self zero_lt_one, rfl⟩⟩

end Field

/-- **Dimension-`0` fixed-point count.** For a finite discrete space `D` and any map `g : C(D, D)`,
`lefschetzNumber K g = (Nat.card {x : D | g x = x} : K)`. -/
theorem lefschetzNumber_of_discreteTopology (K : Type w) [Field K] {D : Type w}
    [TopologicalSpace D] [DiscreteTopology D] [_root_.Finite D] (g : C(D, D)) :
    lefschetzNumber K g = (Nat.card {x : D | g x = x} : K) := by
  classical
  let _ := Fintype.ofFinite D
  rw [lefschetzNumber_eq_sum_range K g (N := 1) fun i hi ↦
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{w} K) i
      (ModuleCat.of K K) (TopCat.of D) (by omega)]
  rw [Finset.sum_range_one, pow_zero, one_mul]
  let eZ : ZerothHomotopy (TopCat.of D) ≃ D :=
    { toFun := Quot.lift id fun a b hab ↦ by
        obtain ⟨γ⟩ := hab
        have h01 : γ 0 = γ 1 :=
          IsPreconnected.constant isPreconnected_univ γ.continuous.continuousOn
            (Set.mem_univ (0 : unitInterval)) (Set.mem_univ (1 : unitInterval))
        exact γ.source.symm.trans (h01.trans γ.target)
      invFun := ZerothHomotopy.mk
      left_inv := fun c ↦ Quot.inductionOn c fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eH : singularHomologyObj K D 0 ≃ₗ[K] (D → K) :=
    ((((TopCat.of D).singularHomology₀Iso (ModuleCat.of K K) ≪≫
        (Sigma.reindex eZ (fun _ : D ↦ ModuleCat.of K K)) ≪≫
        ModuleCat.coprodIsoDirectSum (fun _ : D ↦ ModuleCat.of K K)).toLinearEquiv).trans
      (DirectSum.linearEquivFunOnFintype K D fun _ ↦ K))
  have heH_sec (x : D) :
      eH (singularHomology₀Section (ModuleCat.of K K) (X := TopCat.of D) x (1 : K)) =
        Pi.single x 1 := by
    have hcomp := ConcreteCategory.congr_hom
      (singularHomology₀Section_singularHomology₀Iso_hom (ModuleCat.of K K)
        (X := TopCat.of D) x) (1 : K)
    have hre := ConcreteCategory.congr_hom
      (Sigma.ι_reindex_hom eZ (fun _ : D ↦ ModuleCat.of K K) (eZ.symm x)) (1 : K)
    dsimp only [eH, LinearEquiv.trans_apply, Iso.toLinearEquiv_apply, Iso.trans_hom,
      ModuleCat.comp_apply]
    change DirectSum.linearEquivFunOnFintype K D (fun _ ↦ K)
      ((ModuleCat.coprodIsoDirectSum fun _ : D ↦ ModuleCat.of K K).hom
        ((Sigma.reindex eZ (fun _ : D ↦ ModuleCat.of K K)).hom
          (((TopCat.of D).singularHomology₀Iso (ModuleCat.of K K)).hom
            (singularHomology₀Section (ModuleCat.of K K) (X := TopCat.of D) x (1 : K))))) = _
    rw [ConcreteCategory.comp_apply] at hcomp hre
    have hcomp' : ((TopCat.of D).singularHomology₀Iso (ModuleCat.of K K)).hom
        (singularHomology₀Section (ModuleCat.of K K) (X := TopCat.of D) x (1 : K)) =
        Sigma.ι ((fun _ : D ↦ ModuleCat.of K K) ∘ eZ) (eZ.symm x) (1 : K) := hcomp
    rw [hcomp', hre, eZ.apply_symm_apply, ModuleCat.ι_coprodIsoDirectSum_hom_apply,
      DirectSum.linearEquivFunOnFintype_lof]
  let T : (D → K) →ₗ[K] (D → K) := eH.conj (singularHomologyEndo K g 0)
  have hT_single (x : D) : T (Pi.single x 1) = Pi.single (g x) 1 := by
    change eH (singularHomologyEndo K g 0 (eH.symm (Pi.single x 1))) = Pi.single (g x) 1
    have hsymm : eH.symm (Pi.single x 1) =
        singularHomology₀Section (ModuleCat.of K K) (X := TopCat.of D) x (1 : K) :=
      eH.injective (by rw [eH.apply_symm_apply, heH_sec])
    rw [hsymm]
    have hnat := ConcreteCategory.congr_hom
      (singularHomology₀Section_naturality (ModuleCat.of K K) (TopCat.ofHom g) x) (1 : K)
    exact (congrArg eH hnat).trans (heH_sec (g x))
  change LinearMap.trace K _ (singularHomologyEndo K g 0) = _
  rw [← LinearMap.trace_conj' _ eH, LinearMap.trace_eq_matrix_trace K (Pi.basisFun K D),
    Matrix.trace]
  have hdiag (x : D) :
      LinearMap.toMatrix (Pi.basisFun K D) (Pi.basisFun K D) T x x =
        if g x = x then (1 : K) else 0 := by
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, hT_single, Pi.basisFun_repr, Pi.single_apply]
    simp only [eq_comm]
  have hsum : ∑ x : D, (LinearMap.toMatrix (Pi.basisFun K D) (Pi.basisFun K D) T).diag x =
      ∑ x : D, if g x = x then (1 : K) else 0 :=
    Finset.sum_congr rfl fun x _ ↦ (Matrix.diag_apply _ x).trans (hdiag x)
  rw [hsum, Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

end CellularHopfTrace

end TauCeti
