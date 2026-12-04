module

public import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
public import TauCeti.AlgebraicTopology.FundamentalGroup.WedgeSum

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.AlgebraicTopology.FundamentalGroup.PlaneMinusPoints

/-!
# Classification of Bouquets of Circles and Finitely Punctured Complex Planes

This module applies free-group rank invariance (obtained via abelianization in
`Equiv.ofFreeGroupEquiv`) to classify bouquets of circles and complements of finite subsets of the
complex plane up to homeomorphism, homotopy equivalence, and fundamental-group isomorphism. It
constructs reindexing homeomorphisms on arbitrary wedge sums of pointed spaces, identifies the
abelianized fundamental group of a bouquet of circles with `FreeAbelianGroup`, normalizes arbitrary
finite subsets of $\mathbb{C}$ to standard integer points via Lagrange-interpolated polynomial
shears, and proves the complete six-way classification equivalence for finitely punctured complex
planes.

## Main declarations

- `TauCeti.WedgeSum.reindexMap`, `TauCeti.WedgeSum.reindexHomeomorph`,
  `TauCeti.WedgeSum.abelianizationCircleFundamentalGroupAddEquiv`,
  `TauCeti.WedgeSum.nonempty_circleFundamentalGroupMulEquiv_iff`,
  `TauCeti.WedgeSum.nonempty_circleHomotopyEquiv_iff`,
  `TauCeti.WedgeSum.nonempty_circleHomeomorph_iff`, `TauCeti.WedgeSum.tfae_circle`: reindexing
  homeomorphisms of wedge sums, free-abelian identification of
  $\pi_1(\bigvee_i S^1)^{\mathrm{ab}}$, and classification of bouquets of circles
- `TauCeti.exists_homeomorph_complex_image_eq_range_ncard`,
  `TauCeti.exists_homeomorph_image_eq_iff_ncard_eq`,
  `TauCeti.nonempty_compl_homotopyEquiv_iff_ncard_eq`,
  `TauCeti.nonempty_compl_homeomorph_iff_ncard_eq`, `TauCeti.tfae_finite_compl_complex`: polynomial
  shear normalization of finite subsets of $\mathbb{C}$ and complete ambient homeomorphism,
  punctured-plane homeomorphism, homotopy-equivalence, and fundamental-group classification
-/

@[expose] public section

noncomputable section

namespace TauCeti

namespace WedgeSum

section Reindex

universe u v w

/-- Continuous reindexing map $\bigvee_{i \in \iota} X_{e(i)} \to \bigvee_{k \in \kappa} X_k$ on
wedge sums induced by a function $e : \iota \to \kappa$ on index types. -/
def reindexMap {ι : Type u} {κ : Type v} {X : κ → Type w}
    [∀ k, TopologicalSpace (X k)] (e : ι → κ) (x : ∀ k, X k) :
    C(WedgeSum (fun i ↦ x (e i)), WedgeSum x) :=
  lift (fun i ↦ incl x (e i)) (base x) fun i ↦ incl_apply_self (e i)

/-- Definitional unfolding of `TauCeti.WedgeSum.reindexMap` as a wedge-sum lift of the reindexed
summand inclusions. -/
lemma reindexMap_def {ι : Type u} {κ : Type v} {X : κ → Type w}
    [∀ k, TopologicalSpace (X k)] (e : ι → κ) (x : ∀ k, X k) :
    reindexMap e x = lift (fun i ↦ incl x (e i)) (base x) (fun i ↦ incl_apply_self (e i)) :=
  rfl

/-- `TauCeti.WedgeSum.reindexMap` sends the wedge basepoint to the wedge basepoint. -/
@[simp, grind =]
lemma reindexMap_base {ι : Type u} {κ : Type v} {X : κ → Type w}
    [∀ k, TopologicalSpace (X k)] (e : ι → κ) (x : ∀ k, X k) :
    reindexMap e x (base (fun i ↦ x (e i))) = base x := by
  rw [reindexMap_def, lift_base]

/-- `TauCeti.WedgeSum.reindexMap` sends the $i$-th summand inclusion to the $e(i)$-th summand
inclusion. -/
@[simp, grind =]
lemma reindexMap_incl {ι : Type u} {κ : Type v} {X : κ → Type w}
    [∀ k, TopologicalSpace (X k)] (e : ι → κ) (x : ∀ k, X k) (i : ι) (z : X (e i)) :
    reindexMap e x (incl (fun i ↦ x (e i)) i z) = incl x (e i) z := by
  rw [reindexMap_def, lift_incl]

/-- Reindexing a wedge sum along the identity map on indices yields the identity continuous map. -/
@[simp, grind =]
theorem reindexMap_id {ι : Type u} {X : ι → Type w} [∀ i, TopologicalSpace (X i)] (x : ∀ i, X i) :
    reindexMap (id : ι → ι) x = ContinuousMap.id (WedgeSum x) :=
  hom_ext (reindexMap_base id x) fun i ↦ ContinuousMap.ext fun z ↦ reindexMap_incl id x i z

/-- Reindexing a wedge sum along a composite function $f \circ e$ factors as the composition of
the reindexing continuous maps. -/
@[simp, grind =]
theorem reindexMap_comp {ι : Type u} {κ : Type v} {μ : Type*} {X : μ → Type w}
    [∀ m, TopologicalSpace (X m)] (f : κ → μ) (e : ι → κ) (x : ∀ m, X m) :
    reindexMap (f ∘ e) x = (reindexMap f x).comp (reindexMap e (fun k ↦ x (f k))) :=
  hom_ext
    ((reindexMap_base (f ∘ e) x).trans ((reindexMap_base f x).symm.trans
      (congrArg (reindexMap f x) (reindexMap_base e (fun k ↦ x (f k))).symm)))
    fun i ↦ ContinuousMap.ext fun z ↦
      (reindexMap_incl (f ∘ e) x i z).trans ((reindexMap_incl f x (e i) z).symm.trans
        (congrArg (reindexMap f x) (reindexMap_incl e (fun k ↦ x (f k)) i z).symm))

private def reindexInvIncl {ι : Type u} {κ : Type v} {X : κ → Type w}
    [∀ k, TopologicalSpace (X k)] (e : ι ≃ κ) (x : ∀ k, X k) (k : κ) :
    C(X k, WedgeSum fun i ↦ x (e i)) := by
  let h : k = e (e.symm k) := (e.apply_symm_apply k).symm
  exact h ▸ incl (fun i ↦ x (e i)) (e.symm k)

private lemma reindexInvIncl_apply_eq {ι : Type u} {κ : Type v} {X : κ → Type w}
    [∀ k, TopologicalSpace (X k)] (e : ι ≃ κ) (x : ∀ k, X k) (i : ι) (z : X (e i)) :
    reindexInvIncl e x (e i) z = incl (fun j ↦ x (e j)) i z := by
  unfold reindexInvIncl
  have h : ∀ {j : ι} (hj : j = i) (hk : e i = e j),
      (hk ▸ incl (fun m ↦ x (e m)) j : C(X (e i), WedgeSum fun m ↦ x (e m))) z =
        incl (fun m ↦ x (e m)) i z := by
    rintro j rfl _
    rfl
  exact h (e.symm_apply_apply i) (e.apply_symm_apply (e i)).symm

private def reindexInvMap {ι : Type u} {κ : Type v} {X : κ → Type w}
    [∀ k, TopologicalSpace (X k)] (e : ι ≃ κ) (x : ∀ k, X k) :
    C(WedgeSum x, WedgeSum (fun i ↦ x (e i))) :=
  lift (reindexInvIncl e x) (base (fun i ↦ x (e i))) fun k ↦ by
    obtain ⟨i, rfl⟩ := e.surjective k
    rw [reindexInvIncl_apply_eq, incl_apply_self]

private lemma reindexInvMap_comp_reindexMap {ι : Type u} {κ : Type v} {X : κ → Type w}
    [∀ k, TopologicalSpace (X k)] (e : ι ≃ κ) (x : ∀ k, X k) :
    (reindexInvMap e x).comp (reindexMap e x) = ContinuousMap.id _ := by
  refine hom_ext ?_ fun i ↦ ContinuousMap.ext fun z ↦ ?_
  · simp only [ContinuousMap.comp_apply, reindexMap_base, reindexInvMap, lift_base,
      ContinuousMap.id_apply]
  · simp only [ContinuousMap.comp_apply, reindexMap_incl, reindexInvMap, lift_incl,
      reindexInvIncl_apply_eq, ContinuousMap.id_apply]

private lemma reindexMap_comp_reindexInvMap {ι : Type u} {κ : Type v} {X : κ → Type w}
    [∀ k, TopologicalSpace (X k)] (e : ι ≃ κ) (x : ∀ k, X k) :
    (reindexMap e x).comp (reindexInvMap e x) = ContinuousMap.id _ := by
  refine hom_ext ?_ fun k ↦ ?_
  · simp only [ContinuousMap.comp_apply, reindexInvMap, lift_base, reindexMap_base,
      ContinuousMap.id_apply]
  · obtain ⟨i, rfl⟩ := e.surjective k
    ext z
    simp only [ContinuousMap.comp_apply, reindexInvMap, lift_incl, reindexInvIncl_apply_eq,
      reindexMap_incl, ContinuousMap.id_apply]

/-- Reindexing homeomorphism $\bigvee_{i \in \iota} X_{e(i)} \simeq_t \bigvee_{k \in \kappa} X_k$
on wedge sums of pointed spaces induced by an equivalence of index types $e : \iota \simeq \kappa$.
-/
@[no_expose] def reindexHomeomorph {ι : Type u} {κ : Type v} {X : κ → Type w}
    [∀ k, TopologicalSpace (X k)] (e : ι ≃ κ) (x : ∀ k, X k) :
    WedgeSum (fun i ↦ x (e i)) ≃ₜ WedgeSum x where
  toFun := reindexMap e x
  invFun := reindexInvMap e x
  left_inv v := DFunLike.congr_fun (reindexInvMap_comp_reindexMap e x) v
  right_inv w := DFunLike.congr_fun (reindexMap_comp_reindexInvMap e x) w
  continuous_toFun := (reindexMap e x).continuous
  continuous_invFun := (reindexInvMap e x).continuous

/-- The underlying function of `TauCeti.WedgeSum.reindexHomeomorph` is
`TauCeti.WedgeSum.reindexMap`. -/
lemma reindexHomeomorph_def {ι : Type u} {κ : Type v} {X : κ → Type w}
    [∀ k, TopologicalSpace (X k)] (e : ι ≃ κ) (x : ∀ k, X k) :
    (reindexHomeomorph e x : WedgeSum (fun i ↦ x (e i)) → WedgeSum x) = reindexMap e x := by
  ext v
  rfl

/-- `TauCeti.WedgeSum.reindexHomeomorph` sends the wedge basepoint to the wedge basepoint. -/
@[simp, grind =]
lemma reindexHomeomorph_base {ι : Type u} {κ : Type v} {X : κ → Type w}
    [∀ k, TopologicalSpace (X k)] (e : ι ≃ κ) (x : ∀ k, X k) :
    reindexHomeomorph e x (base (fun i ↦ x (e i))) = base x :=
  reindexMap_base e x

/-- `TauCeti.WedgeSum.reindexHomeomorph` sends the $i$-th summand inclusion to the $e(i)$-th
summand inclusion. -/
@[simp, grind =]
lemma reindexHomeomorph_incl {ι : Type u} {κ : Type v} {X : κ → Type w}
    [∀ k, TopologicalSpace (X k)] (e : ι ≃ κ) (x : ∀ k, X k) (i : ι) (z : X (e i)) :
    reindexHomeomorph e x (incl (fun i ↦ x (e i)) i z) = incl x (e i) z :=
  reindexMap_incl e x i z

/-- The inverse of `TauCeti.WedgeSum.reindexHomeomorph` sends the wedge basepoint to the wedge
basepoint. -/
@[simp, grind =]
lemma reindexHomeomorph_symm_base {ι : Type u} {κ : Type v} {X : κ → Type w}
    [∀ k, TopologicalSpace (X k)] (e : ι ≃ κ) (x : ∀ k, X k) :
    (reindexHomeomorph e x).symm (base x) = base (fun i ↦ x (e i)) := by
  apply (reindexHomeomorph e x).injective
  rw [Homeomorph.apply_symm_apply, reindexHomeomorph_base]

/-- The inverse of `TauCeti.WedgeSum.reindexHomeomorph` sends the $e(i)$-th summand inclusion back
to the $i$-th summand inclusion. -/
@[simp, grind =]
lemma reindexHomeomorph_symm_incl {ι : Type u} {κ : Type v} {X : κ → Type w}
    [∀ k, TopologicalSpace (X k)] (e : ι ≃ κ) (x : ∀ k, X k) (i : ι) (z : X (e i)) :
    (reindexHomeomorph e x).symm (incl x (e i) z) = incl (fun i ↦ x (e i)) i z := by
  apply (reindexHomeomorph e x).injective
  rw [Homeomorph.apply_symm_apply, reindexHomeomorph_incl]

/-- Reindexing a wedge sum along `Equiv.refl ι` yields the identity homeomorphism. -/
@[simp, grind =]
theorem reindexHomeomorph_refl {ι : Type u} {X : ι → Type w} [∀ i, TopologicalSpace (X i)]
    (x : ∀ i, X i) :
    reindexHomeomorph (Equiv.refl ι) x = Homeomorph.refl (WedgeSum x) :=
  Homeomorph.ext fun v ↦ DFunLike.congr_fun (reindexMap_id x) v

/-- Reindexing a wedge sum along a composite equivalence `e.trans e'` factors as the composition of
the reindexing homeomorphisms. -/
@[simp, grind =]
theorem reindexHomeomorph_trans {ι : Type u} {κ : Type v} {μ : Type*} {X : μ → Type w}
    [∀ m, TopologicalSpace (X m)] (e : ι ≃ κ) (e' : κ ≃ μ) (x : ∀ m, X m) :
    reindexHomeomorph (e.trans e') x =
      (reindexHomeomorph e (fun k ↦ x (e' k))).trans (reindexHomeomorph e' x) :=
  Homeomorph.ext fun v ↦ DFunLike.congr_fun (reindexMap_comp e' e x) v

end Reindex

section CircleClassification

open scoped ContinuousMap

universe u v

/-- Additive isomorphism
$\pi_1(\bigvee_{i \in \iota} S^1, \mathrm{base})^{\mathrm{ab}} \simeq_+
\mathrm{FreeAbelianGroup}\ \iota$
sending the abelianization class of the counterclockwise loop around the $i$-th circle to the free
abelian generator `FreeAbelianGroup.of i`. -/
def abelianizationCircleFundamentalGroupAddEquiv (ι : Type u) :
    Additive (Group.Abelianization
      (_root_.FundamentalGroup (WedgeSum fun _ : ι ↦ (1 : Circle)) (base _))) ≃+
      FreeAbelianGroup ι :=
  MulEquiv.toAdditive (circleFundamentalGroupMulEquiv ι).abelianizationCongr

/-- Definitional unfolding of `TauCeti.WedgeSum.abelianizationCircleFundamentalGroupAddEquiv` via
`MulEquiv.toAdditive` and `MulEquiv.abelianizationCongr`. -/
lemma abelianizationCircleFundamentalGroupAddEquiv_def (ι : Type u) :
    abelianizationCircleFundamentalGroupAddEquiv ι =
      MulEquiv.toAdditive (circleFundamentalGroupMulEquiv ι).abelianizationCongr :=
  rfl

/-- Action of `TauCeti.WedgeSum.abelianizationCircleFundamentalGroupAddEquiv` on an
abelianized loop class `Additive.ofMul (Abelianization.of g)`. -/
@[simp, grind =]
lemma abelianizationCircleFundamentalGroupAddEquiv_of {ι : Type u}
    (g : _root_.FundamentalGroup (WedgeSum fun _ : ι ↦ (1 : Circle)) (base _)) :
    abelianizationCircleFundamentalGroupAddEquiv ι (Additive.ofMul (Group.Abelianization.of g)) =
      Additive.ofMul (Group.Abelianization.of (circleFundamentalGroupMulEquiv ι g)) :=
  rfl

/-- `TauCeti.WedgeSum.abelianizationCircleFundamentalGroupAddEquiv` maps the counterclockwise
generator loop around the $i$-th circle to `FreeAbelianGroup.of i`. -/
@[grind =]
theorem abelianizationCircleFundamentalGroupAddEquiv_expLoop {ι : Type u} (i : ι) :
    abelianizationCircleFundamentalGroupAddEquiv ι
      (Additive.ofMul (Group.Abelianization.of
        (_root_.FundamentalGroup.mapOfEq (incl (fun _ : ι ↦ (1 : Circle)) i) (incl_apply_self i)
          (_root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop))))) =
      FreeAbelianGroup.of i := by
  rw [abelianizationCircleFundamentalGroupAddEquiv_of, circleFundamentalGroupMulEquiv_expLoop]
  rfl

/-- The inverse of `TauCeti.WedgeSum.abelianizationCircleFundamentalGroupAddEquiv` sends the free
abelian generator `FreeAbelianGroup.of i` to the abelianized counterclockwise generator loop around
the $i$-th circle. -/
@[simp, grind =]
theorem abelianizationCircleFundamentalGroupAddEquiv_symm_of {ι : Type u} (i : ι) :
    (abelianizationCircleFundamentalGroupAddEquiv ι).symm (FreeAbelianGroup.of i) =
      Additive.ofMul (Group.Abelianization.of
        (_root_.FundamentalGroup.mapOfEq (incl (fun _ : ι ↦ (1 : Circle)) i) (incl_apply_self i)
          (_root_.FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk Circle.expLoop)))) :=
  (AddEquiv.symm_apply_eq _).mpr (abelianizationCircleFundamentalGroupAddEquiv_expLoop i).symm

/-- **Fundamental-group classification of bouquets of circles**: two bouquets of circles indexed by
$\iota$ and $\kappa$ have isomorphic fundamental groups at their wedge points if and only if
$\iota$ and $\kappa$ are in bijection. -/
theorem nonempty_circleFundamentalGroupMulEquiv_iff {ι : Type u} {κ : Type v} :
    Nonempty (_root_.FundamentalGroup (WedgeSum fun _ : ι ↦ (1 : Circle)) (base _) ≃*
      _root_.FundamentalGroup (WedgeSum fun _ : κ ↦ (1 : Circle)) (base _)) ↔
      Nonempty (ι ≃ κ) := by
  constructor
  · rintro ⟨φ⟩
    exact ⟨Equiv.ofFreeGroupEquiv
      ((circleFundamentalGroupMulEquiv ι).symm.trans
        (φ.trans (circleFundamentalGroupMulEquiv κ)))⟩
  · rintro ⟨e⟩
    exact ⟨_root_.FundamentalGroup.homeomorphMulEquivOfEq
      (reindexHomeomorph e (fun _ : κ ↦ (1 : Circle)))
      (reindexHomeomorph_base e (fun _ : κ ↦ (1 : Circle)))⟩

/-- **Homotopy classification of bouquets of circles**: two bouquets of circles indexed by $\iota$
and $\kappa$ are homotopy equivalent if and only if $\iota$ and $\kappa$ are in bijection. -/
theorem nonempty_circleHomotopyEquiv_iff {ι : Type u} {κ : Type v} :
    Nonempty (WedgeSum (fun _ : ι ↦ (1 : Circle)) ≃ₕ WedgeSum (fun _ : κ ↦ (1 : Circle))) ↔
      Nonempty (ι ≃ κ) := by
  rw [← nonempty_circleFundamentalGroupMulEquiv_iff]
  constructor
  · rintro ⟨e⟩
    exact e.nonempty_fundamentalGroupMulEquiv (base _) (base _)
  · rw [nonempty_circleFundamentalGroupMulEquiv_iff]
    rintro ⟨e⟩
    exact ⟨(reindexHomeomorph e (fun _ : κ ↦ (1 : Circle))).toHomotopyEquiv⟩

/-- **Homeomorphism classification of bouquets of circles**: two bouquets of circles indexed by
$\iota$ and $\kappa$ are homeomorphic if and only if $\iota$ and $\kappa$ are in bijection. -/
theorem nonempty_circleHomeomorph_iff {ι : Type u} {κ : Type v} :
    Nonempty (WedgeSum (fun _ : ι ↦ (1 : Circle)) ≃ₜ WedgeSum (fun _ : κ ↦ (1 : Circle))) ↔
      Nonempty (ι ≃ κ) := by
  constructor
  · rintro ⟨e⟩
    exact nonempty_circleHomotopyEquiv_iff.mp ⟨e.toHomotopyEquiv⟩
  · rintro ⟨e⟩
    exact ⟨reindexHomeomorph e (fun _ : κ ↦ (1 : Circle))⟩

/-- **Four-way classification equivalence for bouquets of circles**: for any two index types
$\iota$ and $\kappa$, the following four conditions are equivalent:
1. there exists a bijection $\iota \simeq \kappa$;
2. the bouquets $\bigvee_{i \in \iota} S^1$ and $\bigvee_{k \in \kappa} S^1$ are homeomorphic;
3. the bouquets $\bigvee_{i \in \iota} S^1$ and $\bigvee_{k \in \kappa} S^1$ are homotopy
   equivalent;
4. their fundamental groups at the wedge points are isomorphic. -/
theorem tfae_circle {ι : Type u} {κ : Type v} :
    List.TFAE
      [Nonempty (ι ≃ κ),
        Nonempty (WedgeSum (fun _ : ι ↦ (1 : Circle)) ≃ₜ WedgeSum (fun _ : κ ↦ (1 : Circle))),
        Nonempty (WedgeSum (fun _ : ι ↦ (1 : Circle)) ≃ₕ WedgeSum (fun _ : κ ↦ (1 : Circle))),
        Nonempty (_root_.FundamentalGroup (WedgeSum fun _ : ι ↦ (1 : Circle)) (base _) ≃*
          _root_.FundamentalGroup (WedgeSum fun _ : κ ↦ (1 : Circle)) (base _))] := by
  tfae_have 2 ↔ 1 := nonempty_circleHomeomorph_iff
  tfae_have 3 ↔ 1 := nonempty_circleHomotopyEquiv_iff
  tfae_have 4 ↔ 1 := nonempty_circleFundamentalGroupMulEquiv_iff
  tfae_finish

/-- Positive non-vacuity witness for bouquet classification: the figure-eight bouquet indexed by
`Fin 2` is homeomorphic to the bouquet indexed by `Bool`. -/
theorem nonempty_circleHomeomorph_fin_two_bool :
    Nonempty (WedgeSum (fun _ : Fin 2 ↦ (1 : Circle)) ≃ₜ
      WedgeSum (fun _ : Bool ↦ (1 : Circle))) :=
  nonempty_circleHomeomorph_iff.mpr ⟨finTwoEquiv⟩

/-- Negative non-tautology witness for bouquet classification: a single circle (`Fin 1`) is not
homotopy equivalent to the figure-eight bouquet (`Fin 2`). -/
theorem isEmpty_circleHomotopyEquiv_fin_one_fin_two :
    IsEmpty (WedgeSum (fun _ : Fin 1 ↦ (1 : Circle)) ≃ₕ
      WedgeSum (fun _ : Fin 2 ↦ (1 : Circle))) := by
  rw [← not_nonempty_iff, nonempty_circleHomotopyEquiv_iff]
  rintro ⟨e⟩
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_fin] at hcard
  omega

end CircleClassification

end WedgeSum

section PuncturedPlaneClassification

open Complex Set
open scoped ContinuousMap

/-- Vertical shear homeomorphism $z \mapsto z + \psi(z.\mathrm{re}) i$ of $\mathbb{C}$ along a
continuous real function $\psi : \mathbb{R} \to \mathbb{R}$. -/
private def complexShearIm (ψ : ℝ → ℝ) (hψ : Continuous ψ) : ℂ ≃ₜ ℂ where
  toFun z := z + (ψ z.re : ℂ) * I
  invFun z := z - (ψ z.re : ℂ) * I
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Horizontal shear homeomorphism $z \mapsto z - \phi(z.\mathrm{im})$ of $\mathbb{C}$ along a
continuous real function $\phi : \mathbb{R} \to \mathbb{R}$. -/
private def complexShearRe (φ : ℝ → ℝ) (hφ : Continuous φ) : ℂ ≃ₜ ℂ where
  toFun z := z - (φ z.im : ℂ)
  invFun z := z + (φ z.im : ℂ)
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **Canonical ambient normalization of finite subsets of $\mathbb{C}$**: for every finite subset
$s \subseteq \mathbb{C}$, there exists a self-homeomorphism $e : \mathbb{C} \simeq_t \mathbb{C}$
carrying $s$ onto the standard integer points $\{0, 1, \dots, s.\mathrm{ncard} - 1\} \subseteq
\mathbb{C}$. -/
theorem exists_homeomorph_complex_image_eq_range_ncard {s : Set ℂ} (hs : s.Finite) :
    ∃ e : ℂ ≃ₜ ℂ,
      e '' s = ((Finset.range s.ncard).image (fun k : ℕ ↦ (k : ℂ)) : Set ℂ) := by
  classical
  obtain ⟨t, ht⟩ :=
    ((hs.prod hs).image fun p : ℂ × ℂ ↦ (p.1 - p.2).re / (p.1 - p.2).im).exists_notMem
  have hu : (1 + t * I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg re h
  let L : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (1 + t * I) hu
  have hre : InjOn (fun z : ℂ ↦ (L z).re) s := by
    intro a ha b hb hab
    by_contra hne
    have hsub : (a - b).re = t * (a - b).im := by
      simp only [L, Homeomorph.coe_mulLeft₀, mul_re, add_re, one_re, mul_im, ofReal_re, I_re,
        ofReal_im, I_im, add_im, one_im] at hab
      simp only [sub_re, sub_im]
      linarith
    have him : (a - b).im ≠ 0 := fun h ↦
      hne (sub_eq_zero.1 (Complex.ext (by simpa [h] using hsub) (by simpa using h)))
    exact ht ⟨(a, b), ⟨ha, hb⟩, by simp only [hsub, mul_div_assoc, div_self him, mul_one]⟩
  have hcard : hs.toFinset.card = s.ncard := (Set.ncard_eq_toFinset_card s hs).symm
  let eqv : ↥hs.toFinset ≃ Fin s.ncard := hs.toFinset.equivFinOfCardEq hcard
  let idx : ℂ → ℕ := fun z ↦ if hz : z ∈ hs.toFinset then (eqv ⟨z, hz⟩).val else 0
  have idx_apply {z : ℂ} (hz : z ∈ hs.toFinset) : idx z = (eqv ⟨z, hz⟩).val :=
    dite_eq_left hz
  have hreFin : InjOn (fun z : ℂ ↦ (L z).re) hs.toFinset := by rwa [hs.coe_toFinset]
  let P := Lagrange.interpolate hs.toFinset (fun z : ℂ ↦ (L z).re)
    fun z : ℂ ↦ (idx z : ℝ) - (L z).im
  let S₁ : ℂ ≃ₜ ℂ := L.trans (complexShearIm (fun x ↦ P.eval x) P.continuous)
  have hS₁_im {z : ℂ} (hz : z ∈ s) : (S₁ z).im = (idx z : ℝ) := by
    have hP := Lagrange.eval_interpolate_at_node
      (r := fun w : ℂ ↦ (idx w : ℝ) - (L w).im) hreFin (hs.mem_toFinset.2 hz)
    beta_reduce at hP
    simp only [S₁, Homeomorph.trans_apply, complexShearIm, Homeomorph.homeomorph_mk_coe,
      Equiv.coe_fn_mk, add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero,
      add_zero]
    linarith
  have himFin : InjOn (fun z : ℂ ↦ (S₁ z).im) hs.toFinset := by
    intro a ha b hb hab
    have ha' : a ∈ s := hs.mem_toFinset.1 ha
    have hb' : b ∈ s := hs.mem_toFinset.1 hb
    have hab' : (S₁ a).im = (S₁ b).im := hab
    rw [hS₁_im ha', hS₁_im hb', Nat.cast_inj, idx_apply ha, idx_apply hb] at hab'
    exact congrArg Subtype.val (eqv.injective (Fin.ext hab'))
  let Q := Lagrange.interpolate hs.toFinset (fun z : ℂ ↦ (S₁ z).im) fun z : ℂ ↦ (S₁ z).re
  let S₂ : ℂ ≃ₜ ℂ := S₁.trans (complexShearRe (fun y ↦ Q.eval y) Q.continuous)
  have hS₂ {z : ℂ} (hz : z ∈ s) : S₂ z = (idx z : ℂ) * I := by
    have hQ : Q.eval (S₁ z).im = (S₁ z).re := Lagrange.eval_interpolate_at_node
      (r := fun w : ℂ ↦ (S₁ w).re) himFin (hs.mem_toFinset.2 hz)
    apply Complex.ext
    · simp only [S₂, Homeomorph.trans_apply, complexShearRe, Homeomorph.homeomorph_mk_coe,
        Equiv.coe_fn_mk, sub_re, ofReal_re, hQ, sub_self, mul_re, natCast_re, I_re, mul_zero,
        natCast_im, I_im, mul_one]
    · simp only [S₂, Homeomorph.trans_apply, complexShearRe, Homeomorph.homeomorph_mk_coe,
        Equiv.coe_fn_mk, sub_im, ofReal_im, sub_zero, hS₁_im hz, mul_im, natCast_re, I_im,
        mul_one, natCast_im, I_re, mul_zero, add_zero]
  have hnegI : (-I : ℂ) ≠ 0 := neg_ne_zero.mpr I_ne_zero
  let e : ℂ ≃ₜ ℂ := S₂.trans (Homeomorph.mulRight₀ (-I) hnegI)
  have he {z : ℂ} (hz : z ∈ s) : e z = (idx z : ℂ) := by
    simp only [e, Homeomorph.trans_apply, Homeomorph.coe_mulRight₀, hS₂ hz, mul_assoc,
      mul_neg, I_mul_I, neg_neg, mul_one]
  refine ⟨e, ?_⟩
  ext w
  simp only [mem_image, Finset.coe_image, Finset.coe_range, mem_Iio]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hzFin : z ∈ hs.toFinset := hs.mem_toFinset.2 hz
    refine ⟨idx z, ?_, (he hz).symm⟩
    rw [idx_apply hzFin]
    exact (eqv ⟨z, hzFin⟩).isLt
  · rintro ⟨k, hk, rfl⟩
    let a := eqv.symm ⟨k, hk⟩
    have ha : (a : ℂ) ∈ s := hs.mem_toFinset.1 a.2
    refine ⟨a, ha, ?_⟩
    rw [he ha, idx_apply a.2]
    exact congrArg Nat.cast (congrArg Fin.val (eqv.apply_symm_apply ⟨k, hk⟩))

private lemma pathConnectedSpace_compl_finite_complex {s : Set ℂ} (hs : s.Finite) :
    PathConnectedSpace ↥sᶜ := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  exact isPathConnected_iff_pathConnectedSpace.mp
    (hs.countable.isPathConnected_compl_of_one_lt_rank hrank)

/-- Two finite subsets $s, t \subseteq \mathbb{C}$ are related by an ambient self-homeomorphism of
$\mathbb{C}$ if and only if $s.\mathrm{ncard} = t.\mathrm{ncard}$. -/
theorem exists_homeomorph_image_eq_iff_ncard_eq {s t : Set ℂ} (hs : s.Finite) (ht : t.Finite) :
    (∃ e : ℂ ≃ₜ ℂ, e '' s = t) ↔ s.ncard = t.ncard := by
  constructor
  · rintro ⟨e, rfl⟩
    exact (Set.ncard_image_of_injective s e.injective).symm
  · intro hcard
    obtain ⟨es, hes⟩ := exists_homeomorph_complex_image_eq_range_ncard hs
    obtain ⟨et, het⟩ := exists_homeomorph_complex_image_eq_range_ncard ht
    refine ⟨es.trans et.symm, ?_⟩
    change (et.symm ∘ es) '' s = t
    rw [image_comp, hes, hcard, ← het]
    ext z
    simp only [mem_image]
    constructor
    · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
      simpa only [Homeomorph.symm_apply_apply] using hx
    · intro hz
      exact ⟨et z, ⟨z, hz, rfl⟩, et.symm_apply_apply z⟩

/-- For finite subsets $s, t \subseteq \mathbb{C}$, the punctured planes $\mathbb{C} \setminus s$
and $\mathbb{C} \setminus t$ are homotopy equivalent if and only if $s.\mathrm{ncard} =
t.\mathrm{ncard}$. -/
theorem nonempty_compl_homotopyEquiv_iff_ncard_eq {s t : Set ℂ} (hs : s.Finite) (ht : t.Finite) :
    Nonempty (↥sᶜ ≃ₕ ↥tᶜ) ↔ s.ncard = t.ncard := by
  constructor
  · rintro ⟨e⟩
    have hps : PathConnectedSpace ↥sᶜ := pathConnectedSpace_compl_finite_complex hs
    have hpt : PathConnectedSpace ↥tᶜ := pathConnectedSpace_compl_finite_complex ht
    obtain ⟨z⟩ := hps.nonempty
    obtain ⟨w⟩ := hpt.nonempty
    obtain ⟨φ⟩ := e.nonempty_fundamentalGroupMulEquiv z w
    obtain ⟨es⟩ := nonempty_fundamentalGroup_compl_mulEquiv_freeGroup hs z
    obtain ⟨et⟩ := nonempty_fundamentalGroup_compl_mulEquiv_freeGroup ht w
    have eqv : s ≃ t := Equiv.ofFreeGroupEquiv (es.symm.trans (φ.trans et))
    exact Set.ncard_congr' eqv
  · intro hcard
    obtain ⟨e, he⟩ := (exists_homeomorph_image_eq_iff_ncard_eq hs ht).mpr hcard
    have hcompl : e '' sᶜ = tᶜ := by rw [e.image_compl, he]
    exact ⟨((e.image sᶜ).trans (Homeomorph.setCongr hcompl)).toHomotopyEquiv⟩

/-- For finite subsets $s, t \subseteq \mathbb{C}$, the punctured planes $\mathbb{C} \setminus s$
and $\mathbb{C} \setminus t$ are homeomorphic if and only if $s.\mathrm{ncard} = t.\mathrm{ncard}$.
-/
theorem nonempty_compl_homeomorph_iff_ncard_eq {s t : Set ℂ} (hs : s.Finite) (ht : t.Finite) :
    Nonempty (↥sᶜ ≃ₜ ↥tᶜ) ↔ s.ncard = t.ncard := by
  constructor
  · rintro ⟨e⟩
    exact (nonempty_compl_homotopyEquiv_iff_ncard_eq hs ht).mp ⟨e.toHomotopyEquiv⟩
  · intro hcard
    obtain ⟨e, he⟩ := (exists_homeomorph_image_eq_iff_ncard_eq hs ht).mpr hcard
    have hcompl : e '' sᶜ = tᶜ := by rw [e.image_compl, he]
    exact ⟨(e.image sᶜ).trans (Homeomorph.setCongr hcompl)⟩

/-- **Ambient homeomorphism and homotopy classification of finitely punctured complex planes**: for
any two finite subsets $s, t \subseteq \mathbb{C}$, the following six conditions are equivalent:
1. $s.\mathrm{ncard} = t.\mathrm{ncard}$;
2. there exists a bijection $s \simeq t$;
3. there exists an ambient homeomorphism $e : \mathbb{C} \simeq_t \mathbb{C}$ with $e(s) = t$;
4. the punctured planes $\mathbb{C} \setminus s$ and $\mathbb{C} \setminus t$ are homeomorphic;
5. the punctured planes $\mathbb{C} \setminus s$ and $\mathbb{C} \setminus t$ are homotopy
   equivalent;
6. for all basepoints $z \in \mathbb{C} \setminus s$ and $w \in \mathbb{C} \setminus t$, the
   fundamental groups $\pi_1(\mathbb{C} \setminus s, z)$ and $\pi_1(\mathbb{C} \setminus t, w)$
   are isomorphic. -/
theorem tfae_finite_compl_complex {s t : Set ℂ} (hs : s.Finite) (ht : t.Finite) :
    List.TFAE
      [s.ncard = t.ncard,
        Nonempty (↥s ≃ ↥t),
        ∃ e : ℂ ≃ₜ ℂ, e '' s = t,
        Nonempty (↥sᶜ ≃ₜ ↥tᶜ),
        Nonempty (↥sᶜ ≃ₕ ↥tᶜ),
        ∀ (z : ↥sᶜ) (w : ↥tᶜ),
          Nonempty (_root_.FundamentalGroup ↥sᶜ z ≃* _root_.FundamentalGroup ↥tᶜ w)] := by
  tfae_have 1 → 2 := fun hcard ↦ by
    let _ := hs.fintype
    let _ := ht.fintype
    exact ⟨Fintype.equivOfCardEq <| by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]; exact hcard⟩
  tfae_have 2 → 1 := fun ⟨eqv⟩ ↦ Set.ncard_congr' eqv
  tfae_have 1 → 3 := (exists_homeomorph_image_eq_iff_ncard_eq hs ht).mpr
  tfae_have 3 → 4 := fun ⟨e, he⟩ ↦ by
    have hcompl : e '' sᶜ = tᶜ := by rw [e.image_compl, he]
    exact ⟨(e.image sᶜ).trans (Homeomorph.setCongr hcompl)⟩
  tfae_have 4 → 5 := fun ⟨e⟩ ↦ ⟨e.toHomotopyEquiv⟩
  tfae_have 5 → 6 := fun ⟨e⟩ z w ↦ by
    have : PathConnectedSpace ↥sᶜ := pathConnectedSpace_compl_finite_complex hs
    exact e.nonempty_fundamentalGroupMulEquiv z w
  tfae_have 6 → 2 := fun hfg ↦ by
    have hps : PathConnectedSpace ↥sᶜ := pathConnectedSpace_compl_finite_complex hs
    have hpt : PathConnectedSpace ↥tᶜ := pathConnectedSpace_compl_finite_complex ht
    obtain ⟨z⟩ := hps.nonempty
    obtain ⟨w⟩ := hpt.nonempty
    obtain ⟨φ⟩ := hfg z w
    obtain ⟨es⟩ := nonempty_fundamentalGroup_compl_mulEquiv_freeGroup hs z
    obtain ⟨et⟩ := nonempty_fundamentalGroup_compl_mulEquiv_freeGroup ht w
    exact ⟨Equiv.ofFreeGroupEquiv (es.symm.trans (φ.trans et))⟩
  tfae_finish

/-- Positive non-vacuity witness for punctured-plane classification: $\mathbb{C} \setminus \{0, 1\}$
is homeomorphic to $\mathbb{C} \setminus \{i, -i\}$. -/
theorem nonempty_compl_pair_homeomorph :
    Nonempty (↥({(0 : ℂ), 1}ᶜ : Set ℂ) ≃ₜ ↥({I, -I}ᶜ : Set ℂ)) := by
  have hs : ({(0 : ℂ), 1} : Set ℂ).Finite := (finite_singleton 1).insert 0
  have ht : ({I, -I} : Set ℂ).Finite := (finite_singleton (-I)).insert I
  rw [nonempty_compl_homeomorph_iff_ncard_eq hs ht]
  have h01 : (0 : ℂ) ≠ 1 := zero_ne_one
  have hI : (I : ℂ) ≠ -I := fun h ↦ by
    have him := congrArg im h
    simp only [I_im, neg_im] at him
    linarith
  rw [ncard_pair h01, ncard_pair hI]

/-- Negative non-tautology witness for punctured-plane classification: the once-punctured plane
$\mathbb{C} \setminus \{0\}$ is not homotopy equivalent to the twice-punctured plane
$\mathbb{C} \setminus \{0, 1\}$. -/
theorem isEmpty_compl_singleton_pair_homotopyEquiv :
    IsEmpty (↥({(0 : ℂ)}ᶜ : Set ℂ) ≃ₕ ↥({(0 : ℂ), 1}ᶜ : Set ℂ)) := by
  have hs : ({(0 : ℂ)} : Set ℂ).Finite := finite_singleton 0
  have ht : ({(0 : ℂ), 1} : Set ℂ).Finite := (finite_singleton 1).insert 0
  rw [← not_nonempty_iff, nonempty_compl_homotopyEquiv_iff_ncard_eq hs ht, ncard_singleton,
    ncard_pair zero_ne_one]
  omega

end PuncturedPlaneClassification

end TauCeti

end
