module

public import PaperLib.RepresentationTheory.SymmetricGroup.IntegralSpecht
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.Combinatorics.Young.Tableau
public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.Symmetric.Relabel
public import TauCeti.RepresentationTheory.Symmetric.RowColumnSubgroup
public import TauCeti.RepresentationTheory.Symmetric.Specht.Module
public import TauCeti.RepresentationTheory.Symmetric.Symmetrizer

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Span.Basic
import TauCeti.Algebra.MonoidAlgebra.MapDomain
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Principal Left Ideal Realizations of Permutation and Specht Modules

This module realizes the Young permutation module $M_R^\mu$ and the Specht module $S_R^\mu$ as
principal left ideals in $R[\mathfrak{S}_n]$ over any commutative ring $R$:

1. **Reversed Young symmetrizers and bitableau elements**: for tableaux $t, P, Q$ of shape $\mu$,
   $\mathbf{E}_t = \nabla_{\mathrm{Col}\,t}^- \nabla_{\mathrm{Row}\,t}$ and
   $\mathbf{E}_{P, Q} = \nabla_{\mathrm{Col}\,P}^- w_{P, Q} \nabla_{\mathrm{Row}\,Q}$ with
   $w_{P, Q} \cdot Q = P$.
2. **Principal left ideal isomorphisms**: for any fixed tableau $T$ of shape $\mu$, the injective
   $R[\mathfrak{S}_{|\mu|}]$-linear map `tabloidToAlg R T` sends $\{P\} \mapsto w_{P, T} a_T$ and
   $e_P \mapsto \mathbf{E}_{P, T}$, giving $M_R^\mu \simeq R[\mathfrak{S}_{|\mu|}] a_T$,
   $S_R^\mu \simeq R[\mathfrak{S}_{|\mu|}] \mathbf{E}_T$, and the free $R$-basis
   $\{\mathbf{E}_{P, T}\}$ of $R[\mathfrak{S}_{|\mu|}] \mathbf{E}_T$ over standard tableaux $P$.
3. **Straightening and `Fin n` partition transport**: straightening identities for $a \cdot e_U$
   transfer directly to $a \mathbf{E}_{U, V} = \sum_Q \alpha_Q \mathbf{E}_{Q, V}$, together with
   partition-indexed `Fin n` counterparts in $R[\mathfrak{S}_n]$.

All results hold over any commutative ring $R$ using only standard Lean axioms.

## Main declarations (`namespace RepresentationTheory.SymmetricGroup`)

* `youngSymmetrizerE`, `youngElementE`, `youngElementE_self`,
  `youngElementE_eq_single_mul_youngSymmetrizerE`,
  `youngElementE_eq_youngSymmetrizerE_mul_single`, `single_mul_youngElementE`,
  `youngElementE_mul_single`.
* `leftIdealGenerated`, `mem_leftIdealGenerated_iff`, `tabloidToAlg`, `coeff_tabloidToAlg`,
  `tabloidToAlg_injective`, `tabloidToAlg_single_tabloid`, `tabloidToAlg_polytabloid`,
  `range_tabloidToAlg`, `tabloidLeftIdealEquiv`, `spechtLeftIdealEquiv`,
  `spechtLeftIdealEquiv_apply_polytabloid`, `standardYoungElementEBasis`,
  `standardYoungElementEBasis_apply`.
* `mul_youngElementE_eq_sum_of_polytabloid`, `partitionYoungSymmetrizerE`,
  `partitionYoungElementE`, `spechtModuleLeftIdealEquiv`,
  `spechtModuleLeftIdealEquiv_apply_polytabloid`, `standardPartitionYoungElementEBasis`,
  `mul_partitionYoungElementE_eq_sum_of_polytabloid`.
-/

public section

open TauCeti TauCeti.YoungTableau
open scoped BigOperators MonoidAlgebra

namespace RepresentationTheory.SymmetricGroup

/-! ### Private Group-Algebra and Tableau Helpers -/

section Helpers

private theorem relabelPerm_self {μ : YoungDiagram} (T : YoungTableau μ) :
    relabelPerm T T = 1 := by ext k; simp [relabelPerm_apply]

private theorem relabelPerm_relabel_right {μ : YoungDiagram} (g : Equiv.Perm (Fin μ.card))
    (P Q : YoungTableau μ) : relabelPerm Q (relabel g P) = g * relabelPerm Q P := by
  ext k; simp [relabelPerm_apply, relabel_apply, Equiv.Perm.mul_apply]

private theorem relabelPerm_relabel_left {μ : YoungDiagram} (g : Equiv.Perm (Fin μ.card))
    (P Q : YoungTableau μ) : relabelPerm (relabel g Q) P = relabelPerm Q P * g⁻¹ := by
  ext k; simp [relabelPerm_apply, relabel_symm_apply, Equiv.Perm.mul_apply]

private theorem relabelPerm_inv {μ : YoungDiagram} (P Q : YoungTableau μ) :
    (relabelPerm Q P)⁻¹ = relabelPerm P Q := by
  apply Equiv.ext; intro k; apply (relabelPerm Q P).injective; simp [relabelPerm_apply]

private theorem single_mul_single_inv_one {R : Type*} [CommRing R] {G : Type*} [Group G] (g : G) :
    MonoidAlgebra.single g (1 : R) * MonoidAlgebra.single g⁻¹ (1 : R) = 1 := by
  rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one, MonoidAlgebra.one_def]

private theorem single_inv_mul_single_one {R : Type*} [CommRing R] {G : Type*} [Group G] (g : G) :
    MonoidAlgebra.single g⁻¹ (1 : R) * MonoidAlgebra.single g (1 : R) = 1 := by
  rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, MonoidAlgebra.one_def]

private theorem coeff_single_mul_monoidAlgebra {R : Type*} [CommRing R] {G : Type*} [Group G]
    (g : G) (r : R) (f : R[G]) (u : G) :
    (MonoidAlgebra.single g r * f).coeff u = r * f.coeff (g⁻¹ * u) := by
  classical
  induction f using MonoidAlgebra.induction_on with
  | of h =>
    simp only [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, mul_one,
      MonoidAlgebra.coeff_single, Finsupp.single_apply, eq_inv_mul_iff_mul_eq]
    split_ifs <;> simp
  | add f₁ f₂ ih₁ ih₂ => simp [mul_add, ih₁, ih₂]
  | smul a f ih => simp [ih, mul_left_comm]

private theorem coeff_ofMulAction_apply {R : Type*} [CommRing R] {G X : Type*} [Group G]
    [MulAction G X] (g : G) (v : R[X]) (q : X) :
    (_root_.Representation.ofMulAction R G X g v).coeff q = v.coeff (g⁻¹ • q) := by
  classical
  rw [← MonoidAlgebra.sum_coeff_single v, Finsupp.sum, map_sum, MonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun q₀ _ ↦ ?_
  have hsmul : MonoidAlgebra.single q₀ (v.coeff q₀) =
      v.coeff q₀ • MonoidAlgebra.single q₀ (1 : R) := by simp [MonoidAlgebra.smul_single]
  rw [hsmul, map_smul, _root_.Representation.ofMulAction_single]
  simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, smul_eq_mul, eq_inv_smul_iff]

private theorem asAlgebraHom_eq_sum_asModule {R G V : Type*} [CommRing R] [Monoid G]
    [AddCommGroup V] [Module R V] (ρ : _root_.Representation R G V) {ι : Type*} [Fintype ι]
    (a : R[G]) (u : V) (f : ι → V) (α : ι → R)
    (h : ρ.asAlgebraHom a u = ∑ i : ι, α i • f i) :
    a • ρ.asModuleEquiv.symm u =
      ∑ i : ι, algebraMap R R[G] (α i) • ρ.asModuleEquiv.symm (f i) := by
  apply ρ.asModuleEquiv.injective
  rw [_root_.Representation.asModuleEquiv_map_smul, ρ.asModuleEquiv.apply_symm_apply, map_sum, h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.Representation.asModuleEquiv_map_smul, ρ.asModuleEquiv.apply_symm_apply,
    AlgHom.commutes, Algebra.algebraMap_eq_smul_one]; simp

end Helpers

/-! ### Part 1: Reversed Young Symmetrizer `E_T` and Bitableau Elements `E_{P, Q}` -/

section YoungElementE

variable (R : Type*) [CommRing R] {μ : YoungDiagram}

/-- The **reversed Young symmetrizer** `E_t = b_t * a_t`. -/
noncomputable def youngSymmetrizerE (t : YoungTableau μ) : R[Equiv.Perm (Fin μ.card)] :=
  columnAntisymmetrizer (R := R) t * rowSymmetrizer (R := R) t

/-- Unfolding formula for `youngSymmetrizerE`. -/
theorem youngSymmetrizerE_def (t : YoungTableau μ) :
    youngSymmetrizerE R t = columnAntisymmetrizer (R := R) t * rowSymmetrizer (R := R) t := (rfl)

/-- Relabeling conjugates the reversed Young symmetrizer. -/
@[simp]
theorem youngSymmetrizerE_relabel (σ : Equiv.Perm (Fin μ.card)) (t : YoungTableau μ) :
    youngSymmetrizerE R (relabel σ t) =
      MonoidAlgebra.single σ (1 : R) * youngSymmetrizerE R t *
        MonoidAlgebra.single σ⁻¹ (1 : R) := by
  rw [youngSymmetrizerE_def, youngSymmetrizerE_def, columnAntisymmetrizer_relabel,
    rowSymmetrizer_relabel]
  simp only [mul_assoc]
  rw [← mul_assoc (MonoidAlgebra.single σ⁻¹ (1 : R)), single_inv_mul_single_one, one_mul]

/-- Column permutations act on the left of `youngSymmetrizerE` by their sign. -/
theorem mul_youngSymmetrizerE_left (t : YoungTableau μ) (q : colSubgroup t) :
    MonoidAlgebra.single (q : Equiv.Perm (Fin μ.card)) (1 : R) * youngSymmetrizerE R t =
      ((Equiv.Perm.sign (q : Equiv.Perm (Fin μ.card)) : ℤ) : R) • youngSymmetrizerE R t := by
  rw [youngSymmetrizerE_def, ← mul_assoc, mul_columnAntisymmetrizer_left, smul_mul_assoc]

/-- Row permutations act trivially on the right of `youngSymmetrizerE`. -/
theorem mul_youngSymmetrizerE_right (t : YoungTableau μ) (p : rowSubgroup t) :
    youngSymmetrizerE R t * MonoidAlgebra.single (p : Equiv.Perm (Fin μ.card)) (1 : R) =
      youngSymmetrizerE R t := by
  rw [youngSymmetrizerE_def, mul_assoc, mul_rowSymmetrizer_right]

/-- The **bitableau element** `E_{P, Q} = b_P * w_{P, Q} * a_Q`, where
`w_{P, Q} = relabelPerm Q P` carries `Q` to `P`. -/
noncomputable def youngElementE (P Q : YoungTableau μ) : R[Equiv.Perm (Fin μ.card)] :=
  columnAntisymmetrizer (R := R) P * MonoidAlgebra.single (relabelPerm Q P) (1 : R) *
    rowSymmetrizer (R := R) Q

/-- Unfolding formula for `youngElementE`. -/
theorem youngElementE_def (P Q : YoungTableau μ) :
    youngElementE R P Q = columnAntisymmetrizer (R := R) P *
      MonoidAlgebra.single (relabelPerm Q P) (1 : R) * rowSymmetrizer (R := R) Q := (rfl)

/-- When `P = Q`, the bitableau element `E_{T, T}` reduces to `youngSymmetrizerE R T`. -/
@[simp]
theorem youngElementE_self (T : YoungTableau μ) :
    youngElementE R T T = youngSymmetrizerE R T := by
  rw [youngElementE_def, youngSymmetrizerE_def, relabelPerm_self, ← MonoidAlgebra.one_def, mul_one]

/-- Left-shift factorization `E_{P, Q} = w_{P, Q} * E_Q`. -/
theorem youngElementE_eq_single_mul_youngSymmetrizerE (P Q : YoungTableau μ) :
    youngElementE R P Q =
      MonoidAlgebra.single (relabelPerm Q P) (1 : R) * youngSymmetrizerE R Q := by
  have hcol : columnAntisymmetrizer (R := R) P = MonoidAlgebra.single (relabelPerm Q P) (1 : R) *
      columnAntisymmetrizer (R := R) Q * MonoidAlgebra.single (relabelPerm Q P)⁻¹ (1 : R) := by
    rw [← columnAntisymmetrizer_relabel, relabel_relabelPerm]
  rw [youngElementE_def, youngSymmetrizerE_def, hcol]; simp only [mul_assoc]
  rw [← mul_assoc (MonoidAlgebra.single (relabelPerm Q P)⁻¹ (1 : R)),
    single_inv_mul_single_one, one_mul]

/-- Right-shift factorization `E_{P, Q} = E_P * w_{P, Q}`. -/
theorem youngElementE_eq_youngSymmetrizerE_mul_single (P Q : YoungTableau μ) :
    youngElementE R P Q =
      youngSymmetrizerE R P * MonoidAlgebra.single (relabelPerm Q P) (1 : R) := by
  have hrow : rowSymmetrizer (R := R) Q = MonoidAlgebra.single (relabelPerm Q P)⁻¹ (1 : R) *
      rowSymmetrizer (R := R) P * MonoidAlgebra.single (relabelPerm Q P) (1 : R) := by
    have hQ : rowSymmetrizer (R := R) Q =
        rowSymmetrizer (R := R) (relabel (relabelPerm Q P)⁻¹ P) := by
      rw [relabelPerm_inv, relabel_relabelPerm]
    rw [hQ, rowSymmetrizer_relabel, inv_inv]
  rw [youngElementE_def, youngSymmetrizerE_def, hrow]; simp only [mul_assoc]
  rw [← mul_assoc (MonoidAlgebra.single (relabelPerm Q P) (1 : R)),
    single_mul_single_inv_one, one_mul]

/-- Left multiplication by a group element relabels the first tableau of `E_{P, Q}`. -/
@[simp]
theorem single_mul_youngElementE (g : Equiv.Perm (Fin μ.card)) (P Q : YoungTableau μ) :
    MonoidAlgebra.single g (1 : R) * youngElementE R P Q = youngElementE R (relabel g P) Q := by
  rw [youngElementE_eq_single_mul_youngSymmetrizerE, youngElementE_eq_single_mul_youngSymmetrizerE,
    ← mul_assoc, MonoidAlgebra.single_mul_single, mul_one, relabelPerm_relabel_right]

/-- Right multiplication by a group element relabels the second tableau of `E_{P, Q}` by `g⁻¹`. -/
@[simp]
theorem youngElementE_mul_single (g : Equiv.Perm (Fin μ.card)) (P Q : YoungTableau μ) :
    youngElementE R P Q * MonoidAlgebra.single g (1 : R) = youngElementE R P (relabel g⁻¹ Q) := by
  rw [youngElementE_eq_youngSymmetrizerE_mul_single, youngElementE_eq_youngSymmetrizerE_mul_single,
    mul_assoc, MonoidAlgebra.single_mul_single, mul_one, relabelPerm_relabel_left, inv_inv]

end YoungElementE

/-! ### Part 2: Principal Left Ideals and Isomorphisms `M^μ ≃ A a_T` and `S^μ ≃ A E_T` -/

section LeftIdeal

/-- The **principal left ideal** `R[G] * x` generated by `x` in `R[G]`. -/
noncomputable def leftIdealGenerated (R : Type*) [CommRing R] {G : Type*} [Monoid G] (x : R[G]) :
    Submodule R[G] R[G] := Submodule.span R[G] {x}

/-- Unfolding formula for `leftIdealGenerated`. -/
theorem leftIdealGenerated_def (R : Type*) [CommRing R] {G : Type*} [Monoid G] (x : R[G]) :
    leftIdealGenerated R x = Submodule.span R[G] {x} := (rfl)

/-- Membership in `leftIdealGenerated R x` is equivalent to being a left multiple of `x`. -/
@[simp]
theorem mem_leftIdealGenerated_iff {R : Type*} [CommRing R] {G : Type*} [Monoid G] {x y : R[G]} :
    y ∈ leftIdealGenerated R x ↔ ∃ a : R[G], a * x = y := by
  rw [leftIdealGenerated_def, Submodule.mem_span_singleton]; simp only [smul_eq_mul]

/-- Every element belongs to the principal left ideal it generates. -/
theorem self_mem_leftIdealGenerated {R : Type*} [CommRing R] {G : Type*} [Monoid G] (x : R[G]) :
    x ∈ leftIdealGenerated R x := mem_leftIdealGenerated_iff.mpr ⟨1, one_mul x⟩

/-- Any left multiple of `x` lies in `leftIdealGenerated R x`. -/
theorem mul_mem_leftIdealGenerated {R : Type*} [CommRing R] {G : Type*} [Monoid G] (a x : R[G]) :
    a * x ∈ leftIdealGenerated R x := mem_leftIdealGenerated_iff.mpr ⟨a, rfl⟩

variable (R : Type*) [CommRing R] {μ : YoungDiagram}

/-- Embedding of the Young permutation module `M_R^μ` into `R[S_{|μ|}]` anchored at a tableau `T`,
sending each vector `v` to `∑ u, v(u · {T}) * u`. -/
noncomputable def tabloidToAlg (T : YoungTableau μ) :
    _root_.Representation.asModule (permutationModule (R := R) (shapePartition μ)).ρ →ₗ[
        R[Equiv.Perm (Fin μ.card)]]
      R[Equiv.Perm (Fin μ.card)] where
  toFun v := ∑ u : Equiv.Perm (Fin μ.card), MonoidAlgebra.single u
    (((permutationModule (R := R) (shapePartition μ)).ρ.asModuleEquiv v).coeff (u • tabloid T))
  map_add' v w := by
    simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.single_add,
      Finset.sum_add_distrib]
  map_smul' a v := by
    classical
    induction a using MonoidAlgebra.induction_on with
    | of g =>
      ext u
      simp only [RingHom.id_apply, smul_eq_mul, MonoidAlgebra.of_apply,
        coeff_single_mul_monoidAlgebra, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
        MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, one_mul]
      rw [_root_.Representation.asModuleEquiv_map_smul,
        _root_.Representation.asAlgebraHom_single_one]
      exact (coeff_ofMulAction_apply g _ _).trans (by rw [smul_smul])
    | add a₁ a₂ ih₁ ih₂ =>
      simp only [RingHom.id_apply, smul_eq_mul] at ih₁ ih₂ ⊢
      rw [add_smul, add_mul, ← ih₁, ← ih₂]
      simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.single_add,
        Finset.sum_add_distrib]
    | smul r a ih =>
      simp only [RingHom.id_apply, smul_eq_mul] at ih ⊢
      rw [smul_assoc, smul_mul_assoc, ← ih]
      simp only [map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
        ← MonoidAlgebra.smul_single', Finset.smul_sum]

/-- Definitional expansion of `tabloidToAlg R T v`. -/
theorem tabloidToAlg_def (T : YoungTableau μ)
    (v : _root_.Representation.asModule (permutationModule (R := R) (shapePartition μ)).ρ) :
    tabloidToAlg R T v = ∑ u : Equiv.Perm (Fin μ.card), MonoidAlgebra.single u
      (((permutationModule (R := R) (shapePartition μ)).ρ.asModuleEquiv v).coeff
        (u • tabloid T)) := by
  rw [tabloidToAlg]
  rfl

/-- Coefficient formula for `tabloidToAlg R T`: the coefficient at `u` is the coefficient of `v`
at the tabloid `u • tabloid T`. -/
@[simp]
theorem coeff_tabloidToAlg (T : YoungTableau μ)
    (v : _root_.Representation.asModule (permutationModule (R := R) (shapePartition μ)).ρ)
    (u : Equiv.Perm (Fin μ.card)) :
    (tabloidToAlg R T v).coeff u =
      ((permutationModule (R := R) (shapePartition μ)).ρ.asModuleEquiv v).coeff
        (u • tabloid T) := by
  classical
  change (∑ w : Equiv.Perm (Fin μ.card), MonoidAlgebra.single w _).coeff u = _
  rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp [MonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Formula for `tabloidToAlg R T` on a basis tabloid `single q 1` as a sum over all permutations
moving `tabloid T` to `q`. -/
theorem tabloidToAlg_single_eq_sum (T : YoungTableau μ)
    (q : Equiv.Perm (Fin μ.card) ⧸ youngSubgroup (shapePartition μ))
    [DecidablePred fun u : Equiv.Perm (Fin μ.card) ↦ u • tabloid T = q] :
    tabloidToAlg R T (MonoidAlgebra.single q (1 : R)) =
      ∑ u ∈ Finset.univ.filter (fun u : Equiv.Perm (Fin μ.card) ↦ u • tabloid T = q),
        MonoidAlgebra.single u (1 : R) := by
  classical
  ext u
  let ρ := (permutationModule (R := R) (shapePartition μ)).ρ
  change (tabloidToAlg R T (ρ.asModuleEquiv.symm (MonoidAlgebra.single q (1 : R)))).coeff u = _
  rw [coeff_tabloidToAlg, ρ.asModuleEquiv.apply_symm_apply, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq,
    Finset.mem_filter, Finset.mem_univ, true_and, eq_comm]

/-- `tabloidToAlg R T` is injective over any commutative ring `R`. -/
theorem tabloidToAlg_injective (T : YoungTableau μ) : Function.Injective (tabloidToAlg R T) := by
  intro v w hvw
  apply (permutationModule (R := R) (shapePartition μ)).ρ.asModuleEquiv.injective
  ext q; obtain ⟨P, rfl⟩ := tabloid_surjective q
  have hcoeff := congrArg (fun x : R[Equiv.Perm (Fin μ.card)] ↦ x.coeff (relabelPerm T P)) hvw
  rw [coeff_tabloidToAlg, coeff_tabloidToAlg, ← tabloid_relabel, relabel_relabelPerm] at hcoeff
  exact hcoeff

/-- `tabloidToAlg R T` sends the tabloid `{P}` to `w_{P, T} * a_T`. -/
@[simp]
theorem tabloidToAlg_single_tabloid (T P : YoungTableau μ) :
    tabloidToAlg R T (MonoidAlgebra.single (tabloid P) (1 : R)) =
      MonoidAlgebra.single (relabelPerm T P) (1 : R) * rowSymmetrizer (R := R) T := by
  classical
  ext u
  let ρ := (permutationModule (R := R) (shapePartition μ)).ρ
  change (tabloidToAlg R T
    (ρ.asModuleEquiv.symm (MonoidAlgebra.single (tabloid P) (1 : R)))).coeff u = _
  rw [coeff_tabloidToAlg, ρ.asModuleEquiv.apply_symm_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, coeff_single_mul_monoidAlgebra, one_mul, rowSymmetrizer_coeff]
  have hiff : tabloid P = u • tabloid T ↔ (relabelPerm T P)⁻¹ * u ∈ rowSubgroup T := by
    conv_lhs => rw [← relabel_relabelPerm T P, tabloid_relabel]
    exact smul_tabloid_eq_iff
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (hiff.mp h₁) h₂
  · exact absurd (hiff.mpr h₂) h₁
  · rfl

/-- `tabloidToAlg R T` sends the polytabloid `e_P` to the bitableau element `E_{P, T}`. -/
@[simp]
theorem tabloidToAlg_polytabloid (T P : YoungTableau μ) :
    tabloidToAlg R T (polytabloid (R := R) P) = youngElementE R P T := by
  let ρ := (permutationModule (R := R) (shapePartition μ)).ρ
  have hpoly : ρ.asModuleEquiv.symm (polytabloid (R := R) P) =
      columnAntisymmetrizer (R := R) P •
        ρ.asModuleEquiv.symm (MonoidAlgebra.single (tabloid P) (1 : R)) := by
    apply ρ.asModuleEquiv.injective
    rw [_root_.Representation.asModuleEquiv_map_smul, ρ.asModuleEquiv.apply_symm_apply,
      ρ.asModuleEquiv.apply_symm_apply]
    exact polytabloid_def P
  change tabloidToAlg R T (ρ.asModuleEquiv.symm (polytabloid (R := R) P)) = _
  rw [hpoly, map_smul, smul_eq_mul]
  change columnAntisymmetrizer (R := R) P *
    tabloidToAlg R T (MonoidAlgebra.single (tabloid P) (1 : R)) = _
  rw [tabloidToAlg_single_tabloid, youngElementE_def, mul_assoc]

/-- The image of `tabloidToAlg R T` is the principal left ideal generated by `rowSymmetrizer T`. -/
theorem range_tabloidToAlg (T : YoungTableau μ) :
    LinearMap.range (tabloidToAlg R T) = leftIdealGenerated R (rowSymmetrizer (R := R) T) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, rfl⟩
    let ρ := (permutationModule (R := R) (shapePartition μ)).ρ
    have hv : v = ∑ q ∈ (ρ.asModuleEquiv v).coeff.support,
        MonoidAlgebra.single (1 : Equiv.Perm (Fin μ.card)) ((ρ.asModuleEquiv v).coeff q) •
          ρ.asModuleEquiv.symm (MonoidAlgebra.single q (1 : R)) := by
      apply ρ.asModuleEquiv.injective; rw [map_sum]
      conv_lhs => rw [← MonoidAlgebra.sum_coeff_single (ρ.asModuleEquiv v), Finsupp.sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [_root_.Representation.asModuleEquiv_map_smul, ρ.asModuleEquiv.apply_symm_apply,
        _root_.Representation.asAlgebraHom_single, map_one, LinearMap.smul_apply,
        one_apply_eq_self, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hv, map_sum]
    refine Submodule.sum_mem _ fun q _ ↦ ?_
    obtain ⟨P, rfl⟩ := tabloid_surjective q
    rw [map_smul, smul_eq_mul]
    change MonoidAlgebra.single (1 : Equiv.Perm (Fin μ.card))
        ((ρ.asModuleEquiv v).coeff (tabloid P)) *
      tabloidToAlg R T (MonoidAlgebra.single (tabloid P) (1 : R)) ∈ _
    rw [tabloidToAlg_single_tabloid, ← mul_assoc]; exact mul_mem_leftIdealGenerated _ _
  · rw [leftIdealGenerated_def, Submodule.span_singleton_le_iff_mem]
    refine ⟨(permutationModule (R := R) (shapePartition μ)).ρ.asModuleEquiv.symm
      (MonoidAlgebra.single (tabloid T) (1 : R)), ?_⟩
    change tabloidToAlg R T (MonoidAlgebra.single (tabloid T) (1 : R)) = _
    rw [tabloidToAlg_single_tabloid, relabelPerm_self, ← MonoidAlgebra.one_def, one_mul]

/-- **Principal left ideal isomorphism for the permutation module**: `M_R^μ ≃ R[S_{|μ|}] a_T` as
left `R[S_{|μ|}]`-modules over any commutative ring `R`. -/
noncomputable def tabloidLeftIdealEquiv (T : YoungTableau μ) :
    _root_.Representation.asModule (permutationModule (R := R) (shapePartition μ)).ρ ≃ₗ[
        R[Equiv.Perm (Fin μ.card)]]
      leftIdealGenerated R (rowSymmetrizer (R := R) T) :=
  (LinearEquiv.ofInjective (tabloidToAlg R T) (tabloidToAlg_injective R T)).trans
    (LinearEquiv.ofEq _ _ (range_tabloidToAlg R T))

/-- Applying `tabloidLeftIdealEquiv R T` and coercing to `R[S_{|μ|}]` equals `tabloidToAlg R T`. -/
@[simp]
theorem tabloidLeftIdealEquiv_apply_coe (T : YoungTableau μ)
    (v : _root_.Representation.asModule (permutationModule (R := R) (shapePartition μ)).ρ) :
    (tabloidLeftIdealEquiv R T v : R[Equiv.Perm (Fin μ.card)]) = tabloidToAlg R T v := (rfl)

private noncomputable def spechtToAlg (T : YoungTableau μ) :
    _root_.Representation.asModule (spechtSubrepresentation (R := R) μ).toRepresentation →ₗ[
        R[Equiv.Perm (Fin μ.card)]] R[Equiv.Perm (Fin μ.card)] :=
  (tabloidToAlg R T).comp ((spechtSubrepresentation (R := R) μ).asSubmodule.subtype.comp
    (spechtSubrepresentation (R := R) μ).asModuleEquivAsSubmodule.toLinearMap)

private theorem spechtToAlg_apply (T : YoungTableau μ)
    (x : _root_.Representation.asModule (spechtSubrepresentation (R := R) μ).toRepresentation) :
    spechtToAlg R T x = tabloidToAlg R T
      ((permutationModule (R := R) (shapePartition μ)).ρ.asModuleEquiv.symm
        ((spechtSubrepresentation (R := R) μ).toRepresentation.asModuleEquiv x).1) := by
  simp only [spechtToAlg, LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap]
  congr 1; apply (permutationModule (R := R) (shapePartition μ)).ρ.asModuleEquiv.injective
  rw [_root_.Representation.asModuleEquiv_apply,
    (permutationModule (R := R) (shapePartition μ)).ρ.asModuleEquiv.apply_symm_apply]
  exact (spechtSubrepresentation (R := R) μ).coe_asModuleEquivAsSubmodule_apply x

private theorem spechtToAlg_injective (T : YoungTableau μ) :
    Function.Injective (spechtToAlg R T) := by
  intro x y hxy; rw [spechtToAlg_apply, spechtToAlg_apply] at hxy
  exact (spechtSubrepresentation (R := R) μ).toRepresentation.asModuleEquiv.injective (Subtype.ext
    ((permutationModule (R := R) (shapePartition μ)).ρ.asModuleEquiv.symm.injective
      (tabloidToAlg_injective R T hxy)))

private theorem range_spechtToAlg (T : YoungTableau μ) :
    LinearMap.range (spechtToAlg R T) = leftIdealGenerated R (youngSymmetrizerE R T) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩; rw [spechtToAlg_apply]
    have hx : ((spechtSubrepresentation (R := R) μ).toRepresentation.asModuleEquiv x).1 ∈
        Submodule.span R (Set.range fun P : YoungTableau μ ↦ polytabloid (R := R) P) := by
      rw [← spechtSubrepresentation_toSubmodule]
      exact ((spechtSubrepresentation (R := R) μ).toRepresentation.asModuleEquiv x).2
    refine Submodule.span_induction (p := fun v _ ↦ tabloidToAlg R T
        ((permutationModule (R := R) (shapePartition μ)).ρ.asModuleEquiv.symm v) ∈
        leftIdealGenerated R (youngSymmetrizerE R T)) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨P, rfl⟩
      change tabloidToAlg R T (polytabloid (R := R) P) ∈ _
      rw [tabloidToAlg_polytabloid, youngElementE_eq_single_mul_youngSymmetrizerE]
      exact mul_mem_leftIdealGenerated _ _
    · rw [map_zero, map_zero]; exact Submodule.zero_mem _
    · intro v₁ v₂ _ _ hv₁ hv₂; rw [map_add, map_add]; exact Submodule.add_mem _ hv₁ hv₂
    · intro r v _ hv
      rw [_root_.Representation.asModuleEquiv_symm_map_smul, map_smul]
      exact Submodule.smul_mem _ _ hv
  · rw [leftIdealGenerated_def, Submodule.span_singleton_le_iff_mem]
    refine ⟨(spechtSubrepresentation (R := R) μ).toRepresentation.asModuleEquiv.symm
      ⟨polytabloid (R := R) T, polytabloid_mem_spechtSubrepresentation T⟩, ?_⟩
    rw [spechtToAlg_apply]
    change tabloidToAlg R T (polytabloid (R := R) T) = _
    rw [tabloidToAlg_polytabloid, youngElementE_self]

/-- **Principal left ideal isomorphism for the Specht module**: `S_R^μ ≃ R[S_{|μ|}] E_T` as left
`R[S_{|μ|}]`-modules over any commutative ring `R`. -/
noncomputable def spechtLeftIdealEquiv (T : YoungTableau μ) :
    _root_.Representation.asModule (spechtSubrepresentation (R := R) μ).toRepresentation ≃ₗ[
        R[Equiv.Perm (Fin μ.card)]]
      leftIdealGenerated R (youngSymmetrizerE R T) :=
  (LinearEquiv.ofInjective (spechtToAlg R T) (spechtToAlg_injective R T)).trans
    (LinearEquiv.ofEq _ _ (range_spechtToAlg R T))

/-- Applying `spechtLeftIdealEquiv R T` and coercing to `R[S_{|μ|}]` equals `tabloidToAlg R T`
on the underlying vector. -/
theorem spechtLeftIdealEquiv_apply_coe (T : YoungTableau μ)
    (x : _root_.Representation.asModule (spechtSubrepresentation (R := R) μ).toRepresentation) :
    (spechtLeftIdealEquiv R T x : R[Equiv.Perm (Fin μ.card)]) =
      tabloidToAlg R T
        ((permutationModule (R := R) (shapePartition μ)).ρ.asModuleEquiv.symm
          ((spechtSubrepresentation (R := R) μ).toRepresentation.asModuleEquiv x).1) :=
  spechtToAlg_apply R T x

/-- `spechtLeftIdealEquiv R T` maps the polytabloid `e_P` to the bitableau element `E_{P, T}`. -/
@[simp]
theorem spechtLeftIdealEquiv_apply_polytabloid (T P : YoungTableau μ) :
    (spechtLeftIdealEquiv R T
        ⟨polytabloid (R := R) P, polytabloid_mem_spechtSubrepresentation P⟩ :
          R[Equiv.Perm (Fin μ.card)]) =
      youngElementE R P T := by
  change (spechtLeftIdealEquiv R T
    ((spechtSubrepresentation (R := R) μ).toRepresentation.asModuleEquiv.symm
      ⟨polytabloid (R := R) P, polytabloid_mem_spechtSubrepresentation P⟩)).1 = _
  rw [spechtLeftIdealEquiv_apply_coe]
  exact tabloidToAlg_polytabloid R T P

/-- **Standard bitableau `R`-basis of the Specht left ideal `R[S_{|μ|}] E_T`** over any commutative
ring `R`, indexed by standard Young tableaux `P` of shape `μ`. -/
noncomputable def standardYoungElementEBasis (T : YoungTableau μ) :
    Module.Basis (StandardYoungTableau μ) R (leftIdealGenerated R (youngSymmetrizerE R T)) :=
  (standardPolytabloidBasisRing R μ).map
    ((spechtSubrepresentation (R := R) μ).toRepresentation.asModuleEquiv.symm.trans
      ((spechtLeftIdealEquiv R T).restrictScalars R))

/-- The `P`-th basis element of `standardYoungElementEBasis R T` is `E_{P, T}`. -/
@[simp]
theorem standardYoungElementEBasis_apply (T : YoungTableau μ) (P : StandardYoungTableau μ) :
    (standardYoungElementEBasis R T P : R[Equiv.Perm (Fin μ.card)]) =
      youngElementE R P.toTableau T := by
  change (spechtLeftIdealEquiv R T
    ((spechtSubrepresentation (R := R) μ).toRepresentation.asModuleEquiv.symm
      (standardPolytabloidBasisRing R μ P))).1 = _
  rw [spechtLeftIdealEquiv_apply_coe,
    (spechtSubrepresentation (R := R) μ).toRepresentation.asModuleEquiv.apply_symm_apply]
  have hcoe : (standardPolytabloidBasisRing R μ P :
      (permutationModule (R := R) (shapePartition μ)).V) = polytabloid (R := R) P.toTableau :=
    coe_standardPolytabloidBasisRing R μ P
  rw [hcoe]
  exact tabloidToAlg_polytabloid R T P.toTableau

end LeftIdeal

/-! ### Part 3: Straightening for `E_{U, V}` and `Fin n` Partition Transport -/

section Straightening

/-- **Straightening transfer to `E_{U, V}`**: any expansion of `a · e_U` as an `R`-linear
combination of standard polytabloids in `M_R^μ` yields the same expansion for `a * E_{U, V}` in
terms of standard bitableau elements `E_{Q, V}`. -/
theorem mul_youngElementE_eq_sum_of_polytabloid {R : Type*} [CommRing R] {μ : YoungDiagram}
    (U V : YoungTableau μ) (a : R[Equiv.Perm (Fin μ.card)]) (α : StandardYoungTableau μ → R)
    (h : (permutationModule (R := R) (shapePartition μ)).ρ.asAlgebraHom a
        (polytabloid (R := R) U) =
      ∑ Q : StandardYoungTableau μ, α Q • polytabloid (R := R) Q.toTableau) :
    a * youngElementE R U V =
      ∑ Q : StandardYoungTableau μ, α Q • youngElementE R Q.toTableau V := by
  let ρ := (permutationModule (R := R) (shapePartition μ)).ρ
  have happ := congrArg (tabloidToAlg R V) (asAlgebraHom_eq_sum_asModule ρ a _ _ α h)
  rw [map_smul, smul_eq_mul, map_sum,
    show tabloidToAlg R V (ρ.asModuleEquiv.symm (polytabloid (R := R) U)) =
      youngElementE R U V from tabloidToAlg_polytabloid R V U] at happ
  rw [happ]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [map_smul, show tabloidToAlg R V (ρ.asModuleEquiv.symm (polytabloid (R := R) Q.toTableau)) =
    youngElementE R Q.toTableau V from tabloidToAlg_polytabloid R V Q.toTableau,
    smul_eq_mul, Algebra.smul_def]

end Straightening

section Partition

variable (R : Type*) [CommRing R] {n : ℕ} {lam : n.Partition}

/-- Transported reversed Young symmetrizer `E_t` inside `R[S_n]` for a tableau `t` of shape
`YoungDiagram.ofPartition lam`. -/
noncomputable def partitionYoungSymmetrizerE (t : YoungTableau (YoungDiagram.ofPartition lam)) :
    R[Equiv.Perm (Fin n)] :=
  MonoidAlgebra.domCongr R R (finCongr (YoungDiagram.card_ofPartition lam)).permCongrHom
    (youngSymmetrizerE R t)

/-- Unfolding formula for `partitionYoungSymmetrizerE`. -/
theorem partitionYoungSymmetrizerE_def (t : YoungTableau (YoungDiagram.ofPartition lam)) :
    partitionYoungSymmetrizerE R t =
      MonoidAlgebra.domCongr R R (finCongr (YoungDiagram.card_ofPartition lam)).permCongrHom
        (youngSymmetrizerE R t) := (rfl)

/-- Transported bitableau element `E_{P, Q}` inside `R[S_n]`. -/
noncomputable def partitionYoungElementE (P Q : YoungTableau (YoungDiagram.ofPartition lam)) :
    R[Equiv.Perm (Fin n)] :=
  MonoidAlgebra.domCongr R R (finCongr (YoungDiagram.card_ofPartition lam)).permCongrHom
    (youngElementE R P Q)

/-- Unfolding formula for `partitionYoungElementE`. -/
theorem partitionYoungElementE_def (P Q : YoungTableau (YoungDiagram.ofPartition lam)) :
    partitionYoungElementE R P Q =
      MonoidAlgebra.domCongr R R (finCongr (YoungDiagram.card_ofPartition lam)).permCongrHom
        (youngElementE R P Q) := (rfl)

/-- Diagonal identity `partitionYoungElementE R T T = partitionYoungSymmetrizerE R T`. -/
@[simp]
theorem partitionYoungElementE_self (T : YoungTableau (YoungDiagram.ofPartition lam)) :
    partitionYoungElementE R T T = partitionYoungSymmetrizerE R T := by
  rw [partitionYoungElementE_def, partitionYoungSymmetrizerE_def, youngElementE_self]

/-- Left multiplication by `g ∈ S_n` relabels the first tableau of `partitionYoungElementE`. -/
@[simp]
theorem single_mul_partitionYoungElementE (g : Equiv.Perm (Fin n))
    (P Q : YoungTableau (YoungDiagram.ofPartition lam)) :
    MonoidAlgebra.single g (1 : R) * partitionYoungElementE R P Q =
      partitionYoungElementE R
        (relabel ((finCongr (YoungDiagram.card_ofPartition lam).symm).permCongrHom g) P) Q := by
  let e := (finCongr (YoungDiagram.card_ofPartition lam)).permCongrHom
  have hsingle : MonoidAlgebra.single g (1 : R) =
      MonoidAlgebra.domCongr R R e (MonoidAlgebra.single (e.symm g) (1 : R)) := by
    simp [MonoidAlgebra.domCongr_single]
  rw [partitionYoungElementE_def, partitionYoungElementE_def, hsingle, ← map_mul,
    single_mul_youngElementE]; rfl

private theorem domCongr_symm_eq_mapDomainRingHom {n : ℕ} {lam : n.Partition}
    (a : R[Equiv.Perm (Fin n)]) :
    (MonoidAlgebra.domCongr R R
        (finCongr (YoungDiagram.card_ofPartition lam)).permCongrHom).symm a =
      MonoidAlgebra.mapDomainRingHom R
        (finCongr (YoungDiagram.card_ofPartition lam).symm).permCongrHom.toMonoidHom a := by
  classical
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    simp [MonoidAlgebra.of_apply, MonoidAlgebra.domCongr_symm, MonoidAlgebra.domCongr_single,
      MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_single]
  | add a₁ a₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
  | smul r a ih =>
    rw [map_smul, ih, MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_smul]

/-- **Principal left ideal isomorphism for the partition-indexed Specht module**:
`spechtModule lam ≃ R[S_n] * partitionYoungSymmetrizerE R T` over any commutative ring `R`. -/
noncomputable def spechtModuleLeftIdealEquiv (T : YoungTableau (YoungDiagram.ofPartition lam)) :
    _root_.Representation.asModule (spechtModule (R := R) lam).ρ ≃ₗ[R[Equiv.Perm (Fin n)]]
      leftIdealGenerated R (partitionYoungSymmetrizerE R T) := by
  let Φ := MonoidAlgebra.domCongr R R (finCongr (YoungDiagram.card_ofPartition lam)).permCongrHom
  let ρ₀ := (spechtSubrepresentation (R := R) (YoungDiagram.ofPartition lam)).toRepresentation
  let ρ₁ : _root_.Representation R (Equiv.Perm (Fin n)) (spechtModule (R := R) lam).V :=
    (spechtModule (R := R) lam).ρ
  let e₀ := spechtLeftIdealEquiv R T
  let to₀ : _root_.Representation.asModule ρ₁ → _root_.Representation.asModule ρ₀ :=
    fun x ↦ ρ₀.asModuleEquiv.symm (ρ₁.asModuleEquiv x)
  let to₁ : _root_.Representation.asModule ρ₀ → _root_.Representation.asModule ρ₁ :=
    fun x ↦ ρ₁.asModuleEquiv.symm (ρ₀.asModuleEquiv x)
  refine
    { toFun := fun x ↦ ⟨Φ (e₀ (to₀ x)).1, by
          obtain ⟨a, ha⟩ := mem_leftIdealGenerated_iff.mp (e₀ (to₀ x)).2
          exact mem_leftIdealGenerated_iff.mpr
            ⟨Φ a, by rw [partitionYoungSymmetrizerE_def, ← map_mul, ha]⟩⟩
      invFun := fun y ↦ to₁ (e₀.symm ⟨Φ.symm y.1, by
          obtain ⟨a, ha⟩ := mem_leftIdealGenerated_iff.mp y.2
          have hsymm : Φ.symm (partitionYoungSymmetrizerE R T) = youngSymmetrizerE R T := by
            rw [partitionYoungSymmetrizerE_def, AlgEquiv.symm_apply_apply]
          exact mem_leftIdealGenerated_iff.mpr ⟨Φ.symm a, by rw [← hsymm, ← map_mul, ha]⟩⟩)
      map_add' := fun x₁ x₂ ↦ Subtype.ext <| by
        change Φ (e₀ (to₀ (x₁ + x₂))).1 = Φ (e₀ (to₀ x₁)).1 + Φ (e₀ (to₀ x₂)).1
        have hadd : to₀ (x₁ + x₂) = to₀ x₁ + to₀ x₂ := by dsimp only [to₀]; rw [map_add, map_add]
        rw [hadd, map_add, Submodule.coe_add, map_add]
      map_smul' := fun a x ↦ Subtype.ext <| by
        change Φ (e₀ (to₀ (a • x))).1 = a * Φ (e₀ (to₀ x)).1
        have hact : to₀ (a • x) = Φ.symm a • to₀ x := by
          apply ρ₀.asModuleEquiv.injective
          simp only [to₀, ρ₀.asModuleEquiv.apply_symm_apply,
            _root_.Representation.asModuleEquiv_map_smul]
          rw [domCongr_symm_eq_mapDomainRingHom]
          exact (congrArg (fun f ↦ f (ρ₁.asModuleEquiv x))
            (MonoidAlgebra.lift_mapDomain ρ₀
              (finCongr (YoungDiagram.card_ofPartition lam).symm).permCongrHom.toMonoidHom a)).symm
        rw [hact, map_smul]
        change Φ (Φ.symm a * (e₀ (to₀ x)).1) = a * Φ (e₀ (to₀ x)).1
        rw [map_mul, AlgEquiv.apply_symm_apply]
      left_inv := fun x ↦ by
        simp only [to₁, to₀, AlgEquiv.symm_apply_apply, Subtype.coe_eta,
          LinearEquiv.symm_apply_apply, ρ₀.asModuleEquiv.apply_symm_apply,
          ρ₁.asModuleEquiv.symm_apply_apply]
      right_inv := fun y ↦ Subtype.ext <| by
        simp only [to₀, to₁, ρ₁.asModuleEquiv.apply_symm_apply, ρ₀.asModuleEquiv.symm_apply_apply,
          LinearEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] }

/-- Coercing `spechtModuleLeftIdealEquiv R T x` to `R[S_n]` applies `domCongr` to
`spechtLeftIdealEquiv R T`. -/
theorem spechtModuleLeftIdealEquiv_apply_coe (T : YoungTableau (YoungDiagram.ofPartition lam))
    (x : _root_.Representation.asModule (spechtModule (R := R) lam).ρ) :
    (spechtModuleLeftIdealEquiv R T x : R[Equiv.Perm (Fin n)]) =
      MonoidAlgebra.domCongr R R (finCongr (YoungDiagram.card_ofPartition lam)).permCongrHom
        (spechtLeftIdealEquiv R T
          ((spechtSubrepresentation (R := R)
            (YoungDiagram.ofPartition lam)).toRepresentation.asModuleEquiv.symm
              (_root_.Representation.asModuleEquiv (spechtModule (R := R) lam).ρ x))) := (rfl)

/-- `spechtModuleLeftIdealEquiv R T` maps `e_P` to `partitionYoungElementE R P T`. -/
theorem spechtModuleLeftIdealEquiv_apply_polytabloid
    (T P : YoungTableau (YoungDiagram.ofPartition lam)) :
    (spechtModuleLeftIdealEquiv R T
        (⟨polytabloid (R := R) P, polytabloid_mem_spechtSubrepresentation P⟩ :
          spechtModule (R := R) lam) : R[Equiv.Perm (Fin n)]) =
      partitionYoungElementE R P T := by
  let ρ₁ : _root_.Representation R (Equiv.Perm (Fin n)) (spechtModule (R := R) lam).V :=
    (spechtModule (R := R) lam).ρ
  change (spechtModuleLeftIdealEquiv R T (ρ₁.asModuleEquiv.symm
    ⟨polytabloid (R := R) P, polytabloid_mem_spechtSubrepresentation P⟩)).1 = _
  rw [spechtModuleLeftIdealEquiv_apply_coe, partitionYoungElementE_def]
  exact congrArg _ (spechtLeftIdealEquiv_apply_polytabloid R T P)

/-- **Standard bitableau `R`-basis of the transported Specht left ideal
`R[S_n] * partitionYoungSymmetrizerE R T`** over any commutative ring `R`. -/
noncomputable def standardPartitionYoungElementEBasis
    (T : YoungTableau (YoungDiagram.ofPartition lam)) :
    Module.Basis (StandardYoungTableau (YoungDiagram.ofPartition lam)) R
      (leftIdealGenerated R (partitionYoungSymmetrizerE R T)) :=
  (spechtModuleStandardBasisRing R lam).map
    ((_root_.Representation.asModuleEquiv (spechtModule (R := R) lam).ρ).symm.trans
      ((spechtModuleLeftIdealEquiv R T).restrictScalars R))

/-- The `P`-th basis element of `standardPartitionYoungElementEBasis R T` is
`partitionYoungElementE R P.toTableau T`. -/
@[simp]
theorem standardPartitionYoungElementEBasis_apply
    (T : YoungTableau (YoungDiagram.ofPartition lam))
    (P : StandardYoungTableau (YoungDiagram.ofPartition lam)) :
    (standardPartitionYoungElementEBasis R T P : R[Equiv.Perm (Fin n)]) =
      partitionYoungElementE R P.toTableau T := by
  change (spechtModuleLeftIdealEquiv R T
    ((_root_.Representation.asModuleEquiv (spechtModule (R := R) lam).ρ).symm
      (spechtModuleStandardBasisRing R lam P))).1 = _
  rw [spechtModuleLeftIdealEquiv_apply_coe,
    (_root_.Representation.asModuleEquiv (spechtModule (R := R) lam).ρ).apply_symm_apply,
    spechtLeftIdealEquiv_apply_coe,
    (spechtSubrepresentation (R := R)
      (YoungDiagram.ofPartition lam)).toRepresentation.asModuleEquiv.apply_symm_apply,
    partitionYoungElementE_def]
  have hcoe : (spechtModuleStandardBasisRing R lam P :
      (permutationModule (R := R) (shapePartition (YoungDiagram.ofPartition lam))).V) =
      polytabloid (R := R) P.toTableau := coe_spechtModuleStandardBasisRing R lam P
  rw [hcoe]; exact congrArg _ (tabloidToAlg_polytabloid R T P.toTableau)

end Partition

/-- **Straightening transfer to `partitionYoungElementE` in `R[S_n]`**: any expansion of
`a · e_U` in `spechtModule (R := R) lam` in terms of standard polytabloids yields the same
expansion for `a * partitionYoungElementE R U V` in `R[S_n]`. -/
theorem mul_partitionYoungElementE_eq_sum_of_polytabloid {R : Type*} [CommRing R] {n : ℕ}
    {lam : n.Partition} (U V : YoungTableau (YoungDiagram.ofPartition lam))
    (a : R[Equiv.Perm (Fin n)]) (α : StandardYoungTableau (YoungDiagram.ofPartition lam) → R)
    (h : _root_.Representation.asAlgebraHom (spechtModule (R := R) lam).ρ a
        (⟨polytabloid (R := R) U, polytabloid_mem_spechtSubrepresentation U⟩ :
          spechtModule (R := R) lam) =
      ∑ Q : StandardYoungTableau (YoungDiagram.ofPartition lam),
        α Q • (⟨polytabloid (R := R) Q.toTableau,
          polytabloid_mem_spechtSubrepresentation Q.toTableau⟩ :
            spechtModule (R := R) lam)) :
    a * partitionYoungElementE R U V =
      ∑ Q : StandardYoungTableau (YoungDiagram.ofPartition lam),
        α Q • partitionYoungElementE R Q.toTableau V := by
  let ρ : _root_.Representation R (Equiv.Perm (Fin n)) (spechtModule (R := R) lam).V :=
    (spechtModule (R := R) lam).ρ
  have happ := congrArg (fun x ↦ (spechtModuleLeftIdealEquiv R V x).1)
    (asAlgebraHom_eq_sum_asModule ρ a _ _ α h)
  have hpol (P : YoungTableau (YoungDiagram.ofPartition lam)) :
      (spechtModuleLeftIdealEquiv R V (ρ.asModuleEquiv.symm
        ⟨polytabloid (R := R) P, polytabloid_mem_spechtSubrepresentation P⟩)).1 =
      partitionYoungElementE R P V := spechtModuleLeftIdealEquiv_apply_polytabloid R V P
  rw [map_smul, Submodule.coe_smul_of_tower, smul_eq_mul, map_sum, Submodule.coe_sum, hpol] at happ
  rw [happ]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [map_smul, Submodule.coe_smul_of_tower, hpol, smul_eq_mul, Algebra.smul_def]

end RepresentationTheory.SymmetricGroup
