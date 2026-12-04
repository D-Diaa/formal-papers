module

public import PaperLib.LinearAlgebra.CliffordAlgebra.PureSpinor
public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Principal
public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.DoubleCover
public import TauCeti.RepresentationTheory.Spin.Polarization.Hyperbolic

import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates

/-!
# Pfaffian Spinor Charts, Hyperbolic Cayley Transforms, and Infinitesimal Chart Actions

Coordinate theory of the big-cell spinor chart on a split hyperbolic `2h`-dimensional space:
matrix-to-bivector correspondence and characteristic-free Pfaffian coordinates of `bivectorExp`,
split hyperbolic graph subspaces and `bivectorGraph`, hyperbolic Lie algebra `so(2h, Q)` and
Cayley transform into `SO(2h, Q)`, fractional-linear chart action, projective `Spin` equivariance,
and infinitesimal chart differential along the Cayley curve.
-/

@[expose] public section

open CliffordAlgebra
open scoped Matrix

/-! ### 1. Matrix-to-Bivector Map and Exact Pfaffian Coordinates of `bivectorExp` -/

namespace ExteriorAlgebra

section MatrixBivector

variable {K W : Type*} [CommRing K] [AddCommGroup W] [Module K W] {h : ℕ}

private lemma finsupp_finset_sum_apply {ι α R : Type*} [AddCommMonoid R]
    (s : Finset ι) (f : ι → α →₀ R) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.cons_induction with | empty => simp | cons _ _ _ _ => simp_all

/-- The bivector `∑_{i < j} U i j • (b i ∧ b j)` in `⋀[K]^2 W`. -/
noncomputable def matrixBivector (b : Module.Basis (Fin h) K W) (U : Matrix (Fin h) (Fin h) K) :
    ⋀[K]^2 W :=
  ∑ p : Matrix.StrictUpperIdx h,
    U p.1.1 p.1.2 • _root_.exteriorPower.ιMulti K 2 ![b p.1.1, b p.1.2]

/-- Definitional unfolding of `ExteriorAlgebra.matrixBivector`. -/
theorem matrixBivector_def (b : Module.Basis (Fin h) K W) (U : Matrix (Fin h) (Fin h) K) :
    matrixBivector b U = ∑ p : Matrix.StrictUpperIdx h,
      U p.1.1 p.1.2 • _root_.exteriorPower.ιMulti K 2 ![b p.1.1, b p.1.2] := rfl

@[simp, grind =] theorem matrixBivector_zero (b : Module.Basis (Fin h) K W) :
    matrixBivector b (0 : Matrix (Fin h) (Fin h) K) = 0 := by simp [matrixBivector_def]

@[simp, grind =] theorem matrixBivector_add (b : Module.Basis (Fin h) K W)
    (U V : Matrix (Fin h) (Fin h) K) :
    matrixBivector b (U + V) = matrixBivector b U + matrixBivector b V := by
  simp [matrixBivector_def, add_smul, Finset.sum_add_distrib]

@[simp, grind =] theorem matrixBivector_smul (b : Module.Basis (Fin h) K W) (c : K)
    (U : Matrix (Fin h) (Fin h) K) : matrixBivector b (c • U) = c • matrixBivector b U := by
  simp [matrixBivector_def, mul_smul, Finset.smul_sum]

@[simp, grind =] theorem matrixBivector_neg (b : Module.Basis (Fin h) K W)
    (U : Matrix (Fin h) (Fin h) K) : matrixBivector b (-U) = -matrixBivector b U := by
  rw [matrixBivector_def, matrixBivector_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.neg_apply, neg_smul]

/-- Coercion of `ExteriorAlgebra.matrixBivector b U` into `ExteriorAlgebra K W`. -/
theorem coe_matrixBivector (b : Module.Basis (Fin h) K W) (U : Matrix (Fin h) (Fin h) K) :
    (matrixBivector b U : ExteriorAlgebra K W) = ∑ p : Matrix.StrictUpperIdx h,
      U p.1.1 p.1.2 • (ExteriorAlgebra.ι K (b p.1.1) * ExteriorAlgebra.ι K (b p.1.2)) := by
  simp only [matrixBivector_def, Submodule.coe_sum, Submodule.coe_smul_of_tower]
  refine Finset.sum_congr rfl fun p _ ↦ congrArg (U p.1.1 p.1.2 • ·) ?_
  change ExteriorAlgebra.ιMulti K 2 ![b p.1.1, b p.1.2] = _
  simp [ExteriorAlgebra.ιMulti_succ_apply, Matrix.vecTail]

/-- `matrixBivector b U` depends only on the strictly upper-triangular entries of `U`. -/
theorem matrixBivector_ofStrictUpper_strictUpperOfMatrix (b : Module.Basis (Fin h) K W)
    (U : Matrix (Fin h) (Fin h) K) :
    matrixBivector b (Matrix.ofStrictUpper (Matrix.strictUpperOfMatrix U)) = matrixBivector b U :=
  Finset.sum_congr rfl fun p _ ↦ by
    rw [Matrix.ofStrictUpper_apply_of_lt _ p, Matrix.strictUpperOfMatrix_apply]

/-- For `i < j`, the `{i, j}`-coordinate of `matrixBivector b U` is `U i j`. -/
@[simp, grind =] theorem repr_matrixBivector_pair (b : Module.Basis (Fin h) K W)
    (U : Matrix (Fin h) (Fin h) K) {i j : Fin h} (hij : i < j) :
    b.ExteriorAlgebra.repr (matrixBivector b U : ExteriorAlgebra K W) {i, j} = U i j := by
  rw [coe_matrixBivector, map_sum, finsupp_finset_sum_apply,
    Finset.sum_eq_single (⟨(i, j), hij⟩ : Matrix.StrictUpperIdx h)]
  · rw [← TauCeti.ExteriorAlgebra.basis_pair b hij, map_smul, Module.Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same]
  · intro p _ hp
    rw [← TauCeti.ExteriorAlgebra.basis_pair b p.2, map_smul, Module.Basis.repr_self,
      Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_of_ne]
    intro heq
    have h1 : p.1.1 ∈ ({i, j} : Finset (Fin h)) := heq ▸ Finset.mem_insert_self _ _
    have h2 : p.1.2 ∈ ({i, j} : Finset (Fin h)) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact (h1.trans h2.symm ▸ p.2).false
    · exact hp (Subtype.ext (Prod.ext h1 h2))
    · exact absurd (h1 ▸ h2 ▸ p.2) (not_lt.mpr hij.le)
    · exact (h1.trans h2.symm ▸ p.2).false
  · simp

private def strictUpperEquivPowersetTwo (h : ℕ) :
    Matrix.StrictUpperIdx h ≃ Set.powersetCard (Fin h) 2 where
  toFun p := ⟨{p.1.1, p.1.2}, Set.powersetCard.mem_iff.mpr (Finset.card_pair p.2.ne)⟩
  invFun s :=
    let e := s.1.orderEmbOfFin (Set.powersetCard.mem_iff.mp s.2)
    ⟨(e 0, e 1), e.strictMono (by decide)⟩
  left_inv p := Subtype.ext <| by
    have heq := Finset.orderEmbOfFin_unique (Finset.card_pair p.2.ne) (f := ![p.1.1, p.1.2])
      (fun k ↦ by fin_cases k <;> simp)
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all [p.2])
    exact Prod.ext (by simpa using (congrFun heq 0).symm) (by simpa using (congrFun heq 1).symm)
  right_inv s := Subtype.ext <| by
    set e := s.1.orderEmbOfFin (Set.powersetCard.mem_iff.mp s.2)
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨by rintro (rfl | rfl) <;> exact Finset.orderEmbOfFin_mem s.1 _ _, fun hx ↦ ?_⟩
    obtain ⟨k, rfl⟩ : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hx
    fin_cases k; · exact Or.inl rfl
    · exact Or.inr rfl

/-- **Linear isomorphism `alternatingSubmodule (Fin h) K ≃ₗ[K] ⋀[K]^2 W`** induced by `b`. -/
noncomputable def matrixBivectorLinearEquiv (b : Module.Basis (Fin h) K W) :
    Matrix.alternatingSubmodule (Fin h) K ≃ₗ[K] ⋀[K]^2 W where
  toFun U := matrixBivector b U.1
  map_add' U V := matrixBivector_add b U.1 V.1
  map_smul' c U := matrixBivector_smul b c U.1
  invFun β := Matrix.strictUpperLinearEquivAlternating (Fin h) K
    fun p ↦ b.ExteriorAlgebra.repr (β : ExteriorAlgebra K W) {p.1.1, p.1.2}
  left_inv U := Subtype.ext <| by
    rw [Matrix.strictUpperLinearEquivAlternating_apply]
    have hfun : (fun p : Matrix.StrictUpperIdx h ↦
        b.ExteriorAlgebra.repr (matrixBivector b U.1 : ExteriorAlgebra K W) {p.1.1, p.1.2}) =
        Matrix.strictUpperOfMatrix U.1 := funext fun p ↦ repr_matrixBivector_pair b U.1 p.2
    rw [hfun, Matrix.ofStrictUpper_strictUpperOfMatrix U.2]
  right_inv β := Subtype.ext <| by
    rw [coe_matrixBivector]; conv_rhs => rw [← (b.exteriorPower 2).sum_repr β, Submodule.coe_sum]
    refine Fintype.sum_equiv (strictUpperEquivPowersetTwo h) _ _ fun p ↦ ?_
    have hbasis : ((b.exteriorPower 2 (strictUpperEquivPowersetTwo h p) : ⋀[K]^2 W) :
        ExteriorAlgebra K W) = b.ExteriorAlgebra {p.1.1, p.1.2} :=
      (ExteriorAlgebra.basis_eq_coe_basis b (strictUpperEquivPowersetTwo h p)).symm
    rw [Matrix.strictUpperLinearEquivAlternating_apply, Matrix.ofStrictUpper_apply_of_lt _ p,
      Submodule.coe_smul_of_tower, ← TauCeti.ExteriorAlgebra.basis_pair b p.2, hbasis]
    congr 1; conv_lhs => rw [← (b.exteriorPower 2).sum_repr β, Submodule.coe_sum]
    rw [map_sum, finsupp_finset_sum_apply, Finset.sum_eq_single (strictUpperEquivPowersetTwo h p)]
    · rw [Submodule.coe_smul_of_tower, hbasis, map_smul, Module.Basis.repr_self,
        Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same]
    · intro s _ hs
      have hne : (s : Finset (Fin h)) ≠ {p.1.1, p.1.2} := fun heq ↦ hs (Subtype.ext heq)
      rw [Submodule.coe_smul_of_tower, ← ExteriorAlgebra.basis_eq_coe_basis b s, map_smul,
        Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_eq_of_ne hne.symm]
    · simp

@[simp, grind =] theorem matrixBivectorLinearEquiv_apply (b : Module.Basis (Fin h) K W)
    (U : Matrix.alternatingSubmodule (Fin h) K) :
    matrixBivectorLinearEquiv b U = matrixBivector b U.1 := rfl

@[simp, grind =] theorem matrixBivectorLinearEquiv_symm_apply (b : Module.Basis (Fin h) K W)
    (β : ⋀[K]^2 W) : ((matrixBivectorLinearEquiv b).symm β : Matrix (Fin h) (Fin h) K) =
      Matrix.ofStrictUpper fun p : Matrix.StrictUpperIdx h ↦
        b.ExteriorAlgebra.repr (β : ExteriorAlgebra K W) {p.1.1, p.1.2} := rfl

/-- Contracting `matrixBivector b U` by `b.coord k` for alternating `U` yields
`∑ j, U k j • ι (b j)`. -/
theorem contractLeft_coord_matrixBivector (b : Module.Basis (Fin h) K W)
    {U : Matrix (Fin h) (Fin h) K} (hU : U.IsAlternating) (k : Fin h) :
    contractLeft (Q := (0 : QuadraticForm K W)) (b.coord k)
        (matrixBivector b U : ExteriorAlgebra K W) =
      ∑ j : Fin h, U k j • ExteriorAlgebra.ι K (b j) := by
  have hsum_split : (matrixBivector b U : ExteriorAlgebra K W) =
      ∑ i : Fin h, ∑ j ∈ Finset.univ.filter (i < ·),
        U i j • (ExteriorAlgebra.ι K (b i) * ExteriorAlgebra.ι K (b j)) := by
    rw [coe_matrixBivector]
    have hsig := Finset.sum_sigma' (Finset.univ : Finset (Fin h))
      (fun i : Fin h ↦ Finset.univ.filter (i < ·))
      (fun i j ↦ U i j • (ExteriorAlgebra.ι K (b i) * ExteriorAlgebra.ι K (b j)))
    rw [hsig]
    exact Finset.sum_nbij (fun p ↦ ⟨p.1.1, p.1.2⟩) (fun p _ ↦ by simp [p.2])
      (fun _ _ _ _ h ↦ Subtype.ext (Prod.ext (congrArg Sigma.fst h)
        (by simpa using congrArg Sigma.snd h)))
      (fun x hx ↦ ⟨⟨(x.1, x.2), (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2⟩,
        Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hpair (i j : Fin h) :
      contractLeft (Q := (0 : QuadraticForm K W)) (b.coord k)
          (ExteriorAlgebra.ι K (b i) * ExteriorAlgebra.ι K (b j)) =
        (if i = k then (1 : K) else 0) • ExteriorAlgebra.ι K (b j) -
          (if j = k then (1 : K) else 0) • ExteriorAlgebra.ι K (b i) := by
    change contractLeft (Q := 0) (b.coord k)
      (CliffordAlgebra.ι 0 (b i) * CliffordAlgebra.ι 0 (b j)) = _
    rw [contractLeft_ι_mul, contractLeft_ι, ← Algebra.commutes, ← Algebra.smul_def]
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
  rw [hsum_split, map_sum]
  simp_rw [map_sum, map_smul, hpair, smul_sub, smul_smul, Finset.sum_sub_distrib]
  have hs1 : (∑ i : Fin h, ∑ j ∈ Finset.univ.filter (i < ·),
      (U i j * if i = k then 1 else 0) • ExteriorAlgebra.ι K (b j)) =
      ∑ j ∈ Finset.univ.filter (k < ·), U k j • ExteriorAlgebra.ι K (b j) := by
    rw [Finset.sum_eq_single k]; · simp
    · intro i _ hik; simp [hik]
    · simp
  have hs2 : (∑ i : Fin h, ∑ j ∈ Finset.univ.filter (i < ·),
      (U i j * if j = k then 1 else 0) • ExteriorAlgebra.ι K (b i)) =
      ∑ i ∈ Finset.univ.filter (· < k), U i k • ExteriorAlgebra.ι K (b i) := by
    have hinner (i : Fin h) : (∑ j ∈ Finset.univ.filter (i < ·),
        (U i j * if j = k then 1 else 0) • ExteriorAlgebra.ι K (b i)) =
        if i < k then U i k • ExteriorAlgebra.ι K (b i) else 0 := by
      by_cases hik : i < k
      · rw [ite_eq_left hik, Finset.sum_eq_single k]; · simp
        · intro j _ hjk; simp [hjk]
        · intro hk; simp [hik] at hk
      · rw [ite_eq_right hik]
        exact Finset.sum_eq_zero fun j hj ↦ by
          have hjk : j ≠ k := fun h ↦ hik (h ▸ (Finset.mem_filter.mp hj).2); simp [hjk]
    simp_rw [hinner, Finset.sum_filter]
  rw [hs1, hs2]
  have hpart : (Finset.univ : Finset (Fin h)) =
      Finset.univ.filter (k < ·) ∪ insert k (Finset.univ.filter (· < k)) := by
    ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
      true_and, true_iff]; omega
  have hdisj : Disjoint (Finset.univ.filter (k < ·)) (insert k (Finset.univ.filter (· < k))) :=
    Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at h1 h2; omega
  conv_rhs => rw [hpart, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
  rw [hU.diag_eq_zero k, zero_smul, zero_add]
  have hneg : ∑ i ∈ Finset.univ.filter (· < k), U i k • ExteriorAlgebra.ι K (b i) =
      -∑ i ∈ Finset.univ.filter (· < k), U k i • ExteriorAlgebra.ι K (b i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hU.apply_symm k i, neg_smul]
  rw [hneg, sub_neg_eq_add]

private lemma repr_eq_zero_of_mem_evenOdd_zero_of_not_even (b : Module.Basis (Fin h) K W)
    {ψ : ExteriorAlgebra K W} (hψ : ψ ∈ evenOdd (0 : QuadraticForm K W) 0)
    {s : Finset (Fin h)} (hs : ¬ Even s.card) : b.ExteriorAlgebra.repr ψ s = 0 := by
  let ψEven := ∑ t ∈ Finset.univ.filter (fun t : Finset (Fin h) ↦ Even t.card),
    b.ExteriorAlgebra.repr ψ t • b.ExteriorAlgebra t
  let ψOdd := ∑ t ∈ Finset.univ.filter (fun t : Finset (Fin h) ↦ ¬ Even t.card),
    b.ExteriorAlgebra.repr ψ t • b.ExteriorAlgebra t
  have hsum : ψ = ψEven + ψOdd := by
    conv_lhs => rw [← b.ExteriorAlgebra.sum_repr ψ]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  have hEven : ψEven ∈ evenOdd (0 : QuadraticForm K W) 0 := Submodule.sum_mem _ fun t ht ↦
    Submodule.smul_mem _ _ <| by simpa [ite_eq_left (Finset.mem_filter.mp ht).2] using
      TauCeti.SpinPolarizationData.basis_mem_evenOdd_parity b t
  have hOdd : ψOdd ∈ evenOdd (0 : QuadraticForm K W) 1 := Submodule.sum_mem _ fun t ht ↦
    Submodule.smul_mem _ _ <| by simpa [ite_eq_right (Finset.mem_filter.mp ht).2] using
      TauCeti.SpinPolarizationData.basis_mem_evenOdd_parity b t
  have hOdd0 : ψOdd = 0 := by
    have hmem : ψOdd ∈ evenOdd (0 : QuadraticForm K W) 0 ⊓ evenOdd (0 : QuadraticForm K W) 1 :=
      ⟨by simpa [eq_sub_of_add_eq' hsum.symm] using sub_mem hψ hEven, hOdd⟩
    rwa [(CliffordAlgebra.evenOdd_isCompl (0 : QuadraticForm K W)).disjoint.eq_bot,
      Submodule.mem_bot] at hmem
  have hrepr : b.ExteriorAlgebra.repr ψOdd s = b.ExteriorAlgebra.repr ψ s := by
    simp only [ψOdd, map_sum, finsupp_finset_sum_apply, map_smul, Module.Basis.repr_self,
      Finsupp.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single s]; · simp
    · intro t _ hts; rw [Finsupp.single_eq_of_ne hts.symm, mul_zero]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩) hnot
  rw [← hrepr, hOdd0, map_zero, Finsupp.zero_apply]

private lemma repr_bivectorExp_matrixBivector_card_even [Module.Free K W] [Module.Finite K W]
    (b : Module.Basis (Fin h) K W) {U : Matrix (Fin h) (Fin h) K} (hU : U.IsAlternating) :
    ∀ {m : ℕ} (s : Finset (Fin h)) (hs : s.card = 2 * m),
      b.ExteriorAlgebra.repr (bivectorExp (matrixBivector b U)) s =
        Matrix.principalSubPfaffian U ⟨s, ⟨m, by omega⟩⟩
  | 0, s, hs => by
    obtain rfl : s = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [b.exteriorAlgebra_repr_empty, algebraMapInv_bivectorExp]
    exact (Matrix.principalSubPfaffian_empty U).symm
  | m + 1, s, hs => by
    set ψ := bivectorExp (matrixBivector b U)
    let e : Fin (2 * (m + 1)) ↪o Fin h := s.orderEmbOfFin hs
    let i₀ : Fin h := e 0; let s' : Finset (Fin h) := s.erase i₀
    have hi₀_mem : i₀ ∈ s := Finset.orderEmbOfFin_mem s hs 0
    have hsign0 : TauCeti.ExteriorAlgebra.basisEraseSign i₀ s = 1 := by
      rw [TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
      have hfilt : s.filter (fun j ↦ j < i₀) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j hj ↦ not_lt.mpr <| by
          obtain ⟨r, rfl⟩ : j ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hj
          exact e.monotone (Fin.zero_le r)
      rw [hfilt, Finset.card_empty, pow_zero]
    have hlhs : b.ExteriorAlgebra.repr (contractLeft (Q := 0) (b.coord i₀) ψ) s' =
        b.ExteriorAlgebra.repr ψ s := by
      have h := congrFun (b.exteriorContraction_equivFun i₀ ψ) s'
      rw [Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
        Module.Basis.exteriorContraction_apply, ite_eq_right (Finset.notMem_erase i₀ s),
        Finset.insert_erase hi₀_mem, hsign0, one_smul] at h
      exact h.symm
    have hrhs : b.ExteriorAlgebra.repr (contractLeft (Q := 0) (b.coord i₀) ψ) s' =
        ∑ j ∈ s', U i₀ j * (TauCeti.ExteriorAlgebra.basisEraseSign j s' •
          b.ExteriorAlgebra.repr ψ (s'.erase j)) := by
      rw [contractLeft_bivectorExp, contractLeft_coord_matrixBivector b hU i₀, Finset.sum_mul,
        map_sum, finsupp_finset_sum_apply]
      have hterm (j : Fin h) : b.ExteriorAlgebra.repr (U i₀ j • ExteriorAlgebra.ι K (b j) * ψ) s' =
          if j ∈ s' then U i₀ j * (TauCeti.ExteriorAlgebra.basisEraseSign j s' •
            b.ExteriorAlgebra.repr ψ (s'.erase j)) else 0 := by
        rw [smul_mul_assoc, map_smul, Finsupp.smul_apply, smul_eq_mul]
        have h := congrFun (b.exteriorCreation_equivFun j ψ) s'
        simp only [Module.Basis.equivFun_apply, Module.Basis.exteriorCreation_apply] at h
        rw [← h]; by_cases hj : j ∈ s'
        · rw [ite_eq_left hj, ite_eq_left hj]
        · rw [ite_eq_right hj, ite_eq_right hj, mul_zero]
      trans ∑ j : Fin h, if j ∈ s' then U i₀ j * (TauCeti.ExteriorAlgebra.basisEraseSign j s' •
          b.ExteriorAlgebra.repr ψ (s'.erase j)) else 0
      · exact Finset.sum_congr rfl fun j _ ↦ hterm j
      · rw [← Finset.sum_filter]; exact Finset.sum_congr (by ext j; simp) fun _ _ ↦ rfl
    have hs'_img : s' = Finset.image (fun k : Fin (2 * m + 1) ↦ e k.succ) Finset.univ := by
      ext x; simp only [s', Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and]
      refine ⟨?_, fun ⟨k, hk⟩ ↦
        ⟨fun heq ↦ Fin.succ_ne_zero k (e.injective (hk.trans heq)),
         hk ▸ Finset.orderEmbOfFin_mem s hs k.succ⟩⟩
      rintro ⟨hne, hxs⟩
      obtain ⟨r, rfl⟩ : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hxs
      cases r using Fin.cases with | zero => exact absurd rfl hne | succ k => exact ⟨k, rfl⟩
    rw [← hlhs, hrhs, Matrix.principalSubPfaffian_eq_of_strictMono U _ e.strictMono
      (fun r ↦ Finset.orderEmbOfFin_mem s hs r) hs, Matrix.pfaffian_succ]
    refine (Finset.sum_nbij (fun k : Fin (2 * m + 1) ↦ e k.succ)
      (fun k _ ↦ hs'_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
      (fun _ _ _ _ h ↦ Fin.succ_injective _ (e.injective h))
      (fun x hx ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hs'_img ▸ hx); exact ⟨k, Finset.mem_univ k, rfl⟩)
      fun k _ ↦ ?_).symm
    have hk_mem : e k.succ ∈ s' := hs'_img ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have hcard_er : (s'.erase (e k.succ)).card = 2 * m := by
      rw [Finset.card_erase_of_mem hk_mem, Finset.card_erase_of_mem hi₀_mem, hs]; omega
    have hcard_lt : (s'.filter (fun j ↦ j < e k.succ)).card = (k : ℕ) := by
      have himg : Finset.image (fun r : Fin (2 * m + 1) ↦ e r.succ) (Finset.Iio k) =
          s'.filter (fun j ↦ j < e k.succ) := by
        ext x; simp only [Finset.mem_image, Finset.mem_Iio, Finset.mem_filter, hs'_img,
          Finset.mem_univ, true_and]
        exact ⟨fun ⟨r, hr, hrx⟩ ↦ ⟨⟨r, hrx⟩, hrx ▸ e.strictMono (Fin.succ_lt_succ_iff.mpr hr)⟩,
          fun ⟨⟨r, hrx⟩, hxlt⟩ ↦ ⟨r, Fin.succ_lt_succ_iff.mp (e.lt_iff_lt.mp (hrx ▸ hxlt)), hrx⟩⟩
      rw [← Fin.card_Iio k, ← himg, Finset.card_image_of_injective (Finset.Iio k)
        (fun _ _ h ↦ Fin.succ_injective _ (e.injective h))]
    have hrec := repr_bivectorExp_matrixBivector_card_even b hU (s'.erase (e k.succ)) hcard_er
    have hsub : Matrix.principalSubPfaffian U ⟨s'.erase (e k.succ), ⟨m, by omega⟩⟩ =
        ((U.submatrix e e).submatrix
          (Fin.succ ∘ k.succAbove) (Fin.succ ∘ k.succAbove)).pfaffian := by
      have hg_mono : StrictMono (e ∘ Fin.succ ∘ k.succAbove) :=
        fun _ _ hab ↦ e.strictMono (Fin.succ_lt_succ_iff.mpr (Fin.strictMono_succAbove k hab))
      have hg_mem : ∀ r : Fin (2 * m), (e ∘ Fin.succ ∘ k.succAbove) r ∈ s'.erase (e k.succ) :=
        fun r ↦ by
          rw [Finset.mem_erase, Finset.mem_erase]
          exact ⟨fun heq ↦ Fin.succAbove_ne k r (Fin.succ_injective _ (e.injective heq)),
            fun heq ↦ Fin.succ_ne_zero _ (e.injective heq), Finset.orderEmbOfFin_mem s hs _⟩
      rw [Matrix.principalSubPfaffian_eq_of_strictMono U _ hg_mono hg_mem hcard_er]; rfl
    rw [hrec, hsub, TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt, hcard_lt,
      Units.smul_def, zsmul_eq_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_pow, Int.cast_neg, Int.cast_one]
    simp only [Matrix.submatrix_apply]; change _ = U (e 0) (e k.succ) * _; ring

/-- **Characteristic-free Pfaffian coordinate formula for `ExteriorAlgebra.bivectorExp`**:
the `s`-coordinate of `bivectorExp (matrixBivector b U)` equals `principalSubPfaffian U ⟨s, hs⟩`
if `Even s.card` and `0` otherwise. -/
theorem repr_bivectorExp_matrixBivector [Module.Free K W] [Module.Finite K W]
    (b : Module.Basis (Fin h) K W) (U : Matrix (Fin h) (Fin h) K) (s : Finset (Fin h)) :
    b.ExteriorAlgebra.repr (bivectorExp (matrixBivector b U)) s =
      if hs : Even s.card then Matrix.principalSubPfaffian U ⟨s, hs⟩ else 0 := by
  rw [← matrixBivector_ofStrictUpper_strictUpperOfMatrix b U]
  split_ifs with hs
  · obtain ⟨m, hm⟩ := hs
    rw [repr_bivectorExp_matrixBivector_card_even (m := m) b
      (Matrix.isAlternating_ofStrictUpper _) s (by omega)]
    exact Matrix.principalSubPfaffian_ofStrictUpper_strictUpperOfMatrix U ⟨s, ⟨m, hm⟩⟩
  · exact repr_eq_zero_of_mem_evenOdd_zero_of_not_even b (bivectorExp_mem_evenOdd_zero _) hs

/-- Evaluation of `ExteriorAlgebra.repr_bivectorExp_matrixBivector` on `S : Matrix.EvenFinset h`. -/
@[simp, grind =] theorem repr_bivectorExp_matrixBivector_even [Module.Free K W] [Module.Finite K W]
    (b : Module.Basis (Fin h) K W) (U : Matrix (Fin h) (Fin h) K) (S : Matrix.EvenFinset h) :
    b.ExteriorAlgebra.repr (bivectorExp (matrixBivector b U)) S.1 =
      Matrix.principalSubPfaffian U S := by
  rw [repr_bivectorExp_matrixBivector, dite_eq_left S.2]

/-- Injectivity of the Pfaffian spinor chart on `Matrix.alternatingSubmodule (Fin h) K`. -/
theorem bivectorExp_matrixBivector_injective [Module.Free K W] [Module.Finite K W]
    (b : Module.Basis (Fin h) K W) :
    Function.Injective fun U : Matrix.alternatingSubmodule (Fin h) K ↦
      bivectorExp (matrixBivector b U.1) := fun _ _ hUV ↦
  (matrixBivectorLinearEquiv b).injective (bivectorExp_inj.mp hUV)

end MatrixBivector

end ExteriorAlgebra

/-! ### 2. Split Hyperbolic `2h`-Space, Graph Subspaces, and `bivectorGraph` -/

namespace Matrix

section HyperbolicSpace

variable (K : Type*) [CommRing K] (h : ℕ)

/-- Canonical `K`-linear equivalence
`(Fin h ⊕ Fin h → K) ≃ₗ[K] Dual K (Fin h → K) × (Fin h → K)`. -/
def hyperbolicCoordEquiv :
    (Fin h ⊕ Fin h → K) ≃ₗ[K] (Module.Dual K (Fin h → K) × (Fin h → K)) where
  toFun v :=
    ({ toFun := fun m ↦ ∑ i : Fin h, v (Sum.inl i) * m i
       map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
       map_smul' := fun _ _ ↦ by
         simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
         exact Finset.sum_congr rfl fun _ _ ↦ by ring }, fun i ↦ v (Sum.inr i))
  map_add' _ _ := Prod.ext (LinearMap.ext fun _ ↦ by simp [add_mul, Finset.sum_add_distrib]) rfl
  map_smul' _ _ := Prod.ext (LinearMap.ext fun _ ↦ by simp [Finset.mul_sum, mul_assoc]) rfl
  invFun p := Sum.elim (fun i ↦ p.1 (Pi.single i 1)) p.2
  left_inv v := by
    ext x; cases x with
    | inl i =>
      simp only [Sum.elim_inl, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single i]; · simp
      · intro j _ hji; simp [Pi.single_eq_of_ne hji]
      · simp
    | inr i => rfl
  right_inv p := Prod.ext (LinearMap.ext fun x ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl]
    conv_rhs => rw [← (Pi.basisFun K (Fin h)).sum_repr x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, Pi.basisFun_repr, Pi.basisFun_apply, smul_eq_mul, mul_comm]) rfl

@[simp, grind =] theorem hyperbolicCoordEquiv_apply_fst (v : Fin h ⊕ Fin h → K) (m : Fin h → K) :
    (hyperbolicCoordEquiv K h v).1 m = ∑ i : Fin h, v (Sum.inl i) * m i := rfl

@[simp, grind =] theorem hyperbolicCoordEquiv_apply_snd (v : Fin h ⊕ Fin h → K) :
    (hyperbolicCoordEquiv K h v).2 = fun i ↦ v (Sum.inr i) := rfl

@[simp, grind =] theorem hyperbolicCoordEquiv_symm_apply_inl
    (p : Module.Dual K (Fin h → K) × (Fin h → K)) (i : Fin h) :
    (hyperbolicCoordEquiv K h).symm p (Sum.inl i) = p.1 (Pi.single i 1) := rfl

@[simp, grind =] theorem hyperbolicCoordEquiv_symm_apply_inr
    (p : Module.Dual K (Fin h → K) × (Fin h → K)) (i : Fin h) :
    (hyperbolicCoordEquiv K h).symm p (Sum.inr i) = p.2 i := rfl

/-- The split hyperbolic quadratic form `v ↦ ∑ i, v (Sum.inl i) * v (Sum.inr i)`. -/
def hyperbolicQuadraticForm : QuadraticForm K (Fin h ⊕ Fin h → K) :=
  (QuadraticForm.dualProd K (Fin h → K)).comp (hyperbolicCoordEquiv K h).toLinearMap

/-- Definitional unfolding of `Matrix.hyperbolicQuadraticForm`. -/
theorem hyperbolicQuadraticForm_def : hyperbolicQuadraticForm K h =
    (QuadraticForm.dualProd K (Fin h → K)).comp (hyperbolicCoordEquiv K h).toLinearMap := rfl

@[simp, grind =] theorem hyperbolicQuadraticForm_apply (v : Fin h ⊕ Fin h → K) :
    hyperbolicQuadraticForm K h v = ∑ i : Fin h, v (Sum.inl i) * v (Sum.inr i) := rfl

/-- Isometric equivalence between `hyperbolicQuadraticForm K h` and `QuadraticForm.dualProd`. -/
def hyperbolicIsometryEquiv :
    (hyperbolicQuadraticForm K h).IsometryEquiv (QuadraticForm.dualProd K (Fin h → K)) :=
  { hyperbolicCoordEquiv K h with map_app' := fun _ ↦ rfl }

@[simp, grind =] theorem toLinearEquiv_hyperbolicIsometryEquiv :
    (hyperbolicIsometryEquiv K h).toLinearEquiv = hyperbolicCoordEquiv K h := rfl

@[simp, grind =] theorem hyperbolicIsometryEquiv_apply (v : Fin h ⊕ Fin h → K) :
    hyperbolicIsometryEquiv K h v = hyperbolicCoordEquiv K h v := rfl

@[simp, grind =] theorem hyperbolicIsometryEquiv_symm_apply
    (p : Module.Dual K (Fin h → K) × (Fin h → K)) :
    (hyperbolicIsometryEquiv K h).symm p = (hyperbolicCoordEquiv K h).symm p := rfl

end HyperbolicSpace

section GraphSubspace

variable {K : Type*} [CommRing K] {h : ℕ}

/-- The graph linear map `(Fin h → K) →ₗ[K] (Fin h ⊕ Fin h → K)` sending
`x ↦ Sum.elim x (U *ᵥ x)`. -/
def hyperbolicGraphMap (U : Matrix (Fin h) (Fin h) K) :
    (Fin h → K) →ₗ[K] (Fin h ⊕ Fin h → K) where
  toFun x := Sum.elim x (U *ᵥ x)
  map_add' _ _ := by ext a; cases a <;> simp [Matrix.mulVec_add]
  map_smul' _ _ := by ext a; cases a <;> simp [Matrix.mulVec_smul]

/-- Definitional unfolding of `Matrix.hyperbolicGraphMap`. -/
theorem hyperbolicGraphMap_def (U : Matrix (Fin h) (Fin h) K) :
    (hyperbolicGraphMap U : (Fin h → K) → (Fin h ⊕ Fin h → K)) =
      fun x ↦ Sum.elim x (U *ᵥ x) := rfl

@[simp, grind =] theorem hyperbolicGraphMap_apply (U : Matrix (Fin h) (Fin h) K) (x : Fin h → K) :
    hyperbolicGraphMap U x = Sum.elim x (U *ᵥ x) := rfl

/-- The graph subspace `{Sum.elim x (U *ᵥ x) | x : Fin h → K} ≤ (Fin h ⊕ Fin h → K)`. -/
def hyperbolicGraphSubspace (U : Matrix (Fin h) (Fin h) K) : Submodule K (Fin h ⊕ Fin h → K) :=
  LinearMap.range (hyperbolicGraphMap U)

/-- Definitional unfolding of `Matrix.hyperbolicGraphSubspace`. -/
theorem hyperbolicGraphSubspace_def (U : Matrix (Fin h) (Fin h) K) :
    hyperbolicGraphSubspace U = LinearMap.range (hyperbolicGraphMap U) := rfl

@[simp, grind =] theorem mem_hyperbolicGraphSubspace_iff (U : Matrix (Fin h) (Fin h) K)
    {v : Fin h ⊕ Fin h → K} :
    v ∈ hyperbolicGraphSubspace U ↔ ∃ x : Fin h → K, Sum.elim x (U *ᵥ x) = v := Iff.rfl

/-- **Characteristic-free isotropy criterion for graph subspaces**: `hyperbolicGraphSubspace U` is
totally isotropic for `hyperbolicQuadraticForm K h` iff `U.IsAlternating`. -/
theorem isTotallyIsotropic_hyperbolicGraphSubspace_iff (U : Matrix (Fin h) (Fin h) K) :
    (hyperbolicQuadraticForm K h).IsTotallyIsotropic (hyperbolicGraphSubspace U) ↔
      U.IsAlternating := by
  rw [QuadraticMap.isTotallyIsotropic_iff, Matrix.isAlternating_iff_isAlt_toBilin']
  exact ⟨fun hIso x ↦ by simpa [Matrix.toBilin'_apply', dotProduct] using hIso _ ⟨x, rfl⟩,
    fun hAlt _ ⟨x, hx⟩ ↦ hx ▸ by simpa [Matrix.toBilin'_apply', dotProduct] using hAlt x⟩

end GraphSubspace

end Matrix

namespace TauCeti.SpinPolarizationData

section HyperbolicBivectorGraph

/-- Standard basis of `(hyperbolic (Module.eval_apply_injective K)).W`. -/
noncomputable def hyperbolicPolarizationBasis (K : Type*) [CommRing K] (h : ℕ) :
    Module.Basis (Fin h) K
      (hyperbolic (Module.eval_apply_injective (V := Fin h → K) K)).W :=
  (hyperbolicBasis (Pi.basisFun K (Fin h))).map (LinearEquiv.ofEq _ _ (hyperbolic_W _).symm)

variable {K : Type*} [CommRing K] {h : ℕ}

@[simp, grind =] theorem coe_hyperbolicPolarizationBasis_apply (i : Fin h) :
    ((hyperbolicPolarizationBasis K h i :
        (hyperbolic (Module.eval_apply_injective (V := Fin h → K) K)).W) :
      Module.Dual K (Fin h → K) × (Fin h → K)) = (0, Pi.single i 1) := by
  simp [hyperbolicPolarizationBasis, Pi.basisFun_apply]

/-- **Identification of `bivectorGraph` with the coordinate graph subspace**: for alternating `U`,
`Matrix.hyperbolicCoordEquiv K h` carries `Matrix.hyperbolicGraphSubspace U` onto
`P.bivectorGraph (ExteriorAlgebra.matrixBivector (hyperbolicPolarizationBasis K h) U)`. -/
theorem hyperbolic_bivectorGraph_matrixBivector {U : Matrix (Fin h) (Fin h) K}
    (hU : U.IsAlternating) :
    let P := hyperbolic (Module.eval_apply_injective (V := Fin h → K) K)
    (Matrix.hyperbolicGraphSubspace U).map (Matrix.hyperbolicCoordEquiv K h).toLinearMap =
      P.bivectorGraph (ExteriorAlgebra.matrixBivector (hyperbolicPolarizationBasis K h) U) := by
  intro P; let b := hyperbolicPolarizationBasis K h
  have hcoord (f : Module.Dual K (Fin h → K)) :
      let y : P.W' := ⟨(f, 0), by rw [hyperbolic_W']; exact Submodule.mem_fst_iff.mpr rfl⟩
      P.pairingEquiv y = ∑ i : Fin h, f (Pi.single i 1) • b.coord i := by
    intro y; refine b.ext fun j ↦ ?_
    rw [P.pairingEquiv_apply, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, eq_comm (a := j), mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [TauCeti.polar_dualProd, coe_hyperbolicPolarizationBasis_apply]; simp [y]
  have hmap (f : Module.Dual K (Fin h → K)) :
      let y : P.W' := ⟨(f, 0), by rw [hyperbolic_W']; exact Submodule.mem_fst_iff.mpr rfl⟩
      P.bivectorGraphMap (ExteriorAlgebra.matrixBivector b U) y =
        (f, U *ᵥ fun i ↦ f (Pi.single i 1)) := by
    intro y
    rw [P.bivectorGraphMap_apply, hcoord f, map_sum, LinearMap.sum_apply]
    have hcl :
        ∑ i : Fin h, contractLeft (Q := 0) (f (Pi.single i 1) • b.coord i)
            ((ExteriorAlgebra.matrixBivector b U : ⋀[K]^2 P.W) : ExteriorAlgebra K P.W) =
          ExteriorAlgebra.ι K (∑ j : Fin h, (-(U *ᵥ fun i ↦ f (Pi.single i 1)) j) • b j) := by
      simp_rw [map_smul, LinearMap.smul_apply,
        ExteriorAlgebra.contractLeft_coord_matrixBivector (W := P.W) b hU, Finset.smul_sum,
        smul_smul]
      rw [Finset.sum_comm, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, ← Finset.sum_smul]
      congr 1; simp only [Matrix.mulVec, dotProduct]; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hU.apply_symm j i]; ring
    rw [hcl, ExteriorAlgebra.ι_leftInverse]
    have hfst : ∀ i : Fin h, ((b i : P.W) : Module.Dual K (Fin h → K) × (Fin h → K)).1 = 0 :=
      fun i ↦ congrArg Prod.fst (coe_hyperbolicPolarizationBasis_apply (K := K) i)
    have hsnd : ∀ i : Fin h,
        ((b i : P.W) : Module.Dual K (Fin h → K) × (Fin h → K)).2 = Pi.single i 1 :=
      fun i ↦ congrArg Prod.snd (coe_hyperbolicPolarizationBasis_apply (K := K) i)
    refine Prod.ext ?_ (funext fun j ↦ ?_)
    · simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Prod.fst_add, Prod.fst_neg,
        Prod.fst_sum, Prod.smul_fst, hfst, smul_zero, Finset.sum_const_zero, neg_zero, zero_add]
      rfl
    · simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Prod.snd_add, Prod.snd_neg,
        Prod.snd_sum, Prod.smul_snd, hsnd, Pi.add_apply, Pi.neg_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero]
      change -(∑ x : Fin h, if j = x then -(U *ᵥ fun i ↦ f (Pi.single i 1)) x else 0) + 0 = _
      simp
  ext p
  simp only [Submodule.mem_map, Matrix.mem_hyperbolicGraphSubspace_iff, LinearEquiv.coe_coe,
    P.bivectorGraph_def, LinearMap.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    let f := (Matrix.hyperbolicCoordEquiv K h (Sum.elim x (U *ᵥ x))).1
    refine ⟨⟨(f, 0), by rw [hyperbolic_W']; exact Submodule.mem_fst_iff.mpr rfl⟩, ?_⟩
    rw [hmap f]
    have hx : (fun i ↦ f (Pi.single i 1)) = x := funext fun i ↦ by
      simpa [f] using congrFun ((Matrix.hyperbolicCoordEquiv K h).left_inv (Sum.elim x (U *ᵥ x)))
        (Sum.inl i)
    rw [hx]; exact Prod.ext rfl rfl
  · rintro ⟨⟨⟨f, m⟩, hm⟩, rfl⟩
    have hm0 : m = 0 := Submodule.mem_fst_iff.mp (by rwa [hyperbolic_W'] at hm)
    subst hm0; let x : Fin h → K := fun i ↦ f (Pi.single i 1)
    refine ⟨Sum.elim x (U *ᵥ x), ⟨x, rfl⟩, ?_⟩
    rw [hmap f]
    exact Prod.ext (congrArg Prod.fst ((Matrix.hyperbolicCoordEquiv K h).right_inv (f, U *ᵥ x))) rfl

end HyperbolicBivectorGraph

end TauCeti.SpinPolarizationData

/-! ### 3. Hyperbolic Form Matrix, Lie Algebra `so(2h, Q)`, and Cayley Transform -/

namespace Matrix

section HyperbolicFormAndLie

variable (K : Type*) [CommRing K] (h : ℕ)

/-- The split hyperbolic symmetric bilinear form matrix `fromBlocks 0 1 1 0`. -/
def hyperbolicForm : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K := fromBlocks 0 1 1 0

/-- Definitional unfolding of `Matrix.hyperbolicForm`. -/
theorem hyperbolicForm_def :
    hyperbolicForm K h = fromBlocks (0 : Matrix (Fin h) (Fin h) K) 1 1 0 := rfl

@[simp, grind =] theorem hyperbolicForm_transpose :
    (hyperbolicForm K h)ᵀ = hyperbolicForm K h := by simp [hyperbolicForm_def, fromBlocks_transpose]

@[simp, grind =] theorem hyperbolicForm_mul_self :
    hyperbolicForm K h * hyperbolicForm K h = 1 := by
  simp [hyperbolicForm_def, fromBlocks_multiply, fromBlocks_one]

private lemma sign_sumComm_fin : ∀ n : ℕ,
    Equiv.Perm.sign (Equiv.sumComm (Fin n) (Fin n)) = (-1 : ℤˣ) ^ n
  | 0 => by
    have : Equiv.sumComm (Fin 0) (Fin 0) = 1 := by ext x; rcases x with a | a <;> exact a.elim0
    simp [this]
  | n + 1 => by
    let e : (Fin n ⊕ Fin n) ⊕ (Fin 1 ⊕ Fin 1) ≃ Fin (n + 1) ⊕ Fin (n + 1) :=
      { toFun := fun x ↦ match x with
          | Sum.inl (Sum.inl i) => Sum.inl i.castSucc
          | Sum.inl (Sum.inr i) => Sum.inr i.castSucc
          | Sum.inr (Sum.inl _) => Sum.inl (Fin.last n)
          | Sum.inr (Sum.inr _) => Sum.inr (Fin.last n)
        invFun := fun y ↦ match y with
          | Sum.inl i => Fin.lastCases (Sum.inr (Sum.inl 0)) (fun j ↦ Sum.inl (Sum.inl j)) i
          | Sum.inr i => Fin.lastCases (Sum.inr (Sum.inr 0)) (fun j ↦ Sum.inl (Sum.inr j)) i
        left_inv := fun x ↦ by
          rcases x with (i | i) | (i | i)
          · simp [Fin.lastCases_castSucc]
          · simp [Fin.lastCases_castSucc]
          · fin_cases i; simp [Fin.lastCases_last]
          · fin_cases i; simp [Fin.lastCases_last]
        right_inv := fun y ↦ by
          rcases y with i | i <;> refine Fin.lastCases (by simp) (fun _ ↦ by simp) i }
    have hconj : (e.trans (Equiv.sumComm (Fin (n + 1)) (Fin (n + 1)))).trans e.symm =
        Equiv.Perm.sumCongr (Equiv.sumComm (Fin n) (Fin n)) (Equiv.sumComm (Fin 1) (Fin 1)) := by
      ext x; rcases x with (i | i) | (i | i)
      · simp [e, Fin.lastCases_castSucc]
      · simp [e, Fin.lastCases_castSucc]
      · fin_cases i; simp [e, Fin.lastCases_last]
      · fin_cases i; simp [e, Fin.lastCases_last]
    have h1 : Equiv.Perm.sign (Equiv.sumComm (Fin 1) (Fin 1)) = -1 := by
      have hswap : Equiv.sumComm (Fin 1) (Fin 1) = Equiv.swap (Sum.inl 0) (Sum.inr 0) := by
        ext x; rcases x with i | i <;> fin_cases i <;> simp
      rw [hswap, Equiv.Perm.sign_swap (by simp)]
    rw [← Equiv.Perm.sign_symm_trans_trans _ e.symm]
    simpa only [Equiv.symm_symm] using (congrArg Equiv.Perm.sign hconj).trans
      (by rw [Equiv.Perm.sign_sumCongr, sign_sumComm_fin n, h1, pow_succ])

/-- The determinant of `Matrix.hyperbolicForm K h` is `(-1) ^ h`. -/
@[simp, grind =] theorem det_hyperbolicForm : (hyperbolicForm K h).det = (-1 : K) ^ h := by
  have hsub : hyperbolicForm K h =
      (1 : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K).submatrix
        (Equiv.sumComm (Fin h) (Fin h)) id := by
    ext a b; cases a <;> cases b <;> simp [hyperbolicForm_def, Matrix.one_apply]
  rw [hsub, Matrix.det_permute, det_one, mul_one, sign_sumComm_fin]; simp

/-- `Matrix.hyperbolicForm K h` has unit determinant over every commutative ring `K`. -/
theorem isUnit_det_hyperbolicForm : IsUnit (hyperbolicForm K h).det := by
  rw [det_hyperbolicForm]; exact isUnit_one.neg.pow h

/-- The polar form of `hyperbolicQuadraticForm K h` is represented by `hyperbolicForm K h`. -/
theorem polar_hyperbolicQuadraticForm (v w : Fin h ⊕ Fin h → K) :
    QuadraticMap.polar (hyperbolicQuadraticForm K h) v w = v ⬝ᵥ (hyperbolicForm K h *ᵥ w) := by
  simp only [QuadraticMap.polar, hyperbolicQuadraticForm_apply, Pi.add_apply, dotProduct,
    Fintype.sum_sum_type, hyperbolicForm_def, Matrix.mulVec, fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply,
    Matrix.one_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero, ite_mul, one_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **The split hyperbolic orthogonal Lie algebra `so(2h, Q)`**: block matrices `H` on
`Fin h ⊕ Fin h` with `H₂₂ = -H₁₁ᵀ` and alternating `H₁₂`, `H₂₁`. -/
def hyperbolicOrthogonalLie : Submodule K (Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) where
  carrier := {H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K |
    H.toBlocks₂₂ = -H.toBlocks₁₁ᵀ ∧ H.toBlocks₁₂.IsAlternating ∧ H.toBlocks₂₁.IsAlternating}
  zero_mem' := ⟨by ext i j; simp [toBlocks₂₂, toBlocks₁₁], isAlternating_zero, isAlternating_zero⟩
  add_mem' {H₁ H₂} h₁ h₂ := ⟨by
    ext i j
    have e1 := congrFun (congrFun h₁.1 i) j; have e2 := congrFun (congrFun h₂.1 i) j
    simp only [toBlocks₂₂, toBlocks₁₁, of_apply, Matrix.add_apply, Matrix.neg_apply,
      transpose_apply] at e1 e2 ⊢
    rw [e1, e2]; ring, h₁.2.1.add h₂.2.1, h₁.2.2.add h₂.2.2⟩
  smul_mem' c {H} hH := ⟨by
    ext i j; have e := congrFun (congrFun hH.1 i) j
    simp only [toBlocks₂₂, toBlocks₁₁, of_apply, Matrix.smul_apply, Matrix.neg_apply,
      transpose_apply, smul_eq_mul] at e ⊢
    rw [e]; ring, hH.2.1.smul c, hH.2.2.smul c⟩

/-- Definitional unfolding of `Matrix.hyperbolicOrthogonalLie`. -/
theorem hyperbolicOrthogonalLie_def :
    (hyperbolicOrthogonalLie K h : Set (Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K)) =
      {H | H.toBlocks₂₂ = -H.toBlocks₁₁ᵀ ∧ H.toBlocks₁₂.IsAlternating ∧
        H.toBlocks₂₁.IsAlternating} := rfl

end HyperbolicFormAndLie

section HyperbolicLieAPI

variable {K : Type*} [CommRing K] {h : ℕ}

@[simp, grind =] theorem mem_hyperbolicOrthogonalLie_iff
    {H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K} :
    H ∈ hyperbolicOrthogonalLie K h ↔
      H.toBlocks₂₂ = -H.toBlocks₁₁ᵀ ∧ H.toBlocks₁₂.IsAlternating ∧
        H.toBlocks₂₁.IsAlternating := Iff.rfl

/-- Every element of `Matrix.hyperbolicOrthogonalLie K h` satisfies `Hᵀ * H_0 + H_0 * H = 0`. -/
theorem transpose_mul_hyperbolicForm_add_eq_zero_of_mem_hyperbolicOrthogonalLie
    {H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K} (hH : H ∈ hyperbolicOrthogonalLie K h) :
    Hᵀ * hyperbolicForm K h + hyperbolicForm K h * H = 0 := by
  have hmem := mem_hyperbolicOrthogonalLie_iff.mp hH
  conv_lhs => rw [← fromBlocks_toBlocks H]
  simp only [hyperbolicForm_def, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]
  rw [hmem.1, hmem.2.1.transpose_eq_neg, hmem.2.2.transpose_eq_neg]
  ext a b; cases a <;> cases b <;> simp

/-- When `2` is regular in `K`, `hyperbolicOrthogonalLie K h` is characterized by
`Hᵀ * H_0 + H_0 * H = 0`. -/
theorem mem_hyperbolicOrthogonalLie_iff_skew (h2 : IsSMulRegular K (2 : K))
    {H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K} :
    H ∈ hyperbolicOrthogonalLie K h ↔ Hᵀ * hyperbolicForm K h + hyperbolicForm K h * H = 0 := by
  refine ⟨transpose_mul_hyperbolicForm_add_eq_zero_of_mem_hyperbolicOrthogonalLie, fun hskew ↦ ?_⟩
  rw [← fromBlocks_toBlocks H] at hskew
  simp only [hyperbolicForm_def, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add] at hskew
  have h11 : H.toBlocks₂₁ᵀ + H.toBlocks₂₁ = 0 := by
    ext i j; simpa using congrFun (congrFun hskew (Sum.inl i)) (Sum.inl j)
  have h12 : H.toBlocks₁₁ᵀ + H.toBlocks₂₂ = 0 := by
    ext i j; simpa using congrFun (congrFun hskew (Sum.inl i)) (Sum.inr j)
  have h22 : H.toBlocks₁₂ᵀ + H.toBlocks₁₂ = 0 := by
    ext i j; simpa using congrFun (congrFun hskew (Sum.inr i)) (Sum.inr j)
  have hreg : ∀ a : K, a + a = 0 → a = 0 := fun a ha ↦
    h2 (show (2 : K) • a = (2 : K) • (0 : K) by
      rw [smul_eq_mul, smul_eq_mul, two_mul, ha, mul_zero])
  exact mem_hyperbolicOrthogonalLie_iff.mpr
    ⟨eq_neg_of_add_eq_zero_right h12,
     isAlternating_iff.mpr
      ⟨eq_neg_of_add_eq_zero_left h22, fun i ↦ hreg _ (by simpa using congrFun (congrFun h22 i) i)⟩,
     isAlternating_iff.mpr
      ⟨eq_neg_of_add_eq_zero_left h11, fun i ↦ hreg _ (by simpa using congrFun (congrFun h11 i) i)⟩⟩

/-- For every `H ∈ hyperbolicOrthogonalLie K h`, `hyperbolicForm K h * H` is alternating. -/
theorem isAlternating_hyperbolicForm_mul_of_mem_hyperbolicOrthogonalLie
    {H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K} (hH : H ∈ hyperbolicOrthogonalLie K h) :
    (hyperbolicForm K h * H).IsAlternating := by
  have hmem := mem_hyperbolicOrthogonalLie_iff.mp hH
  rw [isAlternating_iff]
  refine ⟨?_, fun a ↦ ?_⟩
  · rw [transpose_mul, hyperbolicForm_transpose]
    exact eq_neg_of_add_eq_zero_left
      (transpose_mul_hyperbolicForm_add_eq_zero_of_mem_hyperbolicOrthogonalLie hH)
  · rw [← fromBlocks_toBlocks H]
    simp only [hyperbolicForm_def, fromBlocks_multiply, Matrix.zero_mul, Matrix.one_mul, zero_add,
      add_zero]
    cases a with
    | inl i => simpa using hmem.2.2.diag_eq_zero i
    | inr i => simpa using hmem.2.1.diag_eq_zero i

end HyperbolicLieAPI

/-- Explicit `K`-linear equivalence parameterizing `hyperbolicOrthogonalLie K h`. -/
def hyperbolicOrthogonalLieEquiv (K : Type*) [CommRing K] (h : ℕ) :
    (Matrix (Fin h) (Fin h) K × alternatingSubmodule (Fin h) K × alternatingSubmodule (Fin h) K)
      ≃ₗ[K] hyperbolicOrthogonalLie K h where
  toFun p := ⟨fromBlocks p.1 p.2.1.1 p.2.2.1 (-p.1ᵀ), mem_hyperbolicOrthogonalLie_iff.mpr
    ⟨by simp, by rw [toBlocks_fromBlocks₁₂]; exact p.2.1.2,
      by rw [toBlocks_fromBlocks₂₁]; exact p.2.2.2⟩⟩
  map_add' p q := Subtype.ext <| by
    change fromBlocks (p.1 + q.1) (p.2.1.1 + q.2.1.1) (p.2.2.1 + q.2.2.1) (-(p.1 + q.1)ᵀ) =
      fromBlocks p.1 p.2.1.1 p.2.2.1 (-p.1ᵀ) + fromBlocks q.1 q.2.1.1 q.2.2.1 (-q.1ᵀ)
    rw [fromBlocks_add, transpose_add, neg_add]
  map_smul' c p := Subtype.ext <| by
    change fromBlocks (c • p.1) (c • p.2.1.1) (c • p.2.2.1) (-(c • p.1)ᵀ) =
      c • fromBlocks p.1 p.2.1.1 p.2.2.1 (-p.1ᵀ)
    rw [fromBlocks_smul, transpose_smul, smul_neg]
  invFun H :=
    let hH := mem_hyperbolicOrthogonalLie_iff.mp H.2
    (H.1.toBlocks₁₁, ⟨H.1.toBlocks₁₂, hH.2.1⟩, ⟨H.1.toBlocks₂₁, hH.2.2⟩)
  left_inv := fun ⟨_, ⟨_, _⟩, ⟨_, _⟩⟩ ↦ by ext <;> simp
  right_inv H := Subtype.ext <| by
    dsimp only; rw [← (mem_hyperbolicOrthogonalLie_iff.mp H.2).1, fromBlocks_toBlocks]

@[simp, grind =] theorem hyperbolicOrthogonalLieEquiv_apply {K : Type*} [CommRing K] {h : ℕ}
    (p : Matrix (Fin h) (Fin h) K × alternatingSubmodule (Fin h) K ×
      alternatingSubmodule (Fin h) K) :
    (hyperbolicOrthogonalLieEquiv K h p : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) =
      fromBlocks p.1 p.2.1.1 p.2.2.1 (-p.1ᵀ) := rfl

@[simp, grind =] theorem hyperbolicOrthogonalLieEquiv_symm_apply {K : Type*} [CommRing K] {h : ℕ}
    (H : hyperbolicOrthogonalLie K h) :
    ((hyperbolicOrthogonalLieEquiv K h).symm H).1 = H.1.toBlocks₁₁ := rfl

/-- Over any field `K`, `finrank K (hyperbolicOrthogonalLie K h) = h * (2 * h - 1)`. -/
theorem finrank_hyperbolicOrthogonalLie (K : Type*) [Field K] (h : ℕ) :
    Module.finrank K (hyperbolicOrthogonalLie K h) = h * (2 * h - 1) := by
  rw [← (hyperbolicOrthogonalLieEquiv K h).finrank_eq, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_matrix, Fintype.card_fin, finrank_alternatingSubmodule, Module.finrank_self,
    mul_one]
  obtain ⟨t, ht⟩ : 2 ∣ h * (h - 1) := by
    rcases Nat.even_or_odd h with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
  cases h with
  | zero => simp
  | succ n =>
    have hmul : (n + 1) * (2 * (n + 1) - 1) = (n + 1) * (n + 1) + (n + 1) * n := by
      rw [show 2 * (n + 1) - 1 = (n + 1) + n by omega, mul_add]
    rw [hmul]; simp only [Nat.add_sub_cancel] at ht ⊢; omega

section HyperbolicCayley

variable {K : Type*} [CommRing K] {h : ℕ}

/-- The **Cayley transform** `(1 + H) * (1 - H)⁻¹` of a block matrix on `Fin h ⊕ Fin h`. -/
noncomputable def hyperbolicCayley (H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) :
    Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K := (1 + H) * (1 - H)⁻¹

/-- Definitional unfolding of `Matrix.hyperbolicCayley`. -/
theorem hyperbolicCayley_def (H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) :
    hyperbolicCayley H = (1 + H) * (1 - H)⁻¹ := rfl

@[simp, grind =] theorem hyperbolicCayley_zero :
    hyperbolicCayley (0 : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) = 1 := by
  simp [hyperbolicCayley_def]

private lemma hyperbolicForm_mul_one_add {H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K}
    (hH : H ∈ hyperbolicOrthogonalLie K h) :
    hyperbolicForm K h * (1 + H) = (1 - H)ᵀ * hyperbolicForm K h := by
  have hcomm := eq_neg_of_add_eq_zero_right
    (transpose_mul_hyperbolicForm_add_eq_zero_of_mem_hyperbolicOrthogonalLie hH)
  rw [mul_add, mul_one, hcomm, transpose_sub, transpose_one, sub_mul, one_mul, sub_eq_add_neg]

private lemma hyperbolicForm_mul_one_sub {H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K}
    (hH : H ∈ hyperbolicOrthogonalLie K h) :
    hyperbolicForm K h * (1 - H) = (1 + H)ᵀ * hyperbolicForm K h := by
  have hcomm := eq_neg_of_add_eq_zero_right
    (transpose_mul_hyperbolicForm_add_eq_zero_of_mem_hyperbolicOrthogonalLie hH)
  rw [mul_sub, mul_one, hcomm, transpose_add, transpose_one, add_mul, one_mul, sub_neg_eq_add]

/-- The Cayley transform preserves `Matrix.hyperbolicForm K h`: `gᵀ * H_0 * g = H_0`. -/
theorem transpose_hyperbolicCayley_mul_hyperbolicForm_mul
    {H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K}
    (hH : H ∈ hyperbolicOrthogonalLie K h) (hdet : IsUnit (1 - H).det) :
    (hyperbolicCayley H)ᵀ * hyperbolicForm K h * hyperbolicCayley H = hyperbolicForm K h := by
  have hcomm : (1 - H) * (1 + H) = (1 + H) * (1 - H) := by noncomm_ring
  have hinv_r : (1 - H) * (1 - H)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 - H) hdet
  have hinv_t : ((1 - H)⁻¹)ᵀ * (1 - H)ᵀ = 1 := by rw [← transpose_mul, hinv_r, transpose_one]
  calc (hyperbolicCayley H)ᵀ * hyperbolicForm K h * hyperbolicCayley H
      = ((1 - H)⁻¹)ᵀ * ((1 + H)ᵀ * hyperbolicForm K h) * (1 + H) * (1 - H)⁻¹ := by
          simp only [hyperbolicCayley_def, transpose_mul, Matrix.mul_assoc]
    _ = ((1 - H)⁻¹)ᵀ * hyperbolicForm K h * ((1 - H) * (1 + H)) * (1 - H)⁻¹ := by
          rw [← hyperbolicForm_mul_one_sub hH]; simp only [Matrix.mul_assoc]
    _ = ((1 - H)⁻¹)ᵀ * (hyperbolicForm K h * (1 + H)) := by
          rw [hcomm]; simp only [Matrix.mul_assoc, hinv_r, mul_one]
    _ = (((1 - H)⁻¹)ᵀ * (1 - H)ᵀ) * hyperbolicForm K h := by
          rw [hyperbolicForm_mul_one_add hH, Matrix.mul_assoc]
    _ = hyperbolicForm K h := by rw [hinv_t, one_mul]

/-- **Special-orthogonal determinant of the Cayley transform**: `(hyperbolicCayley H).det = 1`. -/
@[simp, grind =] theorem det_hyperbolicCayley {H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K}
    (hH : H ∈ hyperbolicOrthogonalLie K h) (hdet : IsUnit (1 - H).det) :
    (hyperbolicCayley H).det = 1 := by
  have hdet_eq : (1 + H).det = (1 - H).det := by
    have heq := congrArg Matrix.det (hyperbolicForm_mul_one_add hH)
    simp only [det_mul, det_transpose] at heq
    exact (isUnit_det_hyperbolicForm K h).mul_left_cancel (heq.trans (mul_comm _ _))
  rw [hyperbolicCayley_def, det_mul, hdet_eq, ← det_mul, Matrix.mul_nonsing_inv _ hdet, det_one]

/-- **Characteristic-free quadratic form invariance of the Cayley transform**. -/
theorem hyperbolicQuadraticForm_mulVec_hyperbolicCayley
    {H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K}
    (hH : H ∈ hyperbolicOrthogonalLie K h) (hdet : IsUnit (1 - H).det) (v : Fin h ⊕ Fin h → K) :
    hyperbolicQuadraticForm K h (hyperbolicCayley H *ᵥ v) = hyperbolicQuadraticForm K h v := by
  let w : Fin h ⊕ Fin h → K := (1 - H)⁻¹ *ᵥ v
  have hv : v = w - H *ᵥ w := by
    have h1 : (1 - H) *ᵥ w = v := by simp [w, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet]
    rw [← h1, Matrix.sub_mulVec, Matrix.one_mulVec]
  have hgv : hyperbolicCayley H *ᵥ v = w + H *ᵥ w := by
    rw [hyperbolicCayley_def, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  have hpol : QuadraticMap.polar (hyperbolicQuadraticForm K h) w (H *ᵥ w) = 0 := by
    rw [polar_hyperbolicQuadraticForm, Matrix.mulVec_mulVec]
    have hAlt := (Matrix.isAlternating_iff_isAlt_toBilin' (hyperbolicForm K h * H)).mp
      (isAlternating_hyperbolicForm_mul_of_mem_hyperbolicOrthogonalLie hH)
    simpa [Matrix.toBilin'_apply'] using hAlt w
  have hplus : hyperbolicQuadraticForm K h (w + H *ᵥ w) =
      hyperbolicQuadraticForm K h w + hyperbolicQuadraticForm K h (H *ᵥ w) := by
    have h := hpol; rw [QuadraticMap.polar] at h; linear_combination h
  have hminus : hyperbolicQuadraticForm K h (w - H *ᵥ w) =
      hyperbolicQuadraticForm K h w + hyperbolicQuadraticForm K h (H *ᵥ w) := by
    have h := congrArg Neg.neg hpol
    rw [neg_zero, ← QuadraticMap.polar_neg_right, QuadraticMap.polar, ← sub_eq_add_neg,
      QuadraticMap.map_neg] at h; linear_combination h
  rw [hgv, hv, hplus, hminus]

/-- Packages `hyperbolicCayley H` into
`TauCeti.QuadraticMap.specialOrthogonalGroup (Matrix.hyperbolicQuadraticForm K h)`. -/
noncomputable def hyperbolicCayleySO {H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K}
    (hH : H ∈ hyperbolicOrthogonalLie K h) (hdet : IsUnit (1 - H).det) :
    TauCeti.QuadraticMap.specialOrthogonalGroup (hyperbolicQuadraticForm K h) :=
  let gSL : Matrix.SpecialLinearGroup (Fin h ⊕ Fin h) K :=
    ⟨hyperbolicCayley H, det_hyperbolicCayley hH hdet⟩
  ⟨Matrix.SpecialLinearGroup.toLin' gSL,
    TauCeti.QuadraticMap.mem_specialOrthogonalGroup_iff.mpr
      ⟨TauCeti.QuadraticMap.mem_orthogonalGroup_iff.mpr
        (fun v ↦ hyperbolicQuadraticForm_mulVec_hyperbolicCayley hH hdet v), by
        apply Units.ext; rw [LinearEquiv.coe_det, Units.val_one, ← LinearMap.det_toMatrix']
        change (LinearMap.toMatrix' (Matrix.toLin' (hyperbolicCayley H))).det = 1
        rw [LinearMap.toMatrix'_toLin', det_hyperbolicCayley hH hdet]⟩⟩

@[simp, grind =] theorem coe_hyperbolicCayleySO_apply
    {H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K} (hH : H ∈ hyperbolicOrthogonalLie K h)
    (hdet : IsUnit (1 - H).det) (v : Fin h ⊕ Fin h → K) :
    (hyperbolicCayleySO hH hdet : (Fin h ⊕ Fin h → K) ≃ₗ[K] (Fin h ⊕ Fin h → K)) v =
      hyperbolicCayley H *ᵥ v := rfl

/-- Packages `hyperbolicCayley H` into
`TauCeti.QuadraticMap.specialOrthogonalGroup (QuadraticForm.dualProd K (Fin h → K))`. -/
noncomputable def hyperbolicCayleyDualProdSO {H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K}
    (hH : H ∈ hyperbolicOrthogonalLie K h) (hdet : IsUnit (1 - H).det) :
    TauCeti.QuadraticMap.specialOrthogonalGroup (QuadraticForm.dualProd K (Fin h → K)) :=
  (hyperbolicIsometryEquiv K h).specialOrthogonalGroupCongr (hyperbolicCayleySO hH hdet)

@[simp, grind =] theorem coe_hyperbolicCayleyDualProdSO_apply
    {H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K} (hH : H ∈ hyperbolicOrthogonalLie K h)
    (hdet : IsUnit (1 - H).det) (p : Module.Dual K (Fin h → K) × (Fin h → K)) :
    (hyperbolicCayleyDualProdSO hH hdet :
        (Module.Dual K (Fin h → K) × (Fin h → K)) ≃ₗ[K]
          (Module.Dual K (Fin h → K) × (Fin h → K))) p =
      hyperbolicCoordEquiv K h (hyperbolicCayley H *ᵥ (hyperbolicCoordEquiv K h).symm p) := by
  simp only [hyperbolicCayleyDualProdSO,
    QuadraticMap.IsometryEquiv.coe_specialOrthogonalGroupCongr_apply,
    hyperbolicIsometryEquiv_apply, hyperbolicIsometryEquiv_symm_apply,
    coe_hyperbolicCayleySO_apply]

end HyperbolicCayley

/-! ### 4. Fractional-Linear Chart Action, Spin Equivariance, and Infinitesimal Differential -/

section ChartAction

variable {K : Type*} [CommRing K] {h : ℕ}

/-- The denominator block `g₁₁ + g₁₂ * U` of the fractional-linear chart action. -/
def hyperbolicChartDenom (g : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K)
    (U : Matrix (Fin h) (Fin h) K) : Matrix (Fin h) (Fin h) K := g.toBlocks₁₁ + g.toBlocks₁₂ * U

/-- Definitional unfolding of `Matrix.hyperbolicChartDenom`. -/
theorem hyperbolicChartDenom_def (g : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K)
    (U : Matrix (Fin h) (Fin h) K) :
    hyperbolicChartDenom g U = g.toBlocks₁₁ + g.toBlocks₁₂ * U := rfl

/-- The numerator block `g₂₁ + g₂₂ * U` of the fractional-linear chart action. -/
def hyperbolicChartNumer (g : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K)
    (U : Matrix (Fin h) (Fin h) K) : Matrix (Fin h) (Fin h) K := g.toBlocks₂₁ + g.toBlocks₂₂ * U

/-- Definitional unfolding of `Matrix.hyperbolicChartNumer`. -/
theorem hyperbolicChartNumer_def (g : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K)
    (U : Matrix (Fin h) (Fin h) K) :
    hyperbolicChartNumer g U = g.toBlocks₂₁ + g.toBlocks₂₂ * U := rfl

/-- The **fractional-linear chart action** `g · U = (g₂₁ + g₂₂ * U) * (g₁₁ + g₁₂ * U)⁻¹`. -/
noncomputable def hyperbolicChartAction (g : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K)
    (U : Matrix (Fin h) (Fin h) K) : Matrix (Fin h) (Fin h) K :=
  hyperbolicChartNumer g U * (hyperbolicChartDenom g U)⁻¹

/-- Definitional unfolding of `Matrix.hyperbolicChartAction`. -/
theorem hyperbolicChartAction_def (g : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K)
    (U : Matrix (Fin h) (Fin h) K) :
    hyperbolicChartAction g U = hyperbolicChartNumer g U * (hyperbolicChartDenom g U)⁻¹ := rfl

@[simp, grind =] theorem hyperbolicChartDenom_one (U : Matrix (Fin h) (Fin h) K) :
    hyperbolicChartDenom (1 : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) U = 1 := by
  ext i j; simp [hyperbolicChartDenom_def, toBlocks₁₁, toBlocks₁₂, Matrix.mul_apply,
    Matrix.one_apply]

@[simp, grind =] theorem hyperbolicChartNumer_one (U : Matrix (Fin h) (Fin h) K) :
    hyperbolicChartNumer (1 : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) U = U := by
  ext i j; simp [hyperbolicChartNumer_def, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply,
    Matrix.one_apply]

@[simp, grind =] theorem hyperbolicChartAction_one (U : Matrix (Fin h) (Fin h) K) :
    hyperbolicChartAction (1 : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) U = U := by
  simp [hyperbolicChartAction_def]

@[simp, grind =] theorem hyperbolicChartDenom_add (g₁ g₂ : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K)
    (U : Matrix (Fin h) (Fin h) K) :
    hyperbolicChartDenom (g₁ + g₂) U = hyperbolicChartDenom g₁ U + hyperbolicChartDenom g₂ U := by
  ext i j; simp only [hyperbolicChartDenom_def, Matrix.add_apply, Matrix.mul_apply, toBlocks₁₁,
    toBlocks₁₂, of_apply, add_mul, Finset.sum_add_distrib]; ring

@[simp, grind =] theorem hyperbolicChartNumer_add (g₁ g₂ : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K)
    (U : Matrix (Fin h) (Fin h) K) :
    hyperbolicChartNumer (g₁ + g₂) U = hyperbolicChartNumer g₁ U + hyperbolicChartNumer g₂ U := by
  ext i j; simp only [hyperbolicChartNumer_def, Matrix.add_apply, Matrix.mul_apply, toBlocks₂₁,
    toBlocks₂₂, of_apply, add_mul, Finset.sum_add_distrib]; ring

@[simp, grind =] theorem hyperbolicChartDenom_smul (c : K)
    (g : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) (U : Matrix (Fin h) (Fin h) K) :
    hyperbolicChartDenom (c • g) U = c • hyperbolicChartDenom g U := by
  ext i j; simp [hyperbolicChartDenom_def, toBlocks₁₁, toBlocks₁₂, Matrix.mul_apply, mul_add,
    Finset.mul_sum, mul_assoc]

@[simp, grind =] theorem hyperbolicChartNumer_smul (c : K)
    (g : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) (U : Matrix (Fin h) (Fin h) K) :
    hyperbolicChartNumer (c • g) U = c • hyperbolicChartNumer g U := by
  ext i j; simp [hyperbolicChartNumer_def, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, mul_add,
    Finset.mul_sum, mul_assoc]

/-- Block action of `g` on a graph vector `Sum.elim x (U *ᵥ x)`. -/
theorem mulVec_sumElim_mulVec (g : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K)
    (U : Matrix (Fin h) (Fin h) K) (x : Fin h → K) :
    g *ᵥ Sum.elim x (U *ᵥ x) =
      Sum.elim (hyperbolicChartDenom g U *ᵥ x) (hyperbolicChartNumer g U *ᵥ x) := by
  conv_lhs => rw [← fromBlocks_toBlocks g]
  rw [fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.add_mulVec, ← Matrix.add_mulVec]; rfl

/-- When `IsUnit (hyperbolicChartDenom g U).det`, `Matrix.toLin' g` carries
`hyperbolicGraphSubspace U` onto `hyperbolicGraphSubspace (hyperbolicChartAction g U)`. -/
theorem map_hyperbolicGraphSubspace_toLin' (g : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K)
    (U : Matrix (Fin h) (Fin h) K) (hD : IsUnit (hyperbolicChartDenom g U).det) :
    (hyperbolicGraphSubspace U).map (Matrix.toLin' g) =
      hyperbolicGraphSubspace (hyperbolicChartAction g U) := by
  ext v; simp only [Submodule.mem_map, mem_hyperbolicGraphSubspace_iff, toLin'_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨hyperbolicChartDenom g U *ᵥ x, ?_⟩
    rw [mulVec_sumElim_mulVec, hyperbolicChartAction_def, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hD, Matrix.mul_one]
  · rintro ⟨y, rfl⟩
    refine ⟨Sum.elim ((hyperbolicChartDenom g U)⁻¹ *ᵥ y)
        (U *ᵥ ((hyperbolicChartDenom g U)⁻¹ *ᵥ y)),
      ⟨(hyperbolicChartDenom g U)⁻¹ *ᵥ y, rfl⟩, ?_⟩
    rw [mulVec_sumElim_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hD, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, hyperbolicChartAction_def]

/-- **Chart action preserves `Matrix.IsAlternating` (characteristic-free)**. -/
theorem isAlternating_hyperbolicChartAction {g : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K}
    (hg : ∀ v : Fin h ⊕ Fin h → K,
      hyperbolicQuadraticForm K h (g *ᵥ v) = hyperbolicQuadraticForm K h v)
    {U : Matrix (Fin h) (Fin h) K} (hU : U.IsAlternating)
    (hD : IsUnit (hyperbolicChartDenom g U).det) :
    (hyperbolicChartAction g U).IsAlternating := by
  rw [← isTotallyIsotropic_hyperbolicGraphSubspace_iff, ← map_hyperbolicGraphSubspace_toLin' g U hD,
    QuadraticMap.isTotallyIsotropic_iff]
  rintro _ ⟨v, hv, rfl⟩; rw [Matrix.toLin'_apply, hg v]
  exact ((isTotallyIsotropic_hyperbolicGraphSubspace_iff U).mpr hU).apply_eq_zero hv

end ChartAction

end Matrix

namespace TauCeti.SpinPolarizationData

section SpinorChartEquivariance

variable {K : Type*} [Field K] [Invertible (2 : K)] {h : ℕ}

/-- **Spinor-chart projective equivariance**: `spinRep Q P u` maps
`bivectorExp (matrixBivector b U)` to a nonzero scalar multiple of
`bivectorExp (matrixBivector b (hyperbolicChartAction g U))`. -/
theorem exists_smul_bivectorExp_eq_spinRep
    (u : _root_.spinGroup (QuadraticForm.dualProd K (Fin h → K)))
    {U : Matrix (Fin h) (Fin h) K} (hU : U.IsAlternating)
    (hD : IsUnit (Matrix.hyperbolicChartDenom
      (LinearMap.toMatrix' (((Matrix.hyperbolicIsometryEquiv K h).specialOrthogonalGroupCongr.symm
        (CliffordAlgebra.spinToSpecialOrthogonal _ u) :
          (Fin h ⊕ Fin h → K) ≃ₗ[K] (Fin h ⊕ Fin h → K)).toLinearMap)) U).det) :
    let Q := QuadraticForm.dualProd K (Fin h → K)
    let P := hyperbolic (Module.eval_apply_injective (V := Fin h → K) K)
    let b := hyperbolicPolarizationBasis K h
    let _ : Module.Free K P.W := Module.Free.of_basis b
    let _ : Module.Finite K P.W := Module.Finite.of_basis b
    let g := LinearMap.toMatrix'
      (((Matrix.hyperbolicIsometryEquiv K h).specialOrthogonalGroupCongr.symm
        (CliffordAlgebra.spinToSpecialOrthogonal Q u) :
          (Fin h ⊕ Fin h → K) ≃ₗ[K] (Fin h ⊕ Fin h → K)).toLinearMap)
    ∃ c : K, c ≠ 0 ∧
      spinRep Q P u (ExteriorAlgebra.bivectorExp (ExteriorAlgebra.matrixBivector (W := P.W) b U)) =
        c • ExteriorAlgebra.bivectorExp
          (ExteriorAlgebra.matrixBivector (W := P.W) b (Matrix.hyperbolicChartAction g U)) := by
  intro Q P b _ _ g; let e := Matrix.hyperbolicIsometryEquiv K h
  let gSO := e.specialOrthogonalGroupCongr.symm (CliffordAlgebra.spinToSpecialOrthogonal Q u)
  have hg_apply (v : Fin h ⊕ Fin h → K) :
      g *ᵥ v = (gSO : (Fin h ⊕ Fin h → K) ≃ₗ[K] (Fin h ⊕ Fin h → K)) v := by
    change Matrix.toLin' (LinearMap.toMatrix'
      (gSO : (Fin h ⊕ Fin h → K) ≃ₗ[K] (Fin h ⊕ Fin h → K)).toLinearMap) v = _
    rw [Matrix.toLin'_toMatrix']; rfl
  have hU' : (Matrix.hyperbolicChartAction g U).IsAlternating :=
    Matrix.isAlternating_hyperbolicChartAction (fun v ↦ by
      rw [hg_apply]
      exact TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup
        (TauCeti.QuadraticMap.specialOrthogonalGroup_le_orthogonalGroup _ gSO.2) v) hU hD
  set ψ₁ :=
    spinRep Q P u (ExteriorAlgebra.bivectorExp (ExteriorAlgebra.matrixBivector (W := P.W) b U))
  set ψ₂ := ExteriorAlgebra.bivectorExp
    (ExteriorAlgebra.matrixBivector (W := P.W) b (Matrix.hyperbolicChartAction g U))
  have hspin_comp :
      ((CliffordAlgebra.spinToSpecialOrthogonal Q u :
          TauCeti.QuadraticMap.specialOrthogonalGroup Q) :
        (Module.Dual K (Fin h → K) × (Fin h → K)) ≃ₗ[K]
          (Module.Dual K (Fin h → K) × (Fin h → K))).toLinearMap ∘ₗ
        e.toLinearEquiv.toLinearMap =
      e.toLinearEquiv.toLinearMap ∘ₗ Matrix.toLin' g :=
    LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply, hg_apply]
      simp [gSO, e]
  have hnull : P.spinorNullSpace ψ₁ = P.spinorNullSpace ψ₂ := by
    rw [P.spinorNullSpace_spinRep_apply u, P.spinorNullSpace_bivectorExp (hyperbolic_line _),
      P.spinorNullSpace_bivectorExp (hyperbolic_line _),
      ← hyperbolic_bivectorGraph_matrixBivector hU, ← hyperbolic_bivectorGraph_matrixBivector hU',
      ← Submodule.map_comp, ← Matrix.toLinearEquiv_hyperbolicIsometryEquiv,
      show Matrix.hyperbolicIsometryEquiv K h = e from rfl, hspin_comp, Submodule.map_comp,
      Matrix.map_hyperbolicGraphSubspace_toLin' g U hD]
  have hpure₁ : P.IsPureSpinor ψ₁ := (P.isPureSpinor_bivectorExp (hyperbolic_line _) _).spinRep u
  have hpure₂ : P.IsPureSpinor ψ₂ := P.isPureSpinor_bivectorExp (hyperbolic_line _) _
  let L := P.spinorNullSpace ψ₂
  obtain ⟨ψ₀, -, -, hspan, -, -⟩ := P.exists_pureSpinor_of_isTotallyIsotropic (hyperbolic_line _)
    (P.isTotallyIsotropic_spinorNullSpace hpure₂.ne_zero) hpure₂.finrank_spinorNullSpace
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp
    (hspan ▸ P.le_spinorNullSpace_iff_mem_spinorAnnihilator.mp hnull.ge)
  obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp
    (hspan ▸ P.le_spinorNullSpace_iff_mem_spinorAnnihilator.mp (le_refl L))
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hpure₁.ne_zero (by rw [← hc₁, h0, zero_smul])
  have hc₂_ne : c₂ ≠ 0 := fun h0 ↦ hpure₂.ne_zero (by rw [← hc₂, h0, zero_smul])
  refine ⟨c₁ * c₂⁻¹, mul_ne_zero hc₁_ne (inv_ne_zero hc₂_ne), ?_⟩
  rw [← hc₁, ← hc₂, smul_smul, mul_assoc, inv_mul_cancel₀ hc₂_ne, mul_one]

/-- **Separably closed Spin lift of the chart action**. -/
theorem exists_spinGroup_spinRep_bivectorExp [IsSepClosed K]
    (gSO : TauCeti.QuadraticMap.specialOrthogonalGroup (Matrix.hyperbolicQuadraticForm K h))
    {U : Matrix (Fin h) (Fin h) K} (hU : U.IsAlternating)
    (hD : IsUnit (Matrix.hyperbolicChartDenom
      (LinearMap.toMatrix' (gSO : (Fin h ⊕ Fin h → K) ≃ₗ[K] (Fin h ⊕ Fin h → K)).toLinearMap)
      U).det) :
    let Q := QuadraticForm.dualProd K (Fin h → K)
    let P := hyperbolic (Module.eval_apply_injective (V := Fin h → K) K)
    let b := hyperbolicPolarizationBasis K h
    let _ : Module.Free K P.W := Module.Free.of_basis b
    let _ : Module.Finite K P.W := Module.Finite.of_basis b
    let g := LinearMap.toMatrix' (gSO : (Fin h ⊕ Fin h → K) ≃ₗ[K] (Fin h ⊕ Fin h → K)).toLinearMap
    ∃ (u : _root_.spinGroup Q) (c : K),
      CliffordAlgebra.spinToSpecialOrthogonal Q u =
          (Matrix.hyperbolicIsometryEquiv K h).specialOrthogonalGroupCongr gSO ∧
        c ≠ 0 ∧
        spinRep Q P u
            (ExteriorAlgebra.bivectorExp (ExteriorAlgebra.matrixBivector (W := P.W) b U)) =
          c • ExteriorAlgebra.bivectorExp
            (ExteriorAlgebra.matrixBivector (W := P.W) b (Matrix.hyperbolicChartAction g U)) := by
  intro Q P b _ _ g
  obtain ⟨u, hu⟩ := CliffordAlgebra.spinToSpecialOrthogonal_surjective Q
    (TauCeti.nondegenerate_dualProd (Module.eval_apply_injective (V := Fin h → K) K))
    ((Matrix.hyperbolicIsometryEquiv K h).specialOrthogonalGroupCongr gSO)
  have hsymm : (Matrix.hyperbolicIsometryEquiv K h).specialOrthogonalGroupCongr.symm
      (CliffordAlgebra.spinToSpecialOrthogonal Q u) = gSO := by rw [hu, MulEquiv.symm_apply_apply]
  have hD' : IsUnit (Matrix.hyperbolicChartDenom
      (LinearMap.toMatrix' (((Matrix.hyperbolicIsometryEquiv K h).specialOrthogonalGroupCongr.symm
        (CliffordAlgebra.spinToSpecialOrthogonal Q u) :
          (Fin h ⊕ Fin h → K) ≃ₗ[K] (Fin h ⊕ Fin h → K)).toLinearMap)) U).det := by
    rw [hsymm]; exact hD
  obtain ⟨c, hc_ne, hrep⟩ := exists_smul_bivectorExp_eq_spinRep u hU hD'
  exact ⟨u, c, hu, hc_ne, by rwa [hsymm] at hrep⟩

end SpinorChartEquivariance

end TauCeti.SpinPolarizationData

namespace Matrix

section InfinitesimalChartDiff

variable {K : Type*} [CommRing K] {h : ℕ}

/-- **The infinitesimal chart differential** `H ↦ H₂₁ + H₂₂ * U - U * H₁₁ - U * H₁₂ * U`. -/
def hyperbolicChartDiff (U : Matrix (Fin h) (Fin h) K)
    (H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) : Matrix (Fin h) (Fin h) K :=
  H.toBlocks₂₁ + H.toBlocks₂₂ * U - U * H.toBlocks₁₁ - U * H.toBlocks₁₂ * U

/-- Definitional unfolding of `Matrix.hyperbolicChartDiff`. -/
theorem hyperbolicChartDiff_def (U : Matrix (Fin h) (Fin h) K)
    (H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) : hyperbolicChartDiff U H =
    H.toBlocks₂₁ + H.toBlocks₂₂ * U - U * H.toBlocks₁₁ - U * H.toBlocks₁₂ * U := rfl

@[simp, grind =] theorem hyperbolicChartDiff_zero_right (U : Matrix (Fin h) (Fin h) K) :
    hyperbolicChartDiff U (0 : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) = 0 := by
  ext i j; simp [hyperbolicChartDiff_def, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂,
    Matrix.mul_apply]

@[simp, grind =] theorem hyperbolicChartDiff_add_right (U : Matrix (Fin h) (Fin h) K)
    (H₁ H₂ : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) :
    hyperbolicChartDiff U (H₁ + H₂) = hyperbolicChartDiff U H₁ + hyperbolicChartDiff U H₂ := by
  ext i j; simp only [hyperbolicChartDiff_def, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂,
    of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, add_mul, mul_add,
    Finset.sum_add_distrib]; ring

@[simp, grind =] theorem hyperbolicChartDiff_smul_right (U : Matrix (Fin h) (Fin h) K) (c : K)
    (H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) :
    hyperbolicChartDiff U (c • H) = c • hyperbolicChartDiff U H := by
  ext i j; simp only [hyperbolicChartDiff_def, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂,
    of_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
    Finset.mul_sum, mul_add, mul_sub, mul_assoc, mul_left_comm]

/-- `Matrix.hyperbolicChartDiff U` bundled as a `K`-linear map in `H`. -/
def hyperbolicChartDiffLinearMap (U : Matrix (Fin h) (Fin h) K) :
    Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K →ₗ[K] Matrix (Fin h) (Fin h) K where
  toFun := hyperbolicChartDiff U
  map_add' := hyperbolicChartDiff_add_right U
  map_smul' := hyperbolicChartDiff_smul_right U

@[simp, grind =] theorem hyperbolicChartDiffLinearMap_apply (U : Matrix (Fin h) (Fin h) K)
    (H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) :
    hyperbolicChartDiffLinearMap U H = hyperbolicChartDiff U H := rfl

/-- Relationship
`hyperbolicChartDiff U H = hyperbolicChartNumer H U - U * hyperbolicChartDenom H U`. -/
theorem hyperbolicChartDiff_eq_numer_sub_mul_denom (U : Matrix (Fin h) (Fin h) K)
    (H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) :
    hyperbolicChartDiff U H = hyperbolicChartNumer H U - U * hyperbolicChartDenom H U := by
  simp only [hyperbolicChartDiff_def, hyperbolicChartNumer_def, hyperbolicChartDenom_def,
    mul_add, Matrix.mul_assoc, sub_sub]

/-- **Characteristic-free alternating closure of `hyperbolicChartDiff`**. -/
theorem isAlternating_hyperbolicChartDiff {U : Matrix (Fin h) (Fin h) K} (hU : U.IsAlternating)
    {H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K} (hH : H ∈ hyperbolicOrthogonalLie K h) :
    (hyperbolicChartDiff U H).IsAlternating := by
  have hmem := mem_hyperbolicOrthogonalLie_iff.mp hH
  rw [hyperbolicChartDiff_def, hmem.1]
  have hmid : (-(H.toBlocks₁₁)ᵀ * U - U * H.toBlocks₁₁).IsAlternating :=
    isAlternating_iff.mpr
      ⟨by
        simp only [transpose_sub, transpose_mul, transpose_neg, transpose_transpose,
          hU.transpose_eq_neg, neg_mul, mul_neg, neg_neg, sub_neg_eq_add]; abel,
       fun i ↦ by
         simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, transpose_apply,
           ← Finset.sum_sub_distrib]
         exact Finset.sum_eq_zero fun k _ ↦ by rw [hU.apply_symm k i]; ring⟩
  have hquad : (-U * H.toBlocks₁₂ * U).IsAlternating := by
    have hcongr : (Uᵀ * H.toBlocks₁₂ * U).IsAlternating := hmem.2.1.congr U
    rwa [hU.transpose_eq_neg] at hcongr
  have heq : H.toBlocks₂₁ + -(H.toBlocks₁₁)ᵀ * U - U * H.toBlocks₁₁ - U * H.toBlocks₁₂ * U =
      H.toBlocks₂₁ + (-(H.toBlocks₁₁)ᵀ * U - U * H.toBlocks₁₁) + (-U * H.toBlocks₁₂ * U) := by
    simp only [neg_mul]; abel
  rw [heq]; exact (hmem.2.2.add hmid).add hquad

/-- **Exact second-order expansion of the Cayley curve**. -/
theorem hyperbolicCayley_smul_eq (t : K) {H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K}
    (hdet : IsUnit (1 - t • H).det) :
    hyperbolicCayley (t • H) = 1 + (2 * t) • H + (2 * t ^ 2) • (H * H * (1 - t • H)⁻¹) := by
  have hinv_l : (1 - t • H)⁻¹ * (1 - t • H) = 1 := Matrix.nonsing_inv_mul _ hdet
  have hinv_r : (1 - t • H) * (1 - t • H)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hmul : (1 + (2 * t) • H + (2 * t ^ 2) • (H * H * (1 - t • H)⁻¹)) * (1 - t • H) =
      1 + t • H := by
    rw [add_mul, add_mul, one_mul, smul_mul_assoc, smul_mul_assoc, Matrix.mul_assoc (H * H),
      hinv_l, Matrix.mul_one, mul_sub, mul_one, mul_smul_comm, smul_sub, smul_smul]
    ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sq]
    ring
  calc
    hyperbolicCayley (t • H) = (1 + t • H) * (1 - t • H)⁻¹ := rfl
    _ = (1 + (2 * t) • H + (2 * t ^ 2) • (H * H * (1 - t • H)⁻¹)) *
          ((1 - t • H) * (1 - t • H)⁻¹) := by rw [← hmul, Matrix.mul_assoc]
    _ = 1 + (2 * t) • H + (2 * t ^ 2) • (H * H * (1 - t • H)⁻¹) := by rw [hinv_r, Matrix.mul_one]

/-- **Exact first-order chart-action identity along the Cayley curve**. -/
theorem hyperbolicChartAction_hyperbolicCayley_smul_sub (t : K) (U : Matrix (Fin h) (Fin h) K)
    {H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K}
    (hdet : IsUnit (1 - t • H).det)
    (hD : IsUnit (hyperbolicChartDenom (hyperbolicCayley (t • H)) U).det) :
    let g := hyperbolicCayley (t • H)
    let E := (2 : K) • (H * H * (1 - t • H)⁻¹)
    hyperbolicChartAction g U - (U + (2 * t) • hyperbolicChartDiff U H) =
      t ^ 2 • ((hyperbolicChartDiff U E -
          (4 : K) • (hyperbolicChartDiff U H * hyperbolicChartDenom H U) -
          (2 * t) • (hyperbolicChartDiff U H * hyperbolicChartDenom E U)) *
        (hyperbolicChartDenom g U)⁻¹) := by
  intro g E
  have hg : g = 1 + (2 * t) • H + t ^ 2 • E := by
    simp only [g, E, smul_smul, mul_comm (t ^ 2) 2]; exact hyperbolicCayley_smul_eq t hdet
  have hD_eq : hyperbolicChartDenom g U =
      1 + (2 * t) • hyperbolicChartDenom H U + t ^ 2 • hyperbolicChartDenom E U := by
    rw [hg, hyperbolicChartDenom_add, hyperbolicChartDenom_add, hyperbolicChartDenom_one,
      hyperbolicChartDenom_smul, hyperbolicChartDenom_smul]
  have hN_sub : hyperbolicChartNumer g U - U * hyperbolicChartDenom g U =
      (2 * t) • hyperbolicChartDiff U H + t ^ 2 • hyperbolicChartDiff U E := by
    rw [hg, hyperbolicChartNumer_add, hyperbolicChartNumer_add, hyperbolicChartNumer_one,
      hyperbolicChartNumer_smul, hyperbolicChartNumer_smul, hyperbolicChartDenom_add,
      hyperbolicChartDenom_add, hyperbolicChartDenom_one, hyperbolicChartDenom_smul,
      hyperbolicChartDenom_smul, mul_add, mul_add, Matrix.mul_one, mul_smul_comm, mul_smul_comm,
      hyperbolicChartDiff_eq_numer_sub_mul_denom U H,
      hyperbolicChartDiff_eq_numer_sub_mul_denom U E, smul_sub, smul_sub]; abel
  have hnum : hyperbolicChartNumer g U -
      (U + (2 * t) • hyperbolicChartDiff U H) * hyperbolicChartDenom g U =
      t ^ 2 • (hyperbolicChartDiff U E -
        (4 : K) • (hyperbolicChartDiff U H * hyperbolicChartDenom H U) -
        (2 * t) • (hyperbolicChartDiff U H * hyperbolicChartDenom E U)) := by
    rw [add_mul, sub_add_eq_sub_sub, hN_sub, hD_eq]
    simp only [mul_add, Matrix.mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]
    ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sq]
    ring
  calc hyperbolicChartAction g U - (U + (2 * t) • hyperbolicChartDiff U H)
      = (hyperbolicChartNumer g U - (U + (2 * t) • hyperbolicChartDiff U H) *
          hyperbolicChartDenom g U) * (hyperbolicChartDenom g U)⁻¹ := by
        rw [sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hD, Matrix.mul_one,
          hyperbolicChartAction_def]
    _ = _ := by rw [hnum, smul_mul_assoc]

/-- The denominator-cleared polynomial Cayley transform `(1 + X • H) * adj(1 - X • H)`. -/
noncomputable def hyperbolicCayleyAdjPoly (H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) :
    Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (Polynomial K) :=
  (1 + (Polynomial.X : Polynomial K) • H.map Polynomial.C) *
    (1 - (Polynomial.X : Polynomial K) • H.map Polynomial.C).adjugate

/-- Definitional unfolding of `Matrix.hyperbolicCayleyAdjPoly`. -/
theorem hyperbolicCayleyAdjPoly_def (H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) :
    hyperbolicCayleyAdjPoly H = (1 + (Polynomial.X : Polynomial K) • H.map Polynomial.C) *
      (1 - (Polynomial.X : Polynomial K) • H.map Polynomial.C).adjugate := rfl

/-- Exact factorization
`hyperbolicCayleyAdjPoly H = det(1 - X H) • 1 + (2 X) • (H * adj(1 - X H))`. -/
theorem hyperbolicCayleyAdjPoly_eq (H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) :
    hyperbolicCayleyAdjPoly H =
      (1 - (Polynomial.X : Polynomial K) • H.map Polynomial.C).det • 1 +
        ((2 : Polynomial K) * Polynomial.X) • (H.map Polynomial.C *
          (1 - (Polynomial.X : Polynomial K) • H.map Polynomial.C).adjugate) := by
  have h1 : (1 : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (Polynomial K)) +
      (Polynomial.X : Polynomial K) • H.map Polynomial.C =
      (1 - (Polynomial.X : Polynomial K) • H.map Polynomial.C) +
        ((2 : Polynomial K) * Polynomial.X) • H.map Polynomial.C := by
    rw [sub_add_eq_add_sub, add_sub_assoc]; congr 1; rw [← sub_smul]; congr 1; ring
  rw [hyperbolicCayleyAdjPoly_def, h1, add_mul, Matrix.mul_adjugate, smul_mul_assoc]

/-- **Exact algebraic derivative of the polynomial Cayley chart numerator minus `U` times
denominator at `X = 0`**: every entry `(i, j)` has derivative `2 * hyperbolicChartDiff U H i j`. -/
theorem eval_zero_derivative_hyperbolicChart_cayleyPoly (U : Matrix (Fin h) (Fin h) K)
    (H : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) K) (i j : Fin h) :
    (Polynomial.derivative
      ((hyperbolicChartNumer (hyperbolicCayleyAdjPoly H) (U.map Polynomial.C) -
        U.map Polynomial.C *
          hyperbolicChartDenom (hyperbolicCayleyAdjPoly H) (U.map Polynomial.C)) i j)).eval 0 =
      2 * hyperbolicChartDiff U H i j := by
  let B : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (Polynomial K) :=
    1 - (Polynomial.X : Polynomial K) • H.map Polynomial.C
  let A : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) (Polynomial K) := H.map Polynomial.C * B.adjugate
  have hfact : hyperbolicChartNumer (hyperbolicCayleyAdjPoly H) (U.map Polynomial.C) -
      U.map Polynomial.C * hyperbolicChartDenom (hyperbolicCayleyAdjPoly H) (U.map Polynomial.C) =
      ((2 : Polynomial K) * Polynomial.X) • hyperbolicChartDiff (U.map Polynomial.C) A := by
    rw [hyperbolicCayleyAdjPoly_eq, hyperbolicChartNumer_add, hyperbolicChartNumer_smul,
      hyperbolicChartNumer_one, hyperbolicChartNumer_smul, hyperbolicChartDenom_add,
      hyperbolicChartDenom_smul, hyperbolicChartDenom_one, hyperbolicChartDenom_smul, mul_add,
      mul_smul_comm, Matrix.mul_one, mul_smul_comm,
      hyperbolicChartDiff_eq_numer_sub_mul_denom (U.map Polynomial.C) A, smul_sub]; abel
  have hA0 : A.map (Polynomial.evalRingHom 0) = H := by
    have hmul := (Polynomial.evalRingHom 0).mapMatrix.map_mul (H.map Polynomial.C) B.adjugate
    have hH0 : (Polynomial.evalRingHom 0).mapMatrix (H.map Polynomial.C) = H := by ext a b; simp
    have hB0 : (Polynomial.evalRingHom 0).mapMatrix B = 1 := by
      ext a b; by_cases hab : a = b <;> simp [B, hab, Matrix.one_apply]
    change (Polynomial.evalRingHom 0).mapMatrix A = H
    rw [show A = H.map Polynomial.C * B.adjugate from rfl, hmul, hH0, RingHom.map_adjugate, hB0,
      Matrix.adjugate_one, Matrix.mul_one]
  have hdiff0 : (hyperbolicChartDiff (U.map Polynomial.C) A i j).eval 0 =
      hyperbolicChartDiff U H i j := by
    have hA_eval (p q : Fin h ⊕ Fin h) : (A p q).eval 0 = H p q := by
      simpa using congrFun (congrFun hA0 p) q
    change (Polynomial.evalRingHom 0) (hyperbolicChartDiff (U.map Polynomial.C) A i j) = _
    simp only [hyperbolicChartDiff_def, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, of_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, map_apply, map_sub, map_add, map_sum,
      map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, hA_eval]
  rw [hfact, Matrix.smul_apply, smul_eq_mul, Polynomial.derivative_mul, Polynomial.derivative_mul]
  simp [hdiff0]

end InfinitesimalChartDiff

/-! ### 5. Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Non-vacuity witness for the Pfaffian spinor chart on `Fin 2` over `ℚ`. -/
theorem exists_bivectorExp_matrixBivector_repr_ne_zero :
    let b := Pi.basisFun ℚ (Fin 2)
    ∃ U : alternatingSubmodule (Fin 2) ℚ,
      b.ExteriorAlgebra.repr
        (ExteriorAlgebra.bivectorExp (ExteriorAlgebra.matrixBivector b U.1)) {0, 1} ≠ 0 := by
  let b := Pi.basisFun ℚ (Fin 2)
  refine ⟨⟨symplecticBlockDiag 1 ℚ, isAlternating_symplecticBlockDiag 1 ℚ⟩, ?_⟩
  have hrep := ExteriorAlgebra.repr_bivectorExp_matrixBivector_even b (symplecticBlockDiag 1 ℚ)
    (EvenFinset.pair (show (0 : Fin 2) < 1 by decide))
  rw [EvenFinset.val_pair, principalSubPfaffian_pair] at hrep
  rw [hrep]; simp [symplecticBlockDiag_apply]

/-- Non-vacuity witness for `Matrix.hyperbolicCayleySO` on `Fin 2` over `ℚ`. -/
theorem exists_hyperbolicCayleySO_ne_one :
    ∃ (H : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ) (hH : H ∈ hyperbolicOrthogonalLie ℚ 2)
      (hdet : IsUnit (1 - H).det), hyperbolicCayleySO hH hdet ≠ 1 := by
  let C : Matrix (Fin 2) (Fin 2) ℚ := symplecticBlockDiag 1 ℚ
  let H : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ := fromBlocks 0 0 C 0
  have hH : H ∈ hyperbolicOrthogonalLie ℚ 2 := mem_hyperbolicOrthogonalLie_iff.mpr
    ⟨by simp [H], isAlternating_zero, by simpa [H, C] using isAlternating_symplecticBlockDiag 1 ℚ⟩
  have hH2 : H * H = 0 := by simp [H, fromBlocks_multiply]
  have hdet : IsUnit (1 - H).det := by
    have h := congrArg Matrix.det
      (show (1 - H) * (1 + H) = 1 by rw [sub_mul, one_mul, mul_add, mul_one, hH2]; abel)
    rw [det_mul, det_one] at h
    exact ⟨⟨(1 - H).det, (1 + H).det, h, (mul_comm (1 + H).det (1 - H).det).trans h⟩, rfl⟩
  have hCayley : hyperbolicCayley H = 1 + (2 : ℚ) • H := by
    have h := hyperbolicCayley_smul_eq (1 : ℚ) (by simpa using hdet)
    rwa [one_smul, mul_one, one_pow, mul_one, hH2, Matrix.zero_mul, smul_zero, add_zero] at h
  refine ⟨H, hH, hdet, fun h1 ↦ ?_⟩
  have heval := congrArg
    (fun g : TauCeti.QuadraticMap.specialOrthogonalGroup (hyperbolicQuadraticForm ℚ 2) ↦
      (g : (Fin 2 ⊕ Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 ⊕ Fin 2 → ℚ)) (Pi.single (Sum.inl 1) 1) (Sum.inr 0)) h1
  simp only [coe_hyperbolicCayleySO_apply, Subgroup.coe_one, hCayley,
    Matrix.mulVec_single_one, col_apply] at heval
  have hC01 : H (Sum.inr 0) (Sum.inl 1) = 1 := by simp [H, C, symplecticBlockDiag_apply]
  change (1 + (2 : ℚ) • H) (Sum.inr 0) (Sum.inl 1) =
    (Pi.single (Sum.inl 1) (1 : ℚ) : Fin 2 ⊕ Fin 2 → ℚ) (Sum.inr 0) at heval
  simp [hC01] at heval

/-- Separation witness for `Matrix.hyperbolicOrthogonalLie`: `1 ∉ hyperbolicOrthogonalLie ℚ 2`. -/
theorem exists_notMem_hyperbolicOrthogonalLie :
    ∃ M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ, M ∉ hyperbolicOrthogonalLie ℚ 2 := by
  refine ⟨1, fun h1 ↦ ?_⟩
  have h := congrFun (congrFun (mem_hyperbolicOrthogonalLie_iff.mp h1).1 0) 0
  simp only [toBlocks₂₂, toBlocks₁₁, of_apply, Matrix.neg_apply, transpose_apply,
    Matrix.one_apply_eq] at h
  norm_num at h

/-- Non-vacuity witness for `Matrix.hyperbolicChartDiff` on `Fin 2` over `ℚ`. -/
theorem exists_hyperbolicChartDiff_ne_zero :
    ∃ (U : alternatingSubmodule (Fin 2) ℚ) (H : hyperbolicOrthogonalLie ℚ 2),
      hyperbolicChartDiff U.1 H.1 ≠ 0 := by
  let C : Matrix (Fin 2) (Fin 2) ℚ := symplecticBlockDiag 1 ℚ
  let H : hyperbolicOrthogonalLie ℚ 2 := ⟨fromBlocks 0 0 C 0, mem_hyperbolicOrthogonalLie_iff.mpr
    ⟨by simp, isAlternating_zero, by simpa [C] using isAlternating_symplecticBlockDiag 1 ℚ⟩⟩
  refine ⟨0, H, fun h0 ↦ ?_⟩
  have he := congrFun (congrFun h0 0) 1
  simp [hyperbolicChartDiff_def, toBlocks₂₁, H, C, symplecticBlockDiag_apply] at he

end Witnesses

end Matrix
