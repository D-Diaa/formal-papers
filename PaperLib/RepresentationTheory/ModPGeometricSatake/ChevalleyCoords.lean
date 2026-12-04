module

public import PaperLib.RepresentationTheory.ModPGeometricSatake.ChevalleyCollection
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.Algebra.Group.Hom.Rational
import TauCeti.Algebra.Lie.Sl2.Associative
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.OrderedProduct
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Triangular
import TauCeti.LinearAlgebra.Matrix.RaisesDegree
import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.WeightDegree
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# Integral primitivity of root operators and functorial coordinate extraction

For any valid Dynkin type `t`, Chevalley datum `D : ChevalleyDatum t ht`, and commutative ring `A`:
1. Integral primitivity of every root operator `E_γ` on `D.lattice`: there exist integer
   coefficients supported on weight-shift `γ` whose linear combination of matrix entries of `E_γ`
   equals `1`.
2. Uniqueness of ordered positive and negative root products over every commutative ring `A`.
3. Functorial coordinate extractors `peelRootCoords` and `extractTorusCoord` recovering positive,
   negative, and torus parameters from matrices over any commutative ring `A`.
-/

@[expose] public section

open CategoryTheory Multiplicative TensorProduct TauCeti.UniversalEnvelopingAlgebra

namespace TauCeti.DynkinType.ChevalleyDatum

universe v v'

attribute [local instance high] Algebra.toModule
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Part 1: Integral primitivity of root operators and uniqueness of ordered products -/

section Primitivity

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

private theorem not_pow_dvd_factorial {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    ¬ (p ^ n ∣ n.factorial) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [multiplicity_dvd_iff_le (Nat.factorial_ne_zero n), not_le]
  exact multiplicity_factorial_lt_of_ne_zero p hn.ne'

private theorem isCartanWeightVector_eq_zero_of_notMem_range {μ : Fin t.rank → ℤ} {v : D.carrier}
    (hv : IsCartanWeightVector (t.lieBasis ht).h D.representation μ v)
    (hnot : μ ∉ Set.range D.weight) : v = 0 :=
  hv.eq_zero_of_forall_ne (fun j => D.isCartanWeightVector_basis j)
    D.span_range_basis_eq_top (fun j hj => hnot ⟨j, hj⟩)

private theorem exists_weight_pos_at_simple (i : Fin t.rank) :
    ∃ j : Fin D.dim, 0 < D.weight j i := by
  have hne0 : ∃ j : Fin D.dim, D.weight j i ≠ 0 := by
    by_contra hall
    push Not at hall
    have hH0 :
        D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).h i)) = 0 := by
      ext v
      have hv : v ∈ Submodule.span ℚ (Set.range fun j => (D.basis j : D.carrier)) := by
        rw [D.span_range_basis_eq_top]; exact Submodule.mem_top
      induction hv using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨j, rfl⟩
        rw [(isCartanWeightVector_iff _ _).mp (D.isCartanWeightVector_basis j) i,
          hall j, Int.cast_zero, zero_smul, LinearMap.zero_apply]
      | zero => simp
      | add x y _ _ ihx ihy =>
          rw [map_add, ihx, ihy, LinearMap.zero_apply, LinearMap.zero_apply,
            LinearMap.zero_apply, add_zero]
      | smul a x _ ihx =>
          rw [map_smul, ihx, LinearMap.zero_apply, LinearMap.zero_apply, smul_zero]
    exact (D.isSl2Triple_representation_rootGenerator i).h_ne_zero hH0
  obtain ⟨j, hj⟩ := hne0
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · let wv : D.lattice := kostantWeylRestrict (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
      D.representation D.lattice D.representation_mem_lattice
      (D.isNilpotent_representation_rootGenerator (.inl i))
      (D.isNilpotent_representation_rootGenerator (.inr i)) (D.basis j)
    have hwv_ne : (wv : D.carrier) ≠ 0 := by
      intro h0
      have h1 : wv = 0 := Subtype.ext h0
      have h2 := (kostantWeylRestrict (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
        D.representation D.lattice D.representation_mem_lattice
        (D.isNilpotent_representation_rootGenerator (.inl i))
        (D.isNilpotent_representation_rootGenerator (.inr i))).injective
          (h1.trans (map_zero _).symm)
      exact D.basis.ne_zero j h2
    have hwt_wv : IsCartanWeightVector (t.lieBasis ht).h D.representation
        (D.weight j - D.weight j i • (fun k => t.cartanMatrix i k)) (wv : D.carrier) :=
      IsCartanWeightVector.kostantWeylRestrict
        (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation D.lattice
        D.representation_mem_lattice
        (D.isNilpotent_representation_rootGenerator (.inl i))
        (D.isNilpotent_representation_rootGenerator (.inr i))
        (D.isSl2Triple_representation_rootGenerator i) (c := i) (α := fun k => t.cartanMatrix i k)
        (fun k => by simpa only [LieAlgebra.Basis.rootGenerator_inl, Int.cast_smul_eq_zsmul] using
          t.lie_lieBasis_h_e ht i k)
        (fun k => by simpa only [LieAlgebra.Basis.rootGenerator_inr, Int.cast_smul_eq_zsmul,
          neg_smul] using t.lie_lieBasis_h_f ht i k)
        (D.isCartanWeightVector_basis j)
    have hmem : D.weight j - D.weight j i • (fun k => t.cartanMatrix i k) ∈ Set.range D.weight := by
      by_contra hnot
      exact hwv_ne (D.isCartanWeightVector_eq_zero_of_notMem_range hwt_wv hnot)
    obtain ⟨j', hj'⟩ := hmem
    refine ⟨j', ?_⟩
    have hi := congrFun hj' i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, t.cartanMatrix_apply_same i] at hi
    omega
  · exact ⟨j, hgt⟩

private theorem simple_root_operator_not_dvd_prime (i : Fin t.rank) {p : ℕ} (hp : p.Prime) :
    ¬ ∀ r s : Fin D.dim,
      (p : ℤ) ∣ LinearMap.toMatrix D.basis D.basis
        (kostantRootOperator (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
          D.representation D.lattice D.representation_mem_lattice (.inl i)) r s := by
  intro hdvd
  obtain ⟨jpos, hjpos⟩ := D.exists_weight_pos_at_simple i
  have hne : (Finset.univ : Finset (Fin D.dim)).Nonempty := ⟨jpos, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀max⟩ := Finset.exists_max_image Finset.univ (fun j => D.weight j i) hne
  have hpos : 0 < D.weight j₀ i := lt_of_lt_of_le hjpos (hj₀max jpos (Finset.mem_univ _))
  set n : ℕ := (D.weight j₀ i).toNat
  have hn_pos : 0 < n := by omega
  have hn_eq : (n : ℤ) = D.weight j₀ i := Int.toNat_of_nonneg hpos.le
  let E : Module.End ℚ D.carrier :=
    D.representation
      (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).rootGenerator (.inl i)))
  let F : Module.End ℚ D.carrier :=
    D.representation
      (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).rootGenerator (.inr i)))
  let H : Module.End ℚ D.carrier :=
    D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).h i))
  let E_int : Module.End ℤ D.lattice :=
    kostantRootOperator (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
      D.representation D.lattice D.representation_mem_lattice (.inl i)
  have hEv0 : E (D.basis j₀ : D.carrier) = 0 := by
    have hwtE : IsCartanWeightVector (t.lieBasis ht).h D.representation
        (D.weight j₀ + (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i))
        (E (D.basis j₀ : D.carrier)) := by
      refine (isCartanWeightVector_iff _ _).mpr fun k => ?_
      have hbr : ⁅(t.lieBasis ht).h k, (t.lieBasis ht).rootGenerator (.inl i)⁆ =
          (((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) k : ℤ) : ℚ) •
            (t.lieBasis ht).rootGenerator (.inl i) := by
        rw [← t.rootGeneratorWeight_inl_eq_root_simpleIndex ht i]
        exact t.lie_lieBasis_h_rootGenerator ht (.inl i) k
      have hcomm :
          D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).h k)) * E -
          E * D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).h k)) =
          (((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) k : ℤ) : ℚ) • E := by
        dsimp only [E]
        rw [← map_mul D.representation, ← map_mul D.representation,
          ← map_sub D.representation]
        change D.representation ⁅_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).h k),
          _root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).rootGenerator (.inl i))⁆ = _
        rw [← LieHom.map_lie, hbr, map_smul, map_smul]
      have h1 := congrArg (fun f : Module.End ℚ D.carrier => f (D.basis j₀ : D.carrier)) hcomm
      simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply] at h1
      rw [(isCartanWeightVector_iff _ _).mp (D.isCartanWeightVector_basis j₀) k, map_smul] at h1
      have h2 : D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ ((t.lieBasis ht).h k))
          (E (D.basis j₀ : D.carrier)) =
          (((t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) k : ℤ) : ℚ) •
            E (D.basis j₀ : D.carrier) +
          (D.weight j₀ k : ℚ) • E (D.basis j₀ : D.carrier) := eq_add_of_sub_eq h1
      rw [h2, ← add_smul, Pi.add_apply, Int.cast_add, add_comm]
    refine D.isCartanWeightVector_eq_zero_of_notMem_range hwtE ?_
    rintro ⟨j, hj⟩
    have hi := congrFun hj i
    have h2 : (t.simplyConnectedRootDatum ht).root (t.simpleIndex ht i) i = 2 := by simp
    rw [Pi.add_apply, h2] at hi
    have hmax := hj₀max j (Finset.mem_univ j)
    omega
  have hT := D.isSl2Triple_representation_rootGenerator i
  have hhf : H * F - F * H = -(2 • F) := hT.lie_h_f_nsmul
  have hef : E * F - F * E = H := hT.lie_e_f
  have hHv : H (D.basis j₀ : D.carrier) = (n : ℚ) • (D.basis j₀ : D.carrier) := by
    have := (isCartanWeightVector_iff _ _).mp (D.isCartanWeightVector_basis j₀) i
    simpa only [H, ← hn_eq, Int.cast_natCast] using this
  have hEF : ∀ k : ℕ, k < n →
      E ((Associative.dividedPower (k + 1) F) (D.basis j₀ : D.carrier)) =
        ((n - k : ℕ) : ℚ) • ((Associative.dividedPower k F) (D.basis j₀ : D.carrier)) := by
    intro k hk
    have h := congrArg (fun f : Module.End ℚ D.carrier => f (D.basis j₀ : D.carrier))
      (Sl2.e_mul_dividedPower_succ_f hef hhf k)
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply, hEv0,
      map_zero, zero_add] at h
    rw [h]
    have hk_apply : ((k : Module.End ℚ D.carrier)) (D.basis j₀ : D.carrier) =
        (k : ℚ) • (D.basis j₀ : D.carrier) := by
      change (k • (1 : Module.End ℚ D.carrier)) (D.basis j₀ : D.carrier) = _
      simp [Nat.cast_smul_eq_nsmul]
    rw [hHv, hk_apply, ← sub_smul, map_smul]
    congr 1
    have hsub : (n - k) + k = n := Nat.sub_add_cancel hk.le
    have hq : ((n - k : ℕ) : ℚ) + (k : ℚ) = (n : ℚ) := by exact_mod_cast hsub
    linarith
  have hEnFn : ∀ m : ℕ, m ≤ n →
      (E ^ m) ((Associative.dividedPower n F) (D.basis j₀ : D.carrier)) =
        (m.factorial : ℚ) • ((Associative.dividedPower (n - m) F) (D.basis j₀ : D.carrier)) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hmle : m ≤ n := by omega
      rw [pow_succ', mul_apply_eq_comp, ih hmle, map_smul]
      have hnm : n - m = (n - (m + 1)) + 1 := by omega
      rw [hnm, hEF (n - (m + 1)) (by omega), smul_smul]
      have hsub : n - (n - (m + 1)) = m + 1 := by omega
      rw [hsub, Nat.factorial_succ, Nat.cast_mul, mul_comm]
  have hEn_div : (E ^ n) ((Associative.dividedPower n F) (D.basis j₀ : D.carrier)) =
      (n.factorial : ℚ) • (D.basis j₀ : D.carrier) := by
    simpa [Nat.sub_self, Associative.dividedPower_zero] using hEnFn n le_rfl
  let w : D.lattice :=
    integralDividedPower F D.lattice n
      (fun _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem (t.lieBasis ht).rootGenerator
        (t.lieBasis ht).h D.representation D.representation_mem_lattice (.inr i) n hv)
      (D.basis j₀)
  have hw_coe : (w : D.carrier) = (Associative.dividedPower n F) (D.basis j₀ : D.carrier) :=
    coe_integralDividedPower_apply _ _ _ _ _
  have hEint_coe :
      ∀ k : ℕ, ∀ x : D.lattice, ((E_int ^ k) x : D.carrier) = (E ^ k) (x : D.carrier) := by
    intro k
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      have h1 : (E_int ((E_int ^ k) x) : D.carrier) = E (((E_int ^ k) x : D.lattice) : D.carrier) :=
        by
          dsimp only [E_int]
          rw [kostantRootOperator_def, coe_integralDividedPower_apply, Associative.dividedPower_one]
          rfl
      rw [h1, ih x]
  have hlat_eq : (E_int ^ n) w = (n.factorial : ℤ) • D.basis j₀ := by
    apply Subtype.ext
    rw [hEint_coe n w, hw_coe, hEn_div]
    simp [Nat.cast_smul_eq_nsmul]
  have hmat_pow : ∀ k : ℕ, ∀ r s : Fin D.dim,
      ((p : ℤ) ^ k) ∣ (LinearMap.toMatrix D.basis D.basis (E_int ^ k)) r s := by
    intro k
    induction k with
    | zero => intro r s; simp
    | succ k ih =>
      intro r s
      rw [pow_succ', pow_succ', LinearMap.toMatrix_mul, Matrix.mul_apply]
      refine Finset.dvd_sum fun m _ => ?_
      exact mul_dvd_mul (hdvd r m) (ih m s)
  have hcoord : D.basis.repr ((E_int ^ n) w) j₀ = (n.factorial : ℤ) := by
    rw [hlat_eq, map_zsmul, Finsupp.smul_apply, D.basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one]
  have hdvd_coord : (p : ℤ) ^ n ∣ D.basis.repr ((E_int ^ n) w) j₀ := by
    rw [← LinearMap.toMatrix_mulVec_repr D.basis D.basis (E_int ^ n) w, Matrix.mulVec, dotProduct]
    refine Finset.dvd_sum fun s _ => dvd_mul_of_dvd_left (hmat_pow n j₀ s) _
  rw [hcoord] at hdvd_coord
  exact not_pow_dvd_factorial hp hn_pos (Int.natCast_dvd_natCast.mp (by simpa using hdvd_coord))

/-- Integral primitivity of every root operator `E_γ` on `D.lattice`: there exist integer
coefficients `c r s` supported on pairs `(r, s)` with `D.weight r = D.weight s + root γ` such that
`∑ r, ∑ s, c r s * (toMatrix D.basis D.basis E_γ) r s = 1`. -/
theorem exists_coeff_sum_toMatrix_rootOperator_eq_one (γ : Fin t.numRoots) :
    ∃ c : Fin D.dim → Fin D.dim → ℤ,
      (∀ r s, D.weight r ≠ D.weight s + (t.simplyConnectedRootDatum ht).root γ → c r s = 0) ∧
      ∑ r, ∑ s, c r s * LinearMap.toMatrix D.basis D.basis
        (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h D.representation D.lattice
          (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
            D.representation_mem_lattice D.isNilpotent_representation_rootGenerator) γ)
        r s = 1 := by
  have hAll := kostantForm_chevalleySystem_smul_mem D.representation D.lattice
    D.representation_mem_lattice D.isNilpotent_representation_rootGenerator
  have hnotdvd : ∀ γ : Fin t.numRoots, ∀ p : ℕ, p.Prime →
      ¬ ∀ r s : Fin D.dim, (p : ℤ) ∣ LinearMap.toMatrix D.basis D.basis
        (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
          D.representation D.lattice hAll γ) r s := by
    intro γ
    induction γ using (t.rationalBase ht).induction_simple_reflect with
    | h₁ γ hγ =>
      obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hγ
      intro p hp hdvd
      apply D.simple_root_operator_not_dvd_prime i hp
      intro r s
      have heq : kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
          D.representation D.lattice hAll (t.simpleIndex ht i) =
          kostantRootOperator (t.lieBasis ht).rootGenerator (t.lieBasis ht).h
          D.representation D.lattice D.representation_mem_lattice (.inl i) := by
        ext x
        rw [kostantRootOperator_def, kostantRootOperator_def,
          coe_integralDividedPower_apply, coe_integralDividedPower_apply,
          Associative.dividedPower_one, Associative.dividedPower_one,
          t.chevalleySystem_simpleIndex ht i, LieAlgebra.Basis.rootGenerator_inl]
      rw [← heq]
      exact hdvd r s
    | h₂ γ α ih hα =>
      obtain ⟨i, rfl⟩ := exists_simpleIndex_eq_of_mem_support hα
      intro p hp hdvd
      apply ih p hp
      let P : D.lattice ≃ₗ[ℤ] D.lattice :=
        kostantWeylRestrict (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation
          D.lattice D.representation_mem_lattice
          (D.isNilpotent_representation_rootGenerator (.inl i))
          (D.isNilpotent_representation_rootGenerator (.inr i))
      let ε : ℤˣ := t.chevalleyWeylSign ht (t.simpleIndex ht i) γ
      have hconj : P.toLinearMap ∘ₗ
          kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
            D.representation D.lattice hAll γ ∘ₗ P.symm.toLinearMap =
          (ε : ℤ) • kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
            D.representation D.lattice hAll
            ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) γ) := by
        let A := Polynomial ℤ
        let δ := (t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) γ
        have hrel := congrArg (fun g : D.points A =>
          ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A))
          (D.weylElement_conj_rootSubgroupPoints i γ A (Polynomial.X : A))
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul] at hrel
        have hPmat : ((D.weylElement (t.simpleIndex ht i) A 1 :
            Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) =
            (LinearMap.toMatrix D.basis D.basis P.toLinearMap).map (Int.castRingHom A) := by
          rw [coe_weylElement_simpleIndex_one]
          change LinearMap.toMatrix (D.basis.baseChange A) (D.basis.baseChange A)
            (kostantWeylGL (t.lieBasis ht).rootGenerator (t.lieBasis ht).h D.representation
              D.lattice D.representation_mem_lattice
              (D.isNilpotent_representation_rootGenerator (.inl i))
              (D.isNilpotent_representation_rootGenerator (.inr i)) (CommAlgCat.of ℤ A)).val = _
          rw [kostantWeylGL_val, kostantWeylPoints_toLinearMap,
            Module.Basis.toMatrix_baseChange_baseChange]
          rfl
        have hPinv : ((((D.weylElement (t.simpleIndex ht i) A 1 :
            Matrix.GeneralLinearGroup (Fin D.dim) A)⁻¹ : Matrix.GeneralLinearGroup (Fin D.dim) A) :
            Matrix (Fin D.dim) (Fin D.dim) A)) =
            (LinearMap.toMatrix D.basis D.basis P.symm.toLinearMap).map (Int.castRingHom A) := by
          have hcomp : P.toLinearMap ∘ₗ P.symm.toLinearMap = LinearMap.id := by
            ext x; simp
          have hmul : (LinearMap.toMatrix D.basis D.basis P.toLinearMap).map (Int.castRingHom A) *
              (LinearMap.toMatrix D.basis D.basis P.symm.toLinearMap).map
                (Int.castRingHom A) = 1 := by
            rw [← Matrix.map_mul, ← LinearMap.toMatrix_comp D.basis D.basis D.basis,
              hcomp, LinearMap.toMatrix_id, Matrix.map_one _ (map_zero _) (map_one _)]
          rw [← hPmat] at hmul
          have hinv := congrArg (fun M =>
            ((((D.weylElement (t.simpleIndex ht i) A 1 :
              Matrix.GeneralLinearGroup (Fin D.dim) A)⁻¹ :
              Matrix.GeneralLinearGroup (Fin D.dim) A) :
              Matrix (Fin D.dim) (Fin D.dim) A)) * M) hmul
          have hcancel :
              ((((D.weylElement (t.simpleIndex ht i) A 1 :
                Matrix.GeneralLinearGroup (Fin D.dim) A)⁻¹ :
                Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A)) *
              ((D.weylElement (t.simpleIndex ht i) A 1 :
                Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) = 1 :=
            Units.inv_mul (D.weylElement (t.simpleIndex ht i) A 1 :
              Matrix.GeneralLinearGroup (Fin D.dim) A)
          simpa [← Matrix.mul_assoc, hcancel] using hinv.symm
        have hcoeff1 : ∀ (β : Fin t.numRoots) (c : ℤ) (r s : Fin D.dim),
            ((((D.rootSubgroupPoints β A (ofAdd ((c : A) * Polynomial.X)) :
                Matrix.GeneralLinearGroup (Fin D.dim) A) :
              Matrix (Fin D.dim) (Fin D.dim) A) r s).coeff 1) =
              c * LinearMap.toMatrix D.basis D.basis
                (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
                  D.representation D.lattice hAll β) r s := by
          intro β c r s
          set N := nilpotencyClass (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ
            (t.chevalleySystem ht β)))
          set Mβ : ℕ → Matrix (Fin D.dim) (Fin D.dim) ℤ := fun k =>
            LinearMap.toMatrix D.basis D.basis
              (integralDividedPower (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ
                (t.chevalleySystem ht β))) D.lattice k
                (fun _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem
                  (t.chevalleySystem ht) (t.lieBasis ht).h D.representation hAll β k hv))
          have hact : ∀ k < N + 2, ∀ j,
              integralDividedPower (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ
                (t.chevalleySystem ht β))) D.lattice k
                (fun _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem
                  (t.chevalleySystem ht) (t.lieBasis ht).h D.representation hAll β k hv)
                (D.basis j) = ∑ j', Mβ k j' j • D.basis j' := by
            intro k _ j; simp [Mβ, LinearMap.toMatrix_apply]
          have hmat : ((D.rootSubgroupPoints β A (ofAdd ((c : A) * Polynomial.X)) :
              Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) =
              ∑ k ∈ Finset.range (N + 2),
                ((c : A) * Polynomial.X) ^ k • (Mβ k).map (Int.cast : ℤ → A) := by
            rw [D.coe_rootSubgroupPoints,
              ← kostantRootSubgroupParam_chevalleySystem D.representation D.lattice
                D.representation_mem_lattice D.isNilpotent_representation_rootGenerator,
              basisMatrix_kostantRootSubgroupParam,
              kostantRootSubgroupMatrix_eq_sum (t.chevalleySystem ht) (t.lieBasis ht).h
                D.representation D.lattice hAll β
                (isNilpotent_apply_ι_chevalleySystem D.representation
                  D.isNilpotent_representation_rootGenerator β) D.basis (N + 2) Mβ (by omega) hact]
            simp only [MulEquiv.apply_symm_apply, toAdd_ofAdd]
          rw [hmat, Matrix.sum_apply, Polynomial.finsetSum_coeff]
          rw [Finset.sum_eq_single 1]
          · simp only [Matrix.smul_apply, Matrix.map_apply, pow_one, smul_eq_mul]
            rw [show ((c : Polynomial ℤ) * Polynomial.X) * ((Mβ 1 r s : ℤ) : Polynomial ℤ) =
                Polynomial.C (c * Mβ 1 r s) * Polynomial.X by
              rw [map_mul, show Polynomial.C c = (c : Polynomial ℤ) from map_intCast Polynomial.C c,
                show Polynomial.C (Mβ 1 r s) = (Mβ 1 r s : Polynomial ℤ) from
                  map_intCast Polynomial.C _]
              ring]
            simp [Mβ, kostantRootOperator_def]
          · intro k _ hk1
            simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
            rw [mul_pow, mul_right_comm, ← Int.cast_pow, ← Int.cast_mul,
              Polynomial.coeff_intCast_mul, Polynomial.coeff_X_pow]
            simp [hk1.symm]
          · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1
        apply (LinearMap.toMatrix D.basis D.basis).injective
        refine Matrix.ext fun r s => ?_
        rw [LinearMap.toMatrix_comp D.basis D.basis D.basis,
          LinearMap.toMatrix_comp D.basis D.basis D.basis, ← Matrix.mul_assoc,
          map_smul, Matrix.smul_apply, smul_eq_mul]
        have hentry := congrArg (fun M : Matrix (Fin D.dim) (Fin D.dim) A => (M r s).coeff 1) hrel
        rw [hPmat, hPinv] at hentry
        have hrhs := hcoeff1 δ (ε : ℤ) r s
        rw [hrhs] at hentry
        change (((LinearMap.toMatrix D.basis D.basis P.toLinearMap *
            LinearMap.toMatrix D.basis D.basis
              (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
                D.representation D.lattice hAll γ)) *
            LinearMap.toMatrix D.basis D.basis P.symm.toLinearMap) r s) =
          (ε : ℤ) * LinearMap.toMatrix D.basis D.basis
            (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
              D.representation D.lattice hAll δ) r s
        rw [← hentry]
        simp only [Matrix.mul_apply, Matrix.map_apply, eq_intCast]
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Polynomial.coeff_mul_intCast]
        congr 1
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Polynomial.coeff_intCast_mul]
        congr 1
        have h1 := hcoeff1 γ 1 b a
        simp only [Int.cast_one, one_mul] at h1
        exact h1.symm
      have hconj' : kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
          D.representation D.lattice hAll γ =
          (ε : ℤ) • (P.symm.toLinearMap ∘ₗ
            kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
              D.representation D.lattice hAll
              ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) γ) ∘ₗ
            P.toLinearMap) := by
        ext x
        have h1 := congrArg (fun f : D.lattice →ₗ[ℤ] D.lattice => P.symm (f (P x))) hconj
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
          LinearMap.smul_apply, map_zsmul] at h1
        exact congrArg Subtype.val h1
      intro r s
      rw [hconj', map_smul, Matrix.smul_apply, zsmul_eq_mul,
        LinearMap.toMatrix_comp D.basis D.basis D.basis,
        LinearMap.toMatrix_comp D.basis D.basis D.basis]
      apply dvd_mul_of_dvd_right
      rw [Matrix.mul_apply]
      refine Finset.dvd_sum fun a _ => dvd_mul_of_dvd_right ?_ _
      rw [Matrix.mul_apply]
      refine Finset.dvd_sum fun b _ => dvd_mul_of_dvd_left ?_ _
      simpa only [reflectionPerm_rationalRootSystem] using hdvd a b
  let M : Matrix (Fin D.dim) (Fin D.dim) ℤ :=
    LinearMap.toMatrix D.basis D.basis
      (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
        D.representation D.lattice hAll γ)
  let I : Ideal ℤ := Ideal.span (Set.range fun p : Fin D.dim × Fin D.dim => M p.1 p.2)
  have hI_top : I = ⊤ := by
    obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal I
    have hg_unit : IsUnit g := by
      by_contra hnu
      by_cases hg0 : g = 0
      · apply hnotdvd γ 2 Nat.prime_two
        intro r s
        have hmem : M r s ∈ Ideal.span {g} := by
          have : M r s ∈ I := Ideal.subset_span ⟨(r, s), rfl⟩
          rwa [hg] at this
        rw [hg0, Ideal.span_singleton_zero, Ideal.mem_bot] at hmem
        change (2 : ℤ) ∣ M r s
        rw [hmem]; exact dvd_zero _
      · have hne1 : g.natAbs ≠ 1 := fun h1 => hnu (Int.isUnit_iff_natAbs_eq.mpr h1)
        set p := g.natAbs.minFac
        have hp : p.Prime := Nat.minFac_prime hne1
        have hpg : (p : ℤ) ∣ g := Int.natCast_dvd.mpr (Nat.minFac_dvd g.natAbs)
        apply hnotdvd γ p hp
        intro r s
        have hmem : M r s ∈ Ideal.span {g} := by
          have : M r s ∈ I := Ideal.subset_span ⟨(r, s), rfl⟩
          rwa [hg] at this
        rw [Ideal.mem_span_singleton] at hmem
        exact hpg.trans hmem
    rw [hg, Ideal.span_singleton_eq_top]
    exact hg_unit
  have h1 : (1 : ℤ) ∈ I := hI_top ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at h1
  obtain ⟨f, hf⟩ := h1
  classical
  refine ⟨fun r s => if D.weight r = D.weight s + (t.simplyConnectedRootDatum ht).root γ then
      f (r, s) else 0,
    fun r s hne => by simp [hne], ?_⟩
  rw [← Fintype.sum_prod_type']
  rw [← hf]
  refine Finset.sum_congr rfl fun ⟨r, s⟩ _ => ?_
  dsimp only
  split_ifs with hwt
  · dsimp only [M]; rw [smul_eq_mul]
  · simp only [zero_mul, smul_eq_mul]
    have hM0 : M r s = 0 := by
      rw [show M r s = D.basis.repr
        (integralDividedPower (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ
          (t.chevalleySystem ht γ))) D.lattice 1
          (fun _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem
            (t.chevalleySystem ht) (t.lieBasis ht).h D.representation hAll γ 1 hv)
          (D.basis s)) r by simp [M, LinearMap.toMatrix_apply, kostantRootOperator_def]]
      exact repr_integralDividedPower_eq_zero_of_weight_ne (t.chevalleySystem ht) (t.lieBasis ht).h
        D.representation D.lattice hAll D.basis D.weight D.isCartanWeightVector_basis
        (fun k => t.lie_lieBasis_h_chevalleySystem ht γ k) (by simpa using hwt)
    rw [hM0, mul_zero]

/-- For ANY Chevalley datum `D`, ANY root `γ`, and ANY commutative ring `A`, the base-changed root
operator `E_γ` is faithful on scalars. -/
theorem smul_baseChange_kostantRootOperator_eq_zero_iff (γ : Fin t.numRoots)
    (A : Type v) [CommRing A] (c : A) :
    c • (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h D.representation D.lattice
        (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
          D.representation_mem_lattice D.isNilpotent_representation_rootGenerator)
        γ).baseChange A = 0 ↔ c = 0 := by
  constructor
  · intro hc
    obtain ⟨coeff, _, hsum⟩ := D.exists_coeff_sum_toMatrix_rootOperator_eq_one γ
    have hmat := congrArg (LinearMap.toMatrix (D.basis.baseChange A) (D.basis.baseChange A)) hc
    rw [map_smul, map_zero, Module.Basis.toMatrix_baseChange_baseChange] at hmat
    have hsumA : ∑ r, ∑ s, (coeff r s : A) *
        (c * ((LinearMap.toMatrix D.basis D.basis
          (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h D.representation D.lattice
            (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
              D.representation_mem_lattice D.isNilpotent_representation_rootGenerator)
            γ) r s : ℤ) : A)) = 0 := by
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_
      have hrs := congrFun (congrFun hmat r) s
      simp only [Matrix.smul_apply, Matrix.map_apply, eq_intCast, smul_eq_mul,
        Matrix.zero_apply] at hrs
      rw [hrs, mul_zero]
    have hfactor : ∑ r, ∑ s, (coeff r s : A) *
        (c * ((LinearMap.toMatrix D.basis D.basis
          (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h D.representation D.lattice
            (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
              D.representation_mem_lattice D.isNilpotent_representation_rootGenerator)
            γ) r s : ℤ) : A)) = c * (1 : A) := by
      have h1 : (1 : A) = ((∑ r, ∑ s, coeff r s * LinearMap.toMatrix D.basis D.basis
          (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h D.representation D.lattice
            (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
              D.representation_mem_lattice D.isNilpotent_representation_rootGenerator)
            γ) r s : ℤ) : A) := by rw [hsum, Int.cast_one]
      rw [h1]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [hfactor, mul_one] at hsumA
    exact hsumA
  · rintro rfl; simp

/-- **Uniqueness of ordered positive-root products for ANY Chevalley datum `D` and ANY commutative
ring `A`.** -/
theorem list_prod_map_rootSubgroupPoints_pos_inj (A : Type v) [CommRing A]
    {l : List (Fin t.numRoots)} (hl : l.Nodup)
    (hpos : ∀ γ ∈ l, γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht))
    {u v : Fin t.numRoots → A} :
    (l.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod =
      (l.map fun γ => D.rootSubgroupPoints γ A (ofAdd (v γ))).prod ↔ ∀ γ ∈ l, u γ = v γ := by
  obtain ⟨n, degree, hn, hdegree⟩ := (t.weightDegree ht).exists_pos_nat_mul_eq_intCast
  have hposdegree (γ : Fin t.numRoots) (hγ : γ ∈ l) :
      0 < degree ((t.simplyConnectedRootDatum ht).root γ) := by
    have h := mul_pos (Nat.cast_pos.mpr hn : (0 : ℚ) < n)
      (t.weightDegree_root_pos ht (hpos γ hγ))
    rw [hdegree] at h; exact_mod_cast h
  have hnative := list_prod_map_kostantRootSubgroupParam_inj
    (t.chevalleySystem ht) (t.lieBasis ht).h D.representation D.lattice
    (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
      D.representation_mem_lattice D.isNilpotent_representation_rootGenerator)
    (isNilpotent_apply_ι_chevalleySystem D.representation
      D.isNilpotent_representation_rootGenerator)
    (b := D.basis) (wt := D.weight) (α := (t.simplyConnectedRootDatum ht).root)
    (degree := degree) A D.isCartanWeightVector_basis
    (hl.map (t.simplyConnectedRootDatum ht).root.injective)
    (fun γ _ => t.lie_lieBasis_h_chevalleySystem ht γ)
    hposdegree
    (fun γ _ c hc => (D.smul_baseChange_kostantRootOperator_eq_zero_iff γ A c).mp hc)
    (u := u) (v := v)
  simp only [kostantRootSubgroupParam_chevalleySystem D.representation D.lattice
    D.representation_mem_lattice D.isNilpotent_representation_rootGenerator] at hnative
  constructor
  · intro huv
    apply hnative.mp
    apply Units.map_injective (f := (LinearMap.toMatrixAlgEquiv
      (D.basis.baseChange A)).toMulEquiv.toMonoidHom)
      (LinearMap.toMatrixAlgEquiv (D.basis.baseChange A)).injective
    have hmat := congrArg (D.points A).subtype huv
    simpa only [map_list_prod, List.map_map, Function.comp_def, Subgroup.subtype_apply,
      ChevalleyDatum.coe_rootSubgroupPoints, MulEquiv.toMonoidHom_eq_coe] using hmat
  · intro huv
    exact congrArg List.prod (List.map_congr_left fun γ hγ => by rw [huv γ hγ])

/-- **Uniqueness of ordered negative-root products for ANY Chevalley datum `D` and ANY commutative
ring `A`.** -/
theorem list_prod_map_rootSubgroupPoints_neg_inj (A : Type v) [CommRing A]
    {l : List (Fin t.numRoots)} (hl : l.Nodup)
    (hneg : ∀ γ ∈ l, γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht))
    {u v : Fin t.numRoots → A} :
    (l.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod =
      (l.map fun γ => D.rootSubgroupPoints γ A (ofAdd (v γ))).prod ↔ ∀ γ ∈ l, u γ = v γ := by
  obtain ⟨n, degree, hn, hdegree⟩ := (t.weightDegree ht).exists_pos_nat_mul_eq_intCast
  have hnegdegree (γ : Fin t.numRoots) (hγ : γ ∈ l) :
      0 < (-degree) ((t.simplyConnectedRootDatum ht).root γ) := by
    have h := mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hn : (0 : ℚ) < n)
      (t.weightDegree_root_neg ht (hneg γ hγ))
    rw [hdegree] at h
    have hlt : degree ((t.simplyConnectedRootDatum ht).root γ) < 0 := by exact_mod_cast h
    simp only [AddMonoidHom.neg_apply]; omega
  have hnative := list_prod_map_kostantRootSubgroupParam_inj
    (t.chevalleySystem ht) (t.lieBasis ht).h D.representation D.lattice
    (kostantForm_chevalleySystem_smul_mem D.representation D.lattice
      D.representation_mem_lattice D.isNilpotent_representation_rootGenerator)
    (isNilpotent_apply_ι_chevalleySystem D.representation
      D.isNilpotent_representation_rootGenerator)
    (b := D.basis) (wt := D.weight) (α := (t.simplyConnectedRootDatum ht).root)
    (degree := -degree) A D.isCartanWeightVector_basis
    (hl.map (t.simplyConnectedRootDatum ht).root.injective)
    (fun γ _ => t.lie_lieBasis_h_chevalleySystem ht γ)
    hnegdegree
    (fun γ _ c hc => (D.smul_baseChange_kostantRootOperator_eq_zero_iff γ A c).mp hc)
    (u := u) (v := v)
  simp only [kostantRootSubgroupParam_chevalleySystem D.representation D.lattice
    D.representation_mem_lattice D.isNilpotent_representation_rootGenerator] at hnative
  constructor
  · intro huv
    apply hnative.mp
    apply Units.map_injective (f := (LinearMap.toMatrixAlgEquiv
      (D.basis.baseChange A)).toMulEquiv.toMonoidHom)
      (LinearMap.toMatrixAlgEquiv (D.basis.baseChange A)).injective
    have hmat := congrArg (D.points A).subtype huv
    simpa only [map_list_prod, List.map_map, Function.comp_def, Subgroup.subtype_apply,
      ChevalleyDatum.coe_rootSubgroupPoints, MulEquiv.toMonoidHom_eq_coe] using hmat
  · intro huv
    exact congrArg List.prod (List.map_congr_left fun γ hγ => by rw [huv γ hγ])

end Primitivity

/-! ### Part 2: Functorial coordinate extraction for positive, negative, and torus factors -/

section Extraction

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)

/-- Linear functional extracting the degree-1 root coordinate of `γ` from a matrix over `A`. -/
noncomputable def rootLinearFunctional (γ : Fin t.numRoots) {A : Type v} [CommRing A]
    (M : Matrix (Fin D.dim) (Fin D.dim) A) : A :=
  ∑ r, ∑ s, ((D.exists_coeff_sum_toMatrix_rootOperator_eq_one γ).choose r s : A) * M r s

theorem map_rootLinearFunctional {A : Type v} {B : Type v'} [CommRing A] [CommRing B]
    (φ : A →+* B) (γ : Fin t.numRoots) (M : Matrix (Fin D.dim) (Fin D.dim) A) :
    φ (D.rootLinearFunctional γ M) = D.rootLinearFunctional γ (M.map φ) := by
  simp only [rootLinearFunctional, map_sum, map_mul, map_intCast, Matrix.map_apply]

/-- Recursive peeling extractor along a list of roots `l`: peels off `x_γ(-λ_γ(M))` at each step. -/
noncomputable def peelRootCoords {A : Type v} [CommRing A] :
    List (Fin t.numRoots) → Matrix (Fin D.dim) (Fin D.dim) A → Fin t.numRoots → A
  | [], _, _ => 0
  | γ :: l, M, δ =>
      let u := D.rootLinearFunctional γ M
      if δ = γ then u
      else peelRootCoords l
        ((((D.rootSubgroupPoints γ A (ofAdd (-u)) :
            Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A)) * M) δ

theorem map_peelRootCoords {A : Type v} {B : Type v'} [CommRing A] [CommRing B]
    (φ : A →+* B) (l : List (Fin t.numRoots)) (M : Matrix (Fin D.dim) (Fin D.dim) A)
    (δ : Fin t.numRoots) :
    φ (D.peelRootCoords l M δ) = D.peelRootCoords l (M.map φ) δ := by
  induction l generalizing M with
  | nil => simp [peelRootCoords]
  | cons γ l ih =>
    simp only [peelRootCoords]
    split_ifs with h
    · exact D.map_rootLinearFunctional φ γ M
    · rw [ih, Matrix.map_mul, ← D.map_rootLinearFunctional φ γ M]
      congr 2
      have hmap := congrArg (fun g : D.points B =>
        ((g : Matrix.GeneralLinearGroup (Fin D.dim) B) : Matrix (Fin D.dim) (Fin D.dim) B))
        (D.map_rootSubgroupPoints φ γ (ofAdd (-D.rootLinearFunctional γ M)))
      rw [GeneralLinear.IntegralPointsPresentation.coe_map] at hmap
      ext r s
      have hmap_rs := congrArg (fun N : Matrix (Fin D.dim) (Fin D.dim) B => N r s) hmap
      simpa only [Matrix.map_apply, Matrix.GeneralLinearGroup.map_apply,
        toAdd_ofAdd, map_neg] using hmap_rs

/-- On a product `∏_{γ ∈ l} x_γ(u γ)` where `l` is sorted in nondecreasing order of `degree`,
`peelRootCoords l` recovers `u δ` for every `δ ∈ l`. -/
theorem peelRootCoords_list_prod {A : Type v} [CommRing A]
    (degree : (Fin t.rank → ℤ) →+ ℤ)
    {l : List (Fin t.numRoots)} (hl : l.Nodup)
    (hpos : ∀ γ ∈ l, 0 < degree ((t.simplyConnectedRootDatum ht).root γ))
    (hsorted : l.Pairwise fun α β =>
      degree ((t.simplyConnectedRootDatum ht).root α) ≤
        degree ((t.simplyConnectedRootDatum ht).root β))
    (u : Fin t.numRoots → A) :
    ∀ δ ∈ l,
      D.peelRootCoords l
        ((((l.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod :
            Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A)) δ =
        u δ := by
  have hAll := kostantForm_chevalleySystem_smul_mem D.representation D.lattice
    D.representation_mem_lattice D.isNilpotent_representation_rootGenerator
  have hX (γ : Fin t.numRoots) (hγ : 0 < degree ((t.simplyConnectedRootDatum ht).root γ)) (a : A) :
      Matrix.RaisesDegree (degree ∘ D.weight)
        (degree ((t.simplyConnectedRootDatum ht).root γ) + 1)
        (((D.rootSubgroupPoints γ A (ofAdd a) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
            Matrix (Fin D.dim) (Fin D.dim) A) - 1 -
          a • (LinearMap.toMatrix D.basis D.basis
            (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
              D.representation D.lattice hAll γ)).map (Int.cast : ℤ → A)) := by
    set N := nilpotencyClass (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ
      (t.chevalleySystem ht γ)))
    set Mγ : ℕ → Matrix (Fin D.dim) (Fin D.dim) ℤ := fun k =>
      LinearMap.toMatrix D.basis D.basis
        (integralDividedPower (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ
          (t.chevalleySystem ht γ))) D.lattice k
          (fun _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem
            (t.chevalleySystem ht) (t.lieBasis ht).h D.representation hAll γ k hv))
    have hact : ∀ k < N + 2, ∀ s,
        integralDividedPower (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ
          (t.chevalleySystem ht γ))) D.lattice k
          (fun _ hv => dividedPower_apply_mem_of_kostantForm_apply_mem
            (t.chevalleySystem ht) (t.lieBasis ht).h D.representation hAll γ k hv)
          (D.basis s) = ∑ r, Mγ k r s • D.basis r := by
      intro k _ s; simp [Mγ, LinearMap.toMatrix_apply]
    have hmat : ((D.rootSubgroupPoints γ A (ofAdd a) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
        Matrix (Fin D.dim) (Fin D.dim) A) =
        ∑ k ∈ Finset.range (N + 2), a ^ k • (Mγ k).map (Int.cast : ℤ → A) := by
      rw [D.coe_rootSubgroupPoints,
        ← kostantRootSubgroupParam_chevalleySystem D.representation D.lattice
          D.representation_mem_lattice D.isNilpotent_representation_rootGenerator,
        basisMatrix_kostantRootSubgroupParam,
        kostantRootSubgroupMatrix_eq_sum (t.chevalleySystem ht) (t.lieBasis ht).h
          D.representation D.lattice hAll γ
          (isNilpotent_apply_ι_chevalleySystem D.representation
            D.isNilpotent_representation_rootGenerator γ) D.basis (N + 2) Mγ (by omega) hact]
      simp only [MulEquiv.apply_symm_apply, toAdd_ofAdd]
    rw [hmat, Finset.sum_range_succ', Finset.sum_range_succ']
    have hM0 : Mγ 0 = 1 := by simp [Mγ, integralDividedPower_zero, LinearMap.toMatrix_one]
    have hM1 : Mγ 1 = LinearMap.toMatrix D.basis D.basis
        (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
          D.representation D.lattice hAll γ) := by rw [kostantRootOperator_def]
    simp only [zero_add, pow_zero, pow_one, one_smul, hM0, hM1,
      Matrix.map_one Int.cast Int.cast_zero Int.cast_one, add_sub_cancel_right]
    refine Matrix.RaisesDegree.sum fun k _ => Matrix.RaisesDegree.smul ?_ _
    rw [Matrix.raisesDegree_iff]
    intro r s hrs
    have hrs' : Mγ (k + 1 + 1) r s ≠ 0 := fun h0 => hrs (by simp [h0])
    have hwt : D.weight r = D.weight s + (k + 1 + 1) • (t.simplyConnectedRootDatum ht).root γ := by
      by_contra hne
      apply hrs'
      rw [show Mγ (k + 1 + 1) r s = D.basis.repr (integralDividedPower
        (D.representation (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht γ)))
        D.lattice (k + 1 + 1) _ (D.basis s)) r by simp [Mγ, LinearMap.toMatrix_apply]]
      exact repr_integralDividedPower_eq_zero_of_weight_ne (t.chevalleySystem ht) (t.lieBasis ht).h
        D.representation D.lattice hAll D.basis D.weight D.isCartanWeightVector_basis
        (fun j => t.lie_lieBasis_h_chevalleySystem ht γ j) hne
    simp only [Function.comp_apply]
    rw [hwt, map_add, map_nsmul, nsmul_eq_mul]
    push_cast
    nlinarith
  have hprod_approx : ∀ (m : List (Fin t.numRoots)) (d : ℤ), 0 < d →
      (∀ β ∈ m, d ≤ degree ((t.simplyConnectedRootDatum ht).root β)) →
      Matrix.RaisesDegree (degree ∘ D.weight) (d + 1)
        ((((m.map fun β => D.rootSubgroupPoints β A (ofAdd (u β))).prod :
            Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) - 1 -
          (m.map fun β => u β • (LinearMap.toMatrix D.basis D.basis
            (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
              D.representation D.lattice hAll β)).map (Int.cast : ℤ → A)).sum) := by
    intro m d hd hm
    induction m with
    | nil => simp [Matrix.raisesDegree_zero]
    | cons β m ih =>
      have hβd : d ≤ degree ((t.simplyConnectedRootDatum ht).root β) := hm β List.mem_cons_self
      have hmd : ∀ β' ∈ m, d ≤ degree ((t.simplyConnectedRootDatum ht).root β') :=
        fun β' h => hm β' (List.mem_cons_of_mem _ h)
      set P1 : Matrix (Fin D.dim) (Fin D.dim) A :=
        ((D.rootSubgroupPoints β A (ofAdd (u β)) : Matrix.GeneralLinearGroup (Fin D.dim) A) :
          Matrix (Fin D.dim) (Fin D.dim) A)
      set P2 : Matrix (Fin D.dim) (Fin D.dim) A :=
        (((m.map fun β' => D.rootSubgroupPoints β' A (ofAdd (u β'))).prod :
          Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A)
      set X1 : Matrix (Fin D.dim) (Fin D.dim) A :=
        u β • (LinearMap.toMatrix D.basis D.basis
          (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
            D.representation D.lattice hAll β)).map (Int.cast : ℤ → A)
      set X2 : Matrix (Fin D.dim) (Fin D.dim) A :=
        (m.map fun β' => u β' • (LinearMap.toMatrix D.basis D.basis
          (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
            D.representation D.lattice hAll β')).map (Int.cast : ℤ → A)).sum
      set R1 := P1 - 1 - X1
      set R2 := P2 - 1 - X2
      have hR1 : Matrix.RaisesDegree (degree ∘ D.weight) (d + 1) R1 :=
        (hX β (by omega) (u β)).mono (by omega)
      have hR2 : Matrix.RaisesDegree (degree ∘ D.weight) (d + 1) R2 := ih hmd
      have hX_deg (β' : Fin t.numRoots)
          (hβ' : d ≤ degree ((t.simplyConnectedRootDatum ht).root β')) :
          Matrix.RaisesDegree (degree ∘ D.weight) d
            (u β' • (LinearMap.toMatrix D.basis D.basis
              (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
                D.representation D.lattice hAll β')).map (Int.cast : ℤ → A)) := by
        refine Matrix.RaisesDegree.smul ?_ _
        rw [Matrix.raisesDegree_iff]
        intro r s hrs
        have hne0 : LinearMap.toMatrix D.basis D.basis
            (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
              D.representation D.lattice hAll β') r s ≠ 0 := fun h0 => hrs (by simp [h0])
        have hwt : D.weight r = D.weight s + (t.simplyConnectedRootDatum ht).root β' := by
          by_contra hne
          apply hne0
          rw [show LinearMap.toMatrix D.basis D.basis (kostantRootOperator _ _ _ _ hAll β') r s =
            D.basis.repr (integralDividedPower (D.representation
              (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht β')))
              D.lattice 1 _ (D.basis s)) r by
            simp [LinearMap.toMatrix_apply, kostantRootOperator_def]]
          exact repr_integralDividedPower_eq_zero_of_weight_ne (t.chevalleySystem ht)
            (t.lieBasis ht).h D.representation D.lattice hAll D.basis D.weight
            D.isCartanWeightVector_basis (fun j => t.lie_lieBasis_h_chevalleySystem ht β' j)
            (by simpa using hne)
        simp only [Function.comp_apply, hwt, map_add]; omega
      have hX1_deg : Matrix.RaisesDegree (degree ∘ D.weight) d X1 := hX_deg β hβd
      have hX2_deg : Matrix.RaisesDegree (degree ∘ D.weight) d X2 := by
        have hsum_deg : ∀ m' : List (Fin t.numRoots),
            (∀ β' ∈ m', d ≤ degree ((t.simplyConnectedRootDatum ht).root β')) →
            Matrix.RaisesDegree (degree ∘ D.weight) d
              (m'.map fun β' => u β' • (LinearMap.toMatrix D.basis D.basis
                (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
                  D.representation D.lattice hAll β')).map (Int.cast : ℤ → A)).sum := by
          intro m'
          induction m' with
          | nil => intro _; simp [Matrix.raisesDegree_zero]
          | cons a l' ih' =>
            intro hl'
            simp only [List.map_cons, List.sum_cons]
            exact Matrix.RaisesDegree.add
              (hX_deg a (hl' a List.mem_cons_self))
              (ih' (fun x hx => hl' x (List.mem_cons_of_mem _ hx)))
        exact hsum_deg m hmd
      have hdecomp : P1 * P2 - 1 - (X1 + X2) =
          R1 + R2 + (X1 + R1) * (X2 + R2) := by
        have hP1 : P1 = 1 + X1 + R1 := by simp [R1]
        have hP2 : P2 = 1 + X2 + R2 := by simp [R2]
        rw [hP1, hP2]; noncomm_ring
      change Matrix.RaisesDegree (degree ∘ D.weight) (d + 1) (P1 * P2 - 1 - (X1 + X2))
      rw [hdecomp]
      refine Matrix.RaisesDegree.add (Matrix.RaisesDegree.add hR1 hR2) ?_
      have hmul := Matrix.RaisesDegree.mul
        (Matrix.RaisesDegree.add hX1_deg (hR1.mono (by omega)))
        (Matrix.RaisesDegree.add hX2_deg (hR2.mono (by omega)))
      exact hmul.mono (by omega)
  induction l with
  | nil => intro δ hδ; simp at hδ
  | cons γ l ih =>
    rw [List.nodup_cons] at hl
    rw [List.pairwise_cons] at hsorted
    set M : Matrix (Fin D.dim) (Fin D.dim) A :=
      ((((γ :: l).map fun β => D.rootSubgroupPoints β A (ofAdd (u β))).prod :
        Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A)
    have hγpos : 0 < degree ((t.simplyConnectedRootDatum ht).root γ) := hpos γ List.mem_cons_self
    have happrox := hprod_approx (γ :: l) (degree ((t.simplyConnectedRootDatum ht).root γ)) hγpos
      (fun β hβ => by
        rcases List.mem_cons.mp hβ with rfl | hβl
        · exact le_rfl
        · exact hsorted.1 β hβl)
    have hcoeff_spec := (D.exists_coeff_sum_toMatrix_rootOperator_eq_one γ).choose_spec
    have hlin : D.rootLinearFunctional γ M = u γ := by
      have hentry : ∀ r s : Fin D.dim,
          D.weight r = D.weight s + (t.simplyConnectedRootDatum ht).root γ →
          M r s = u γ * ((LinearMap.toMatrix D.basis D.basis
            (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
              D.representation D.lattice hAll γ) r s : ℤ) : A) := by
        intro r s hwt
        have hR0 : (M - 1 - ((γ :: l).map fun β => u β • (LinearMap.toMatrix D.basis D.basis
            (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
              D.representation D.lattice hAll β)).map (Int.cast : ℤ → A)).sum) r s = 0 := by
          by_contra hne0
          have hge := (Matrix.raisesDegree_iff.mp happrox) r s hne0
          simp only [Function.comp_apply, hwt, map_add] at hge
          omega
        have h10 : (1 : Matrix (Fin D.dim) (Fin D.dim) A) r s = 0 := by
          apply Matrix.one_apply_ne
          intro hrs
          subst hrs
          have h0 : (t.simplyConnectedRootDatum ht).root γ = 0 := by
            have := congrArg (fun x => x - D.weight r) hwt
            simpa using this.symm
          rw [h0, map_zero] at hγpos
          exact lt_irrefl _ hγpos
        have hsum_l : ((l.map fun β => u β • (LinearMap.toMatrix D.basis D.basis
            (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
              D.representation D.lattice hAll β)).map (Int.cast : ℤ → A)).sum) r s = 0 := by
          have hzero_each : ∀ β ∈ l, (LinearMap.toMatrix D.basis D.basis
              (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
                D.representation D.lattice hAll β)) r s = 0 := by
            intro β hβ
            have hne : D.weight r ≠ D.weight s + (t.simplyConnectedRootDatum ht).root β := by
              intro hwtβ
              have hreq : (t.simplyConnectedRootDatum ht).root γ =
                  (t.simplyConnectedRootDatum ht).root β := add_left_cancel (hwt.symm.trans hwtβ)
              exact hl.1 (((t.simplyConnectedRootDatum ht).root.injective hreq) ▸ hβ)
            rw [show LinearMap.toMatrix D.basis D.basis (kostantRootOperator _ _ _ _ hAll β) r s =
              D.basis.repr (integralDividedPower (D.representation
                (_root_.UniversalEnvelopingAlgebra.ι ℚ (t.chevalleySystem ht β)))
                D.lattice 1 _ (D.basis s)) r by
              simp [LinearMap.toMatrix_apply, kostantRootOperator_def]]
            exact repr_integralDividedPower_eq_zero_of_weight_ne (t.chevalleySystem ht)
              (t.lieBasis ht).h D.representation D.lattice hAll D.basis D.weight
              D.isCartanWeightVector_basis (fun j => t.lie_lieBasis_h_chevalleySystem ht β j)
              (by simpa using hne)
          have hsum_zero : ∀ m : List (Fin t.numRoots),
              (∀ β ∈ m, (LinearMap.toMatrix D.basis D.basis
                (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
                  D.representation D.lattice hAll β)) r s = 0) →
              ((m.map fun β => u β • (LinearMap.toMatrix D.basis D.basis
                (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
                  D.representation D.lattice hAll β)).map (Int.cast : ℤ → A)).sum) r s = 0 := by
            intro m
            induction m with
            | nil => intro _; simp
            | cons β m' ihm =>
              intro hm'
              simp only [List.map_cons, List.sum_cons, Matrix.add_apply, Matrix.smul_apply,
                Matrix.map_apply, hm' β List.mem_cons_self, Int.cast_zero, smul_zero, zero_add]
              exact ihm (fun b hb => hm' b (List.mem_cons_of_mem _ hb))
          exact hsum_zero l hzero_each
        simp only [Matrix.sub_apply, h10, sub_zero, List.map_cons, List.sum_cons,
          Matrix.add_apply, hsum_l, add_zero, Matrix.smul_apply, Matrix.map_apply,
          smul_eq_mul] at hR0
        exact sub_eq_zero.mp hR0
      unfold rootLinearFunctional
      have h1 : (1 : A) = ((∑ r, ∑ s,
          (D.exists_coeff_sum_toMatrix_rootOperator_eq_one γ).choose r s *
            LinearMap.toMatrix D.basis D.basis
              (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
                D.representation D.lattice hAll γ) r s : ℤ) : A) := by
        rw [hcoeff_spec.2, Int.cast_one]
      calc
        ∑ r, ∑ s, ((D.exists_coeff_sum_toMatrix_rootOperator_eq_one γ).choose r s : A) * M r s
            = ∑ r, ∑ s, u γ *
                (((D.exists_coeff_sum_toMatrix_rootOperator_eq_one γ).choose r s : A) *
                ((LinearMap.toMatrix D.basis D.basis
                  (kostantRootOperator (t.chevalleySystem ht) (t.lieBasis ht).h
                    D.representation D.lattice hAll γ) r s : ℤ) : A)) := by
              refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
              by_cases hwt : D.weight r = D.weight s + (t.simplyConnectedRootDatum ht).root γ
              · rw [hentry r s hwt]; ring
              · rw [hcoeff_spec.1 r s hwt, Int.cast_zero, zero_mul, zero_mul, mul_zero]
        _ = u γ * 1 := by
              rw [h1]; push_cast; rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
        _ = u γ := mul_one _
    intro δ hδ
    rw [peelRootCoords]
    rw [hlin]
    rcases List.mem_cons.mp hδ with rfl | hδl
    · simp
    · have hne : δ ≠ γ := fun h => hl.1 (h ▸ hδl)
      simp only [hne, ↓reduceIte]
      have hpeel : (((D.rootSubgroupPoints γ A (ofAdd (-u γ)) :
            Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A)) * M =
          (((l.map fun β => D.rootSubgroupPoints β A (ofAdd (u β))).prod :
            Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A) := by
        have hgp : D.rootSubgroupPoints γ A (ofAdd (-u γ)) *
            ((γ :: l).map fun β => D.rootSubgroupPoints β A (ofAdd (u β))).prod =
            (l.map fun β => D.rootSubgroupPoints β A (ofAdd (u β))).prod := by
          rw [List.map_cons, List.prod_cons, ← mul_assoc, ← map_mul, ← ofAdd_add,
            neg_add_cancel, ofAdd_zero, map_one, one_mul]
        simpa only [Subgroup.coe_mul, Units.val_mul] using
          congrArg (fun g : D.points A =>
            ((g : Matrix.GeneralLinearGroup (Fin D.dim) A) :
              Matrix (Fin D.dim) (Fin D.dim) A)) hgp
      rw [hpeel]
      exact ih hl.2 (fun β hβ => hpos β (List.mem_cons_of_mem _ hβ)) hsorted.2 δ hδl

end Extraction

section SortedRoots

variable {t : DynkinType} {ht : t.Valid}

/-- Canonical sorted list of all positive roots (sorted by nondecreasing height). -/
noncomputable def sortedPosRoots (_D : ChevalleyDatum t ht) : List (Fin t.numRoots) :=
  ((posRootsFinset (t.rationalRootSystem ht) (t.rationalBase ht)).toList).mergeSort
    fun α β => decide ((t.rationalBase ht).height α ≤ (t.rationalBase ht).height β)

theorem sortedPosRoots_nodup (D : ChevalleyDatum t ht) : (D.sortedPosRoots).Nodup :=
  ((posRootsFinset (t.rationalRootSystem ht) (t.rationalBase ht)).nodup_toList).perm
    (List.mergeSort_perm _ _).symm

@[simp]
theorem mem_sortedPosRoots_iff (D : ChevalleyDatum t ht) (γ : Fin t.numRoots) :
    γ ∈ D.sortedPosRoots ↔ γ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
  rw [sortedPosRoots, (List.mergeSort_perm _ _).mem_iff, Finset.mem_toList, mem_posRootsFinset]

theorem sortedPosRoots_pairwise (D : ChevalleyDatum t ht) :
    (D.sortedPosRoots).Pairwise fun α β =>
      (t.rationalBase ht).height α ≤ (t.rationalBase ht).height β := by
  have h := List.pairwise_mergeSort
    (le := fun α β : Fin t.numRoots =>
      decide ((t.rationalBase ht).height α ≤ (t.rationalBase ht).height β))
    (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (fun a b => by simp [le_total])
    (posRootsFinset (t.rationalRootSystem ht) (t.rationalBase ht)).toList
  exact h.imp fun h1 => of_decide_eq_true h1

/-- Canonical sorted list of all negative roots (sorted by nondecreasing `-height`). -/
noncomputable def sortedNegRoots (_D : ChevalleyDatum t ht) : List (Fin t.numRoots) :=
  ((@Finset.filter _ (fun γ : Fin t.numRoots =>
      γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht))
    (Classical.decPred _) Finset.univ).toList).mergeSort
    fun α β => decide (-((t.rationalBase ht).height α) ≤ -((t.rationalBase ht).height β))

theorem sortedNegRoots_nodup (D : ChevalleyDatum t ht) : (D.sortedNegRoots).Nodup :=
  ((@Finset.filter _ (fun γ : Fin t.numRoots =>
      γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht))
    (Classical.decPred _) Finset.univ).nodup_toList).perm (List.mergeSort_perm _ _).symm

@[simp]
theorem mem_sortedNegRoots_iff (D : ChevalleyDatum t ht) (γ : Fin t.numRoots) :
    γ ∈ D.sortedNegRoots ↔ γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht) := by
  rw [sortedNegRoots, (List.mergeSort_perm _ _).mem_iff, Finset.mem_toList,
    @Finset.mem_filter _ _ (Classical.decPred _)]
  simp

theorem sortedNegRoots_pairwise (D : ChevalleyDatum t ht) :
    (D.sortedNegRoots).Pairwise fun α β =>
      -((t.rationalBase ht).height α) ≤ -((t.rationalBase ht).height β) := by
  have h := List.pairwise_mergeSort
    (le := fun α β : Fin t.numRoots =>
      decide (-((t.rationalBase ht).height α) ≤ -((t.rationalBase ht).height β)))
    (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
    (fun a b => by simp [le_total])
    (@Finset.filter _ (fun γ : Fin t.numRoots =>
      γ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht))
      (Classical.decPred _) Finset.univ).toList
  exact h.imp fun h1 => of_decide_eq_true h1

theorem peelRootCoords_sortedPosRoots_prod (D : ChevalleyDatum t ht) {A : Type v} [CommRing A]
    (u : Fin t.numRoots → A) :
    ∀ δ ∈ posRoots (t.rationalRootSystem ht) (t.rationalBase ht),
      D.peelRootCoords D.sortedPosRoots
        ((((D.sortedPosRoots.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod :
            Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A)) δ =
        u δ := by
  obtain ⟨n, degree, hn, hdegree⟩ := (t.weightDegree ht).exists_pos_nat_mul_eq_intCast
  have hdeg_eq (γ : Fin t.numRoots) :
      degree ((t.simplyConnectedRootDatum ht).root γ) =
        (n : ℤ) * (t.rationalBase ht).height γ := by
    have h := hdegree ((t.simplyConnectedRootDatum ht).root γ)
    rw [t.weightDegree_root ht γ] at h
    exact_mod_cast h.symm
  intro δ hδ
  refine D.peelRootCoords_list_prod degree D.sortedPosRoots_nodup (fun γ hγ => ?_)
    (D.sortedPosRoots_pairwise.imp fun hle => ?_) u δ ((D.mem_sortedPosRoots_iff δ).mpr hδ)
  · rw [hdeg_eq γ]
    have hht := one_le_height_of_mem_posRoots _ _ ((D.mem_sortedPosRoots_iff γ).mp hγ)
    nlinarith
  · rw [hdeg_eq _, hdeg_eq _]
    exact mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg n)

theorem peelRootCoords_sortedNegRoots_prod (D : ChevalleyDatum t ht) {A : Type v} [CommRing A]
    (u : Fin t.numRoots → A) :
    ∀ δ ∈ negRoots (t.rationalRootSystem ht) (t.rationalBase ht),
      D.peelRootCoords D.sortedNegRoots
        ((((D.sortedNegRoots.map fun γ => D.rootSubgroupPoints γ A (ofAdd (u γ))).prod :
            Matrix.GeneralLinearGroup (Fin D.dim) A) : Matrix (Fin D.dim) (Fin D.dim) A)) δ =
        u δ := by
  obtain ⟨n, degree, hn, hdegree⟩ := (t.weightDegree ht).exists_pos_nat_mul_eq_intCast
  have hdeg_eq (γ : Fin t.numRoots) :
      (-degree) ((t.simplyConnectedRootDatum ht).root γ) =
        (n : ℤ) * (-((t.rationalBase ht).height γ)) := by
    have h := hdegree ((t.simplyConnectedRootDatum ht).root γ)
    rw [t.weightDegree_root ht γ] at h
    have h' : degree ((t.simplyConnectedRootDatum ht).root γ) =
        (n : ℤ) * (t.rationalBase ht).height γ := by exact_mod_cast h.symm
    simp only [AddMonoidHom.neg_apply, h', mul_neg]
  intro δ hδ
  refine D.peelRootCoords_list_prod (-degree) D.sortedNegRoots_nodup (fun γ hγ => ?_)
    (D.sortedNegRoots_pairwise.imp fun hle => ?_) u δ ((D.mem_sortedNegRoots_iff δ).mpr hδ)
  · rw [hdeg_eq γ]
    have hht : (t.rationalBase ht).height γ < 0 := by
      have hneg := t.weightDegree_root_neg ht ((D.mem_sortedNegRoots_iff γ).mp hγ)
      rw [t.weightDegree_root ht γ] at hneg
      exact_mod_cast hneg
    nlinarith
  · rw [hdeg_eq _, hdeg_eq _]
    exact mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg n)

/-- Integer coefficients expressing standard basis vectors in terms of `D.coordinateWeight`. -/
theorem exists_torusCoordCoeffs (D : ChevalleyDatum t ht) (k : Fin t.rank) :
    ∃ a : Fin D.dim → ℤ, ∑ j : Fin D.dim, a j • D.coordinateWeight j = Pi.single k 1 := by
  have hmem : Pi.single k (1 : ℤ) ∈ Submodule.span ℤ (Set.range D.coordinateWeight) := by
    rw [D.span_range_coordinateWeight_eq_top]; exact Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  exact hmem

/-- Functorial torus coordinate extractor from a family of units `d : Fin D.dim → Aˣ`. -/
noncomputable def extractTorusCoord (D : ChevalleyDatum t ht) {A : Type v} [CommRing A]
    (d : Fin D.dim → Aˣ) (k : Fin t.rank) : Aˣ :=
  ∏ j : Fin D.dim, (d j) ^ (D.exists_torusCoordCoeffs k).choose j

theorem map_extractTorusCoord (D : ChevalleyDatum t ht) {A : Type v} {B : Type v'}
    [CommRing A] [CommRing B] (φ : A →+* B) (d : Fin D.dim → Aˣ) (k : Fin t.rank) :
    Units.map φ.toMonoidHom (D.extractTorusCoord d k) =
      D.extractTorusCoord (fun j => Units.map φ.toMonoidHom (d j)) k := by
  simp only [extractTorusCoord, map_prod, map_zpow]

@[simp]
theorem extractTorusCoord_torusCharacter (D : ChevalleyDatum t ht) {A : Type v} [CommRing A]
    (s : Fin t.rank → Aˣ) :
    D.extractTorusCoord (fun j => torusCharacter s (D.coordinateWeight j)) = s := by
  ext k
  simp only [extractTorusCoord, ← torusCharacter_zsmul, ← torusCharacter_sum,
    (D.exists_torusCoordCoeffs k).choose_spec, torusCharacter_single, zpow_one]

end SortedRoots

end TauCeti.DynkinType.ChevalleyDatum
