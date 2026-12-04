module

public import PaperLib.Combinatorics.BooleanFunction.AlgebraicNormalForm
public import Mathlib.RingTheory.Artinian.Ring

/-!
# Boolean Polynomial Rings and Descending Chain Conditions

Develops the commutative algebra of Boolean polynomial rings
$K[x_0, \dots, x_{m-1}] / (x_0^2 - x_0, \dots, x_{m-1}^2 - x_{m-1})$ over an arbitrary
commutative ring $K$:

- Defines the field-equation ideal `MvPolynomial.fieldEqIdeal`, the quotient ring
  `MvPolynomial.BooleanPolynomialRing K m` with its `CommRing` and `Algebra K` instances, the
  canonical projection `BooleanPolynomialRing.mk`, and idempotent-point evaluation homomorphisms
  `BooleanPolynomialRing.eval` and `BooleanPolynomialRing.evalZMod`.
- Establishes canonical ring isomorphisms `BooleanPolynomialRing.equivBooleanization` and
  `BooleanPolynomialRing.equivFun` identifying `BooleanPolynomialRing (ZMod 2) m` with the
  categorical Booleanization and the function algebra `(Fin m → ZMod 2) → ZMod 2`.
- Proves finite `K`-module generation (`BooleanPolynomialRing.instModuleFinite`), finiteness and
  Artinianity over finite commutative rings (`BooleanPolynomialRing.instFinite`,
  `BooleanPolynomialRing.instIsArtinianRing`), and descending chain stabilization for ideals indexed
  by `ℕ` and `ℤ` (`BooleanPolynomialRing.ideal_chain_stabilizes`,
  `BooleanPolynomialRing.ideal_chain_stabilizes_int`).

## Main declarations

- `MvPolynomial.fieldEqIdeal`, `MvPolynomial.fieldEqIdeal_def`,
  `MvPolynomial.X_sq_sub_X_mem_fieldEqIdeal`, `MvPolynomial.fieldEqIdeal_le_iff`.
- `MvPolynomial.BooleanPolynomialRing`, `MvPolynomial.BooleanPolynomialRing.mk`,
  `MvPolynomial.BooleanPolynomialRing.eval`, `MvPolynomial.BooleanPolynomialRing.eval_mk`,
  `MvPolynomial.BooleanPolynomialRing.evalZMod`, `MvPolynomial.BooleanPolynomialRing.evalZMod_mk`,
  `MvPolynomial.BooleanPolynomialRing.sq_eq_self`.
- `MvPolynomial.BooleanPolynomialRing.equivBooleanization`,
  `MvPolynomial.BooleanPolynomialRing.equivFun`,
  `MvPolynomial.BooleanPolynomialRing.instModuleFinite`,
  `MvPolynomial.BooleanPolynomialRing.instFinite`,
  `MvPolynomial.BooleanPolynomialRing.instIsArtinianRing`,
  `MvPolynomial.BooleanPolynomialRing.ideal_chain_stabilizes`,
  `MvPolynomial.BooleanPolynomialRing.ideal_chain_stabilizes_int`,
  `MvPolynomial.BooleanPolynomialRing.exists_nontrivial_element_fin_two`.
-/

@[expose] public section

namespace MvPolynomial

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

section BooleanPolynomialRing

/-- The field-equation ideal `(X 0 ^ 2 - X 0, ..., X (m - 1) ^ 2 - X (m - 1))` in
`MvPolynomial (Fin m) K`. -/
noncomputable def fieldEqIdeal (K : Type*) [CommRing K] (m : ℕ) :
    Ideal (MvPolynomial (Fin m) K) :=
  Ideal.span (Set.range fun i : Fin m ↦ X i ^ 2 - X i)

/-- Definitional unfolding of `MvPolynomial.fieldEqIdeal`. -/
lemma fieldEqIdeal_def (K : Type*) [CommRing K] (m : ℕ) :
    fieldEqIdeal K m = Ideal.span (Set.range fun i : Fin m ↦ X i ^ 2 - X i) := rfl

/-- Each generator `X i ^ 2 - X i` belongs to `fieldEqIdeal K m`. -/
@[simp]
theorem X_sq_sub_X_mem_fieldEqIdeal (K : Type*) [CommRing K] {m : ℕ} (i : Fin m) :
    (X i : MvPolynomial (Fin m) K) ^ 2 - X i ∈ fieldEqIdeal K m :=
  Ideal.subset_span ⟨i, rfl⟩

/-- An ideal `I` contains `fieldEqIdeal K m` if and only if it contains `X i ^ 2 - X i` for every
`i : Fin m`. -/
@[grind =]
theorem fieldEqIdeal_le_iff {K : Type*} [CommRing K] {m : ℕ}
    (I : Ideal (MvPolynomial (Fin m) K)) :
    fieldEqIdeal K m ≤ I ↔ ∀ i : Fin m, X i ^ 2 - X i ∈ I := by
  rw [fieldEqIdeal_def, Ideal.span_le, Set.range_subset_iff]
  rfl

/-- The Boolean polynomial ring `MvPolynomial (Fin m) K ⧸ fieldEqIdeal K m` over a commutative
ring `K`. -/
noncomputable def BooleanPolynomialRing (K : Type*) [CommRing K] (m : ℕ) : Type _ :=
  MvPolynomial (Fin m) K ⧸ fieldEqIdeal K m

/-- Definitional unfolding of `MvPolynomial.BooleanPolynomialRing`. -/
lemma BooleanPolynomialRing_def (K : Type*) [CommRing K] (m : ℕ) :
    BooleanPolynomialRing K m = (MvPolynomial (Fin m) K ⧸ fieldEqIdeal K m) := rfl

namespace BooleanPolynomialRing

/-- Commutative ring structure on `BooleanPolynomialRing K m`. -/
noncomputable instance instCommRing (K : Type*) [CommRing K] (m : ℕ) :
    CommRing (BooleanPolynomialRing K m) :=
  inferInstanceAs (CommRing (MvPolynomial (Fin m) K ⧸ fieldEqIdeal K m))

/-- Canonical `Inhabited` instance on `BooleanPolynomialRing K m`. -/
noncomputable instance instInhabited (K : Type*) [CommRing K] (m : ℕ) :
    Inhabited (BooleanPolynomialRing K m) := ⟨0⟩

/-- Canonical `K`-algebra structure on `BooleanPolynomialRing K m`. -/
noncomputable instance instAlgebra (K : Type*) [CommRing K] (m : ℕ) :
    Algebra K (BooleanPolynomialRing K m) :=
  inferInstanceAs (Algebra K (MvPolynomial (Fin m) K ⧸ fieldEqIdeal K m))

/-- Canonical quotient ring homomorphism `MvPolynomial (Fin m) K →+* BooleanPolynomialRing K m`. -/
noncomputable def mk (K : Type*) [CommRing K] (m : ℕ) :
    MvPolynomial (Fin m) K →+* BooleanPolynomialRing K m :=
  Ideal.Quotient.mk (fieldEqIdeal K m)

/-- Definitional unfolding of `BooleanPolynomialRing.mk`. -/
lemma mk_def (K : Type*) [CommRing K] (m : ℕ) :
    mk K m = Ideal.Quotient.mk (fieldEqIdeal K m) := rfl

/-- The quotient homomorphism `BooleanPolynomialRing.mk K m` is surjective. -/
theorem mk_surjective (K : Type*) [CommRing K] (m : ℕ) : Function.Surjective (mk K m) :=
  Ideal.Quotient.mk_surjective

/-- Ring homomorphisms out of `BooleanPolynomialRing K m` are determined by precomposition with
`mk K m`. -/
@[ext]
theorem ringHom_ext {K S : Type*} [CommRing K] [Semiring S] {m : ℕ}
    {f g : BooleanPolynomialRing K m →+* S} (h : f.comp (mk K m) = g.comp (mk K m)) : f = g :=
  Ideal.Quotient.ringHom_ext h

/-- Induction principle on `BooleanPolynomialRing K m` via representatives in
`MvPolynomial (Fin m) K`. -/
@[induction_eliminator]
protected theorem induction_on {K : Type*} [CommRing K] {m : ℕ}
    {P : BooleanPolynomialRing K m → Prop} (p : BooleanPolynomialRing K m)
    (h : ∀ f : MvPolynomial (Fin m) K, P (mk K m f)) : P p :=
  Quotient.inductionOn p h

/-- `mk K m f = 0` if and only if `f ∈ fieldEqIdeal K m`. -/
theorem mk_eq_zero_iff {K : Type*} [CommRing K] {m : ℕ} (f : MvPolynomial (Fin m) K) :
    mk K m f = 0 ↔ f ∈ fieldEqIdeal K m :=
  Ideal.Quotient.eq_zero_iff_mem

/-- `mk K m f = mk K m g` if and only if `f - g ∈ fieldEqIdeal K m`. -/
theorem mk_eq_iff {K : Type*} [CommRing K] {m : ℕ} (f g : MvPolynomial (Fin m) K) :
    mk K m f = mk K m g ↔ f - g ∈ fieldEqIdeal K m :=
  Ideal.Quotient.eq

/-- Every indeterminate class `mk K m (X i)` is idempotent: `mk K m (X i) ^ 2 = mk K m (X i)`. -/
@[simp, grind =]
theorem mk_X_sq (K : Type*) [CommRing K] {m : ℕ} (i : Fin m) :
    mk K m (X i) ^ 2 = mk K m (X i) := by
  rw [← map_pow, mk_eq_iff]
  exact X_sq_sub_X_mem_fieldEqIdeal K i

/-- Product form of idempotence for `mk K m (X i)`. -/
@[simp, grind =]
theorem mk_X_mul_X (K : Type*) [CommRing K] {m : ℕ} (i : Fin m) :
    mk K m (X i) * mk K m (X i) = mk K m (X i) := by
  rw [← sq, mk_X_sq]

/-- `mk K m (C c)` coincides with `algebraMap K (BooleanPolynomialRing K m) c`. -/
@[simp, grind =]
theorem mk_C (K : Type*) [CommRing K] {m : ℕ} (c : K) :
    mk K m (C c) = algebraMap K (BooleanPolynomialRing K m) c := rfl

/-- Evaluation ring homomorphism `BooleanPolynomialRing K m →+* K` at an idempotent point
`v : Fin m → K` satisfying `∀ i, v i ^ 2 = v i`. -/
noncomputable def eval {K : Type*} [CommRing K] {m : ℕ}
    (v : Fin m → K) (hv : ∀ i, v i ^ 2 = v i) :
    BooleanPolynomialRing K m →+* K :=
  Ideal.Quotient.lift (fieldEqIdeal K m) (MvPolynomial.eval v) fun f hf ↦ by
    change MvPolynomial.eval v f = 0
    rw [← RingHom.mem_ker]
    exact (fieldEqIdeal_le_iff _).mpr (fun i ↦ by
      rw [RingHom.mem_ker, map_sub, map_pow, MvPolynomial.eval_X, hv i, sub_self]) hf

/-- Definitional unfolding of `BooleanPolynomialRing.eval`. -/
lemma eval_def {K : Type*} [CommRing K] {m : ℕ} (v : Fin m → K) (hv : ∀ i, v i ^ 2 = v i) :
    eval v hv =
      Ideal.Quotient.lift (fieldEqIdeal K m) (MvPolynomial.eval v) fun f hf ↦ by
        change MvPolynomial.eval v f = 0
        rw [← RingHom.mem_ker]
        exact (fieldEqIdeal_le_iff _).mpr (fun i ↦ by
          rw [RingHom.mem_ker, map_sub, map_pow, MvPolynomial.eval_X, hv i, sub_self]) hf :=
  rfl

/-- Evaluating `BooleanPolynomialRing.eval v hv` on `mk K m f` recovers `MvPolynomial.eval v f`. -/
@[simp, grind =]
theorem eval_mk {K : Type*} [CommRing K] {m : ℕ} (v : Fin m → K) (hv : ∀ i, v i ^ 2 = v i)
    (f : MvPolynomial (Fin m) K) :
    eval v hv (mk K m f) = MvPolynomial.eval v f := rfl

/-- Evaluating `BooleanPolynomialRing.eval v hv` on `algebraMap K _ c` yields `c`. -/
@[simp, grind =]
theorem eval_algebraMap {K : Type*} [CommRing K] {m : ℕ} (v : Fin m → K)
    (hv : ∀ i, v i ^ 2 = v i) (c : K) :
    eval v hv (algebraMap K (BooleanPolynomialRing K m) c) = c := by
  rw [← mk_C, eval_mk, MvPolynomial.eval_C]

/-- Pointwise evaluation ring homomorphism `BooleanPolynomialRing (ZMod 2) m →+* ZMod 2` at any
binary vector `v : Fin m → ZMod 2`. -/
noncomputable def evalZMod {m : ℕ} (v : Fin m → ZMod 2) :
    BooleanPolynomialRing (ZMod 2) m →+* ZMod 2 :=
  eval v fun i ↦ by
    rcases zmod2_eq_zero_or_one (v i) with hvi | hvi <;> rw [hvi] <;> decide

/-- Definitional unfolding of `BooleanPolynomialRing.evalZMod`. -/
lemma evalZMod_def {m : ℕ} (v : Fin m → ZMod 2) :
    evalZMod v =
      eval v fun i ↦ by
        rcases zmod2_eq_zero_or_one (v i) with hvi | hvi <;> rw [hvi] <;> decide := rfl

/-- Evaluating `BooleanPolynomialRing.evalZMod v` on `mk (ZMod 2) m f` recovers
`MvPolynomial.eval v f`. -/
@[simp, grind =]
theorem evalZMod_mk {m : ℕ} (v : Fin m → ZMod 2) (f : MvPolynomial (Fin m) (ZMod 2)) :
    evalZMod v (mk (ZMod 2) m f) = MvPolynomial.eval v f := rfl

/-- Every element of `BooleanPolynomialRing (ZMod 2) m` is idempotent: `p ^ 2 = p`. -/
@[simp, grind =]
theorem sq_eq_self {m : ℕ} (p : BooleanPolynomialRing (ZMod 2) m) : p ^ 2 = p := by
  induction p using BooleanPolynomialRing.induction_on with
  | h f =>
    induction f using MvPolynomial.induction_on with
    | C c =>
      rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp
    | add f g hf hg =>
      rw [map_add]
      have h2 : (2 : BooleanPolynomialRing (ZMod 2) m) = 0 := by
        rw [← map_ofNat (mk (ZMod 2) m) 2]
        have hz : (2 : MvPolynomial (Fin m) (ZMod 2)) = 0 := by
          rw [← map_ofNat (C : ZMod 2 →+* MvPolynomial (Fin m) (ZMod 2)) 2]
          simp [show (2 : ZMod 2) = 0 by decide]
        rw [hz, map_zero]
      calc (mk (ZMod 2) m f + mk (ZMod 2) m g) ^ 2
          = mk (ZMod 2) m f ^ 2 + 2 * (mk (ZMod 2) m f * mk (ZMod 2) m g) +
              mk (ZMod 2) m g ^ 2 := by ring
        _ = mk (ZMod 2) m f + mk (ZMod 2) m g := by rw [hf, hg, h2, zero_mul, add_zero]
    | mul_X f i hf =>
      rw [map_mul, mul_pow, hf, mk_X_sq]

/-- Canonical ring isomorphism between `BooleanPolynomialRing (ZMod 2) m` and the categorical
Booleanization `CommRingCat.Booleanization (MvPolynomial (Fin m) (ZMod 2))`. -/
noncomputable def equivBooleanization (m : ℕ) :
    BooleanPolynomialRing (ZMod 2) m ≃+*
      CommRingCat.Booleanization (MvPolynomial (Fin m) (ZMod 2)) :=
  RingEquiv.ofRingHom
    (Ideal.Quotient.lift (fieldEqIdeal (ZMod 2) m)
      (CommRingCat.Booleanization.mk (MvPolynomial (Fin m) (ZMod 2)))
      (fun a ha ↦ (fieldEqIdeal_le_iff
        (RingHom.ker (CommRingCat.Booleanization.mk (MvPolynomial (Fin m) (ZMod 2))))).mpr
        (fun i ↦ by
          rw [RingHom.mem_ker, map_sub, map_pow, sq, BooleanRing.mul_self, sub_self]) ha))
    (Ideal.Quotient.lift (CommRingCat.booleanIdeal (MvPolynomial (Fin m) (ZMod 2)))
      (mk (ZMod 2) m)
      (fun a ha ↦ (CommRingCat.booleanIdeal_le_iff
        (MvPolynomial (Fin m) (ZMod 2)) (RingHom.ker (mk (ZMod 2) m))).mpr
        (fun f ↦ by rw [RingHom.mem_ker, map_sub, map_pow, sq_eq_self, sub_self]) ha))
    (CommRingCat.Booleanization.ringHom_ext (RingHom.ext fun _ ↦ rfl))
    (ringHom_ext (RingHom.ext fun _ ↦ rfl))

/-- Definitional unfolding of `BooleanPolynomialRing.equivBooleanization`. -/
lemma equivBooleanization_def (m : ℕ) :
    (equivBooleanization m).toRingHom =
      Ideal.Quotient.lift (fieldEqIdeal (ZMod 2) m)
        (CommRingCat.Booleanization.mk (MvPolynomial (Fin m) (ZMod 2)))
        (fun a ha ↦ (fieldEqIdeal_le_iff
          (RingHom.ker (CommRingCat.Booleanization.mk (MvPolynomial (Fin m) (ZMod 2))))).mpr
          (fun i ↦ by
            rw [RingHom.mem_ker, map_sub, map_pow, sq, BooleanRing.mul_self, sub_self]) ha) :=
  rfl

/-- Applying `equivBooleanization m` to `mk (ZMod 2) m f` yields `Booleanization.mk _ f`. -/
@[simp, grind =]
theorem equivBooleanization_apply_mk (m : ℕ) (f : MvPolynomial (Fin m) (ZMod 2)) :
    equivBooleanization m (mk (ZMod 2) m f) =
      CommRingCat.Booleanization.mk (MvPolynomial (Fin m) (ZMod 2)) f := rfl

/-- Applying `(equivBooleanization m).symm` to `Booleanization.mk _ f` yields `mk (ZMod 2) m f`.
-/
@[simp, grind =]
theorem equivBooleanization_symm_apply_mk (m : ℕ) (f : MvPolynomial (Fin m) (ZMod 2)) :
    (equivBooleanization m).symm
      (CommRingCat.Booleanization.mk (MvPolynomial (Fin m) (ZMod 2)) f) = mk (ZMod 2) m f := rfl

/-- Canonical ring isomorphism identifying `BooleanPolynomialRing (ZMod 2) m` with the function
algebra `(Fin m → ZMod 2) → ZMod 2` via Zhegalkin / ANF inversion. -/
noncomputable def equivFun (m : ℕ) :
    BooleanPolynomialRing (ZMod 2) m ≃+* ((Fin m → ZMod 2) → ZMod 2) :=
  (equivBooleanization m).trans BooleanFunction.booleanizationMvPolynomialEquiv

/-- Definitional unfolding of `BooleanPolynomialRing.equivFun`. -/
lemma equivFun_def (m : ℕ) :
    equivFun m =
      (equivBooleanization m).trans BooleanFunction.booleanizationMvPolynomialEquiv := rfl

/-- Pointwise evaluation of `equivFun m p` at `x : Fin m → ZMod 2` equals `evalZMod x p`. -/
@[simp, grind =]
theorem equivFun_apply (m : ℕ) (p : BooleanPolynomialRing (ZMod 2) m) (x : Fin m → ZMod 2) :
    equivFun m p x = evalZMod x p := by
  induction p using BooleanPolynomialRing.induction_on with
  | h f =>
    rw [equivFun_def, RingEquiv.trans_apply, equivBooleanization_apply_mk,
      BooleanFunction.booleanizationMvPolynomialEquiv_apply_mk, evalZMod_mk]

/-- Inverse of `equivFun m` sends `g : (Fin m → ZMod 2) → ZMod 2` to the class of
`BooleanFunction.anfPoly g`. -/
@[simp, grind =]
theorem equivFun_symm_apply (m : ℕ) (g : (Fin m → ZMod 2) → ZMod 2) :
    (equivFun m).symm g = mk (ZMod 2) m (BooleanFunction.anfPoly g) := by
  rw [equivFun_def, RingEquiv.symm_trans_apply,
    BooleanFunction.booleanizationMvPolynomialEquiv_symm_apply, equivBooleanization_symm_apply_mk]

private lemma prod_X_mul_X_mem_span (K : Type*) [CommRing K] {m : ℕ}
    [DecidableEq (BooleanPolynomialRing K m)] (s : Finset (Fin m)) (i : Fin m) :
    mk K m (∏ j ∈ s, X j) * mk K m (X i) ∈
      Submodule.span K ((Finset.univ.image fun t : Finset (Fin m) ↦
        mk K m (∏ j ∈ t, X j)) : Set (BooleanPolynomialRing K m)) := by
  by_cases hi : i ∈ s
  · have hprod : mk K m (∏ j ∈ s, X j) * mk K m (X i) = mk K m (∏ j ∈ s, X j) := by
      rw [map_prod, ← Finset.mul_prod_erase s _ hi, mul_right_comm, mk_X_mul_X]
    rw [hprod]
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ s)))
  · have hprod : mk K m (∏ j ∈ s, X j) * mk K m (X i) = mk K m (∏ j ∈ insert i s, X j) := by
      rw [map_prod, map_prod, Finset.prod_insert hi, mul_comm]
    rw [hprod]
    exact Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ (insert i s))))

/-- Over any commutative ring `K`, `BooleanPolynomialRing K m` is a finitely generated `K`-module,
spanned by the `2 ^ m` squarefree monomial classes. -/
instance instModuleFinite (K : Type*) [CommRing K] (m : ℕ) :
    Module.Finite K (BooleanPolynomialRing K m) := by
  classical
  let gen : Finset (Fin m) → BooleanPolynomialRing K m := fun s ↦ mk K m (∏ i ∈ s, X i)
  let S : Finset (BooleanPolynomialRing K m) := Finset.univ.image gen
  have htop : Submodule.span K (S : Set (BooleanPolynomialRing K m)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro p
    induction p using BooleanPolynomialRing.induction_on with
    | h f =>
      induction f using MvPolynomial.induction_on with
      | C c =>
        have hc : mk K m (C c) = c • gen ∅ := by
          dsimp only [gen]
          rw [mk_C, Algebra.smul_def, Finset.prod_empty, map_one, mul_one]
        rw [hc]
        exact Submodule.smul_mem _ c (Submodule.subset_span (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem gen (Finset.mem_univ ∅))))
      | add f g hf hg =>
        rw [map_add]
        exact Submodule.add_mem _ hf hg
      | mul_X f i hf =>
        rw [map_mul]
        refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
          (fun x y _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem _ hx hy)
          (fun c x _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx) hf
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨s, _, rfl⟩
        exact prod_X_mul_X_mem_span K s i
  exact Module.finite_def.mpr ⟨S, htop⟩

/-- Over any finite commutative ring `K`, `BooleanPolynomialRing K m` is finite. -/
instance instFinite (K : Type*) [CommRing K] [Finite K] (m : ℕ) :
    Finite (BooleanPolynomialRing K m) :=
  Module.finite_of_finite K

/-- Over any finite commutative ring `K`, `BooleanPolynomialRing K m` is an Artinian ring. -/
instance instIsArtinianRing (K : Type*) [CommRing K] [Finite K] (m : ℕ) :
    IsArtinianRing (BooleanPolynomialRing K m) := by
  have : Finite (Ideal (BooleanPolynomialRing K m)) :=
    Finite.of_injective SetLike.coe SetLike.coe_injective
  exact inferInstance

private lemma antitone_stabilizes {ι α : Type*} [Preorder ι] [PartialOrder α] [WellFoundedLT α]
    (i₀ : ι) (f : ι → α) (hf : Antitone f) : ∃ n₀ : ι, ∀ n ≥ n₀, f n = f n₀ := by
  let S : Set α := Set.range f
  have hS : S.Nonempty := ⟨f i₀, i₀, rfl⟩
  obtain ⟨n₀, hn₀⟩ := WellFounded.min_mem wellFounded_lt S hS
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hle : f n ≤ WellFounded.min wellFounded_lt S hS := by rw [← hn₀]; exact hf hn
  have hnlt : ¬ (f n < WellFounded.min wellFounded_lt S hS) :=
    WellFounded.not_lt_min wellFounded_lt S ⟨n, rfl⟩
  exact (eq_of_le_of_not_lt hle hnlt).trans hn₀.symm

/-- Every descending chain of ideals in `BooleanPolynomialRing K m` indexed by `ℕ` stabilizes over
any finite commutative ring `K`. -/
theorem ideal_chain_stabilizes {K : Type*} [CommRing K] [Finite K] (m : ℕ)
    (I : ℕ → Ideal (BooleanPolynomialRing K m)) (hI : Antitone I) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, I n = I n₀ :=
  antitone_stabilizes 0 I hI

/-- Every descending chain of ideals in `BooleanPolynomialRing K m` indexed by `ℤ` stabilizes over
any finite commutative ring `K`. -/
theorem ideal_chain_stabilizes_int {K : Type*} [CommRing K] [Finite K] (m : ℕ)
    (I : ℤ → Ideal (BooleanPolynomialRing K m)) (hI : Antitone I) :
    ∃ n₀ : ℤ, ∀ n ≥ n₀, I n = I n₀ :=
  antitone_stabilizes 0 I hI

/-- Concrete non-vacuity witness on `Fin 2`: `mk (ZMod 2) 2 (X 0)` is a nonzero idempotent distinct
from `1`, whereas `mk (ZMod 2) 2 (X 0 ^ 2 - X 0) = 0`. -/
theorem exists_nontrivial_element_fin_two :
    ∃ p : BooleanPolynomialRing (ZMod 2) 2, p ≠ 0 ∧ p ≠ 1 ∧ p ^ 2 = p := by
  refine ⟨mk (ZMod 2) 2 (X 0), ?_, ?_, sq_eq_self _⟩
  · intro h0
    have hev : evalZMod ![1, 0] (mk (ZMod 2) 2 (X 0)) = 0 := by rw [h0, map_zero]
    simp at hev
  · intro h1
    have hev : evalZMod ![0, 0] (mk (ZMod 2) 2 (X 0)) = 1 := by rw [h1, map_one]
    simp at hev

end BooleanPolynomialRing

end BooleanPolynomialRing

end MvPolynomial
