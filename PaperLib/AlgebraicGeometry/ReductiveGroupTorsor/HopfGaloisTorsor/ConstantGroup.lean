module

public import PaperLib.AlgebraicGeometry.Scheme.ReductiveGroupTorsor.HopfGaloisTorsor.Basic
public import Mathlib.RingTheory.IsGaloisGroup.Defs
public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
public import TauCeti.RingTheory.Norm.Units

import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Representation
import TauCeti.FieldTheory.ArtinSchreier.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
import TauCeti.FieldTheory.IsSepClosed
import TauCeti.RingTheory.Etale.Torsor.Basic
import TauCeti.RingTheory.NormTrace.Pi

/-!
# Constant Finite Group Galois Torsors and Artin–Schreier Curve Descent

Specializes the coordinate-ring theory of smooth finite commutative Hopf–Galois torsors from
`PaperLib.AlgebraicGeometry.Scheme.ReductiveGroupTorsor.HopfGaloisTorsor.Basic` to constant
finite group schemes represented by `TauCeti.ConstantGroup.coordinateRing`: proves smoothness and
module-finiteness of the coordinate Hopf algebra, surjectivity of the unit norm on trivial
constant-group torsors, the canonical Hopf–Galois torsor associated to a finite Galois field
extension, a non-descending $(\mathbb{Z}/2\mathbb{Z})_F$-torsor witness over
$\overline{\mathbb{Q}}(t)$, and characteristic-$p$ Artin–Schreier curve descent to an intermediate
field of transcendence degree at most $1$.

## Main declarations
- `TauCeti.ConstantGroup.instIsSmoothFiniteCoordinateRing`: smoothness and module-finiteness of
  `TauCeti.ConstantGroup.coordinateRing R Γ` for finite groups `Γ`.
- `TauCeti.ConstantGroup.surjective_normUnits_trivial_torsor`: surjectivity of `normUnits K` on
  the trivial constant-group torsor over any field extension `K/F`.
- `TauCeti.ConstantGroup.galoisTorsor`, `TauCeti.ConstantGroup.galoisTorsor_carrier`: canonical
  `coordinateRing F Γ`-Hopf–Galois torsor attached to a finite Galois extension `L/K` with Galois
  group `Γ`.
- `TauCeti.ConstantGroup.exists_not_descendsTo`: explicit $(\mathbb{Z}/2\mathbb{Z})_F$-torsor over
  $\overline{\mathbb{Q}}(t)$ failing to descend to $\overline{\mathbb{Q}}$.
- `TauCeti.ConstantGroup.exists_descendsTo_trdeg_le_one_of_charP`: Artin–Schreier curve descent
  for $(\mathbb{Z}/p\mathbb{Z})_F$-torsors in characteristic $p$ to an intermediate field of
  transcendence degree $\le 1$.
-/

public section

open Polynomial
open scoped TensorProduct IntermediateField

/-! ### Constant group Galois torsors, trivial norm surjectivity, and Artin–Schreier descent -/

namespace TauCeti.ConstantGroup

/-- The coordinate Hopf algebra of a finite constant group is smooth and module-finite. -/
noncomputable instance instIsSmoothFiniteCoordinateRing
    (R Γ : Type*) [CommRing R] [Group Γ] [Finite Γ] :
    PaperLib.HopfAlgebra.IsSmoothFinite R (coordinateRing R Γ) where
  finite := inferInstance
  smooth := inferInstance

universe u

private noncomputable def tensorCoordinateEquiv (R : Type u) (Γ : Type) (A : Type*)
    [CommRing R] [Finite Γ] [CommRing A] [Algebra R A] :
    A ⊗[R] coordinateRing R Γ ≃ₐ[A] (Γ → A) := by
  classical
  let _ := Fintype.ofFinite Γ
  exact (AlgEquiv.ofRingEquiv (f := (Algebra.TensorProduct.congr (AlgEquiv.refl : A ≃ₐ[R] A)
      (functionAlgEquiv R Γ)).toRingEquiv) (fun a ↦ by simp)).trans
    ((Algebra.TensorProduct.piRight R A A fun _ : Γ ↦ R).trans
      (AlgEquiv.piCongrRight fun _ ↦ Algebra.TensorProduct.rid R A A))

private lemma tensorCoordinateEquiv_tmul (R : Type u) (Γ : Type) (A : Type*)
    [CommRing R] [Finite Γ] [CommRing A] [Algebra R A] (a : A) (f : coordinateRing R Γ) (g : Γ) :
    tensorCoordinateEquiv R Γ A (a ⊗ₜ[R] f) g = a * algebraMap R A (functionAlgEquiv R Γ f g) := by
  classical
  let _ := Fintype.ofFinite Γ
  dsimp only [tensorCoordinateEquiv]
  change Algebra.TensorProduct.rid R A A (Algebra.TensorProduct.piRight R A A (fun _ : Γ ↦ R)
    (a ⊗ₜ[R] functionAlgEquiv R Γ f) g) = _
  simp [Algebra.smul_def, mul_comm]

/-- For any finite group `Γ` and field extension `K/F`, `normUnits K` on the trivial constant-group
torsor over `K` is surjective onto $K^\times$. -/
theorem surjective_normUnits_trivial_torsor {F K : Type u} {Γ : Type} [Field F] [Field K]
    [Algebra F K] [Group Γ] [Finite Γ] :
    Function.Surjective
      (TauCeti.Algebra.normUnits K :
        (PaperLib.AlgebraicGeometry.HopfGaloisTorsor.trivial F (coordinateRing F Γ) K).carrierˣ →*
          Kˣ) := by
  classical
  let _ := Fintype.ofFinite Γ
  let hF : ∀ r : F, algebraMap F (coordinateRing F Γ) r ∈
      TauCeti.ComoduleAlgebra.coinvariants F (coordinateRing F Γ) (coordinateRing F Γ) :=
    fun r ↦ (TauCeti.ComoduleAlgebra.coinvariants F _ _).algebraMap_mem r
  let _ : TauCeti.ComoduleAlgebra F (coordinateRing F Γ) (K ⊗[F] coordinateRing F Γ) :=
    TauCeti.ComoduleAlgebra.baseChange K hF
  have _ : Nontrivial (coordinateRing F Γ) :=
    (Bialgebra.counitAlgHom F (coordinateRing F Γ)).domain_nontrivial
  let T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F (coordinateRing F Γ) K :=
    { carrier := K ⊗[F] coordinateRing F Γ
      isHopfGaloisOver :=
        { faithfullyFlat := inferInstance
          algebraMap_mem_coinvariants :=
            TauCeti.ComoduleAlgebra.algebraMap_mem_coinvariants_baseChange hF
          bijective_galoisMap := TauCeti.ComoduleAlgebra.galoisMap_baseChange_self_bijective K } }
  obtain ⟨e⟩ :=
    (PaperLib.AlgebraicGeometry.HopfGaloisTorsor.nonempty_equiv_trivial_iff_nonempty_algHom T).mpr
      ⟨(Pi.evalAlgHom K (fun _ : Γ ↦ K) 1).comp (tensorCoordinateEquiv F Γ K).toAlgHom⟩
  intro a
  rw [← MonoidHom.mem_range,
    TauCeti.Algebra.mem_range_normUnits_iff_of_algEquiv
      (e.symm.toAlgEquiv.trans (tensorCoordinateEquiv F Γ K))]
  refine ⟨Function.update 1 (1 : Γ) a, ?_⟩
  rw [finprod_eq_prod_of_fintype]
  simp_rw [show ∀ u : Kˣ, TauCeti.Algebra.normUnits K u = u from fun u ↦ Units.ext (by simp)]
  rw [Finset.prod_eq_single (1 : Γ)]
  · simp
  · intro g _ hg; simp [hg]
  · intro h; exact absurd (Finset.mem_univ _) h

@[instance_reducible]
private noncomputable def actionComoduleAlgebra (F : Type u) (A : Type*) (Γ : Type) [CommRing F]
    [CommRing A] [Algebra F A] [Group Γ] [Finite Γ] [MulSemiringAction Γ A]
    [SMulCommClass Γ F A] : TauCeti.ComoduleAlgebra F (coordinateRing F Γ) A := by
  classical
  let _ := Fintype.ofFinite Γ
  let ρ : Representation F Γ A :=
    { toFun g := { toFun x := g • x, map_add' := smul_add g,
                   map_smul' r x := by simp [smul_comm g r x] }
      map_one' := by ext x; simp
      map_mul' g h := by ext x; simp [mul_smul] }
  let _ : Comodule F (coordinateRing F Γ) A := representationComodule F ρ
  have hcoact_eq (x : A) :
      tensorCoordinateEquiv F Γ A (Comodule.coact (R := F) (C := coordinateRing F Γ) x) =
        fun g ↦ g • x := by
    ext h; rw [representationComodule_coact_apply, map_sum, Finset.sum_apply]
    simp [ρ, tensorCoordinateEquiv_tmul, ofConv_delta_single]
  exact
    { toComodule := inferInstance
      coact_one := (tensorCoordinateEquiv F Γ A).injective (by rw [hcoact_eq, map_one]; ext g; simp)
      coact_mul := fun x y ↦ (tensorCoordinateEquiv F Γ A).injective (by
        rw [hcoact_eq, map_mul, hcoact_eq, hcoact_eq]; ext g; simp [smul_mul']) }

private lemma tensorCoordinateEquiv_coact_actionComoduleAlgebra (F : Type u) (A : Type*)
    (Γ : Type) [CommRing F] [CommRing A] [Algebra F A] [Group Γ] [Finite Γ]
    [MulSemiringAction Γ A] [SMulCommClass Γ F A] (x : A) (g : Γ) :
    (let _ := actionComoduleAlgebra F A Γ
     tensorCoordinateEquiv F Γ A (Comodule.coact (R := F) (C := coordinateRing F Γ) x) g) =
      g • x := by
  classical
  let _ := Fintype.ofFinite Γ
  dsimp only [actionComoduleAlgebra]
  rw [representationComodule_coact_apply, map_sum, Finset.sum_apply]
  simp [tensorCoordinateEquiv_tmul, ofConv_delta_single]

/-- Every finite Galois extension `L/K` over `F` with Galois group `Γ` defines a canonical
`coordinateRing F Γ`-Hopf–Galois torsor over `K` with carrier `L`. -/
noncomputable def galoisTorsor (F K L : Type u) (Γ : Type) [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L] [Group Γ] [Finite Γ]
    [MulSemiringAction Γ L] [SMulCommClass Γ F L] [IsGaloisGroup Γ K L] :
    PaperLib.AlgebraicGeometry.HopfGaloisTorsor F (coordinateRing F Γ) K :=
  let _ : TauCeti.ComoduleAlgebra F (coordinateRing F Γ) L := actionComoduleAlgebra F L Γ
  have hcoact := tensorCoordinateEquiv_coact_actionComoduleAlgebra F L Γ
  have hK (c : K) :
      algebraMap K L c ∈ TauCeti.ComoduleAlgebra.coinvariants F (coordinateRing F Γ) L := by
    rw [TauCeti.ComoduleAlgebra.mem_coinvariants]
    apply (tensorCoordinateEquiv F Γ L).injective; ext g
    rw [hcoact, tensorCoordinateEquiv_tmul, map_one, Pi.one_apply, map_one, mul_one,
      smul_algebraMap]
  have hgal : (tensorCoordinateEquiv F Γ L).toAlgHom.comp (TauCeti.ComoduleAlgebra.galoisMap K hK) =
      TauCeti.MulSemiringAction.tensorToPi K L Γ := by
    apply Algebra.TensorProduct.ext'; intro a b; ext g
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, TauCeti.ComoduleAlgebra.galoisMap_tmul,
      map_mul, Pi.mul_apply, tensorCoordinateEquiv_tmul, map_one, Pi.one_apply, mul_one,
      TauCeti.MulSemiringAction.tensorToPi_tmul]
    rw [hcoact]
  have het : TauCeti.Algebra.IsFiniteEtaleTorsor Γ K L :=
    TauCeti.Algebra.IsFiniteEtaleTorsor.iff_isGaloisGroup.mpr inferInstance
  { carrier := L
    isHopfGaloisOver := ⟨inferInstance, hK,
      (EquivLike.comp_bijective _ (tensorCoordinateEquiv F Γ L)).mp
        ((congrArg Function.Bijective (congrArg DFunLike.coe hgal)).mpr het.bijective_tensorToPi)⟩ }

/-- The coordinate ring of `galoisTorsor F K L Γ` is the Galois extension `L`. -/
@[simp]
theorem galoisTorsor_carrier (F K L : Type u) (Γ : Type) [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L] [Group Γ] [Finite Γ]
    [MulSemiringAction Γ L] [SMulCommClass Γ F L] [IsGaloisGroup Γ K L] :
    (galoisTorsor F K L Γ).carrier = L := by rfl

/-- Over $F = \overline{\mathbb{Q}}$ and $K = F(t)$, there exist an intermediate field $K_0$ and a
$(\mathbb{Z}/2\mathbb{Z})_F$-torsor class $\tau$ over $K$ that does not descend to $K_0$. -/
theorem exists_not_descendsTo :
    ∃ (F K : Type) (_ : Field F) (_ : Field K) (_ : Algebra F K)
      (K₀ : IntermediateField F K)
      (τ : PaperLib.AlgebraicGeometry.HopfTorsorClass F
        (coordinateRing F (Multiplicative (ZMod 2))) K),
      ¬ τ.DescendsTo K₀ := by
  let F : Type := AlgebraicClosure ℚ
  let K : Type := RatFunc F
  let f : K[X] := X ^ 2 - C (RatFunc.X : K)
  have hirr : Irreducible f :=
    irreducible_X_pow_sub_C_of_prime Nat.prime_two fun y hy ↦ by
      have hd0 : algebraMap F[X] K y.denom ≠ 0 :=
        (map_ne_zero_iff _ (RatFunc.algebraMap_injective F)).mpr y.denom_ne_zero
      have hpoly : y.num ^ 2 = Polynomial.X * y.denom ^ 2 :=
        RatFunc.algebraMap_injective F (by
          rw [map_pow, map_mul, map_pow, RatFunc.algebraMap_X, ← div_eq_iff (pow_ne_zero 2 hd0),
            ← div_pow, y.num_div_denom, hy])
      have hdeg := congrArg Polynomial.natDegree hpoly
      have hn0 : y.num ≠ 0 := fun h0 ↦ by simp [h0, Polynomial.X_ne_zero, y.denom_ne_zero] at hpoly
      rw [natDegree_pow, natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 y.denom_ne_zero),
        natDegree_X, natDegree_pow] at hdeg; omega
  let _ : Fact (Irreducible f) := ⟨hirr⟩
  let L : Type := AdjoinRoot f
  have _ : CharZero F := AlgebraicClosure.instCharZero ℚ
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hfin : Module.finrank K L = 2 := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_sub_C (n := 2) _
  have _ : Algebra.IsQuadraticExtension K L := ⟨hfin⟩
  have _ : FiniteDimensional K L := Module.finite_of_finrank_pos (hfin ▸ zero_lt_two)
  have _ : IsGalois K L := Algebra.IsQuadraticExtension.isGalois K L
  have hcard : Nat.card Gal(L/K) = 2 := (IsGalois.card_aut_eq_finrank K L).trans hfin
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let e : Multiplicative (ZMod 2) ≃* Gal(L/K) :=
    mulEquivOfPrimeCardEq (p := 2)
      (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]) hcard
  let _ : MulSemiringAction (Multiplicative (ZMod 2)) L := MulSemiringAction.compHom L e.toMonoidHom
  have _ : SMulCommClass (Multiplicative (ZMod 2)) K L := ⟨fun g c x ↦ map_smul (e g) c x⟩
  have _ : SMulCommClass (Multiplicative (ZMod 2)) F L :=
    ⟨fun g c x ↦ by
      rw [← IsScalarTower.algebraMap_smul K c x, smul_comm, IsScalarTower.algebraMap_smul]⟩
  have _ : IsGaloisGroup (Multiplicative (ZMod 2)) K L := IsGaloisGroup.of_mulEquiv e fun _ _ ↦ rfl
  refine ⟨F, K, inferInstance, inferInstance, inferInstance, ⊥,
    PaperLib.AlgebraicGeometry.HopfTorsorClass.mk
      (galoisTorsor F K L (Multiplicative (ZMod 2))), ?_⟩
  rw [PaperLib.AlgebraicGeometry.HopfTorsorClass.descendsTo_iff]
  rintro ⟨α₀, hα₀⟩
  have _ : IsSepClosed (⊥ : IntermediateField F K) :=
    IsSepClosed.of_ringEquiv (IntermediateField.botEquiv F K).symm.toRingEquiv
  rw [Subsingleton.elim α₀ 1, PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange_one, eq_comm,
    PaperLib.AlgebraicGeometry.HopfTorsorClass.mk_eq_one_iff_nonempty_algHom] at hα₀
  obtain ⟨φ⟩ := hα₀
  let φL : L →ₐ[K] K := φ
  have hroot : Polynomial.IsRoot f (φL (AdjoinRoot.root f)) := by
    rw [Polynomial.IsRoot, ← Polynomial.coe_aeval_eq_eval]
    exact (aeval_algHom_apply φL (AdjoinRoot.root f) f).trans
      (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero])
  have hdeg := Polynomial.degree_eq_one_of_irreducible_of_root hirr hroot
  rw [Polynomial.degree_eq_natDegree hirr.ne_zero, show f.natDegree = 2 from
    natDegree_X_pow_sub_C (n := 2) _] at hdeg
  norm_num at hdeg

private lemma not_aeval_eq_zero_of_natDegree_lt_char {K A : Type u} [Field K] [CommRing A]
    [Nontrivial A] [Algebra K A] (p : ℕ) [CharP K p] {y : A}
    (hstep : ∀ P : K[X], aeval y P = 0 → aeval (y + 1) P = 0) :
    ∀ (d : ℕ) (P : K[X]), P.natDegree = d → d < p → P ≠ 0 → aeval y P ≠ 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro P hd hdp hP0 hroot
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · rw [eq_C_of_natDegree_eq_zero hd] at hP0 hroot
      rw [aeval_C, map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K A)] at hroot
      exact hP0 (by rw [hroot, map_zero])
    · let Q : K[X] := taylor 1 P - P
      have hQroot : aeval y Q = 0 := by simp [Q, taylor_apply, aeval_comp, hroot, hstep P hroot]
      have hQdeg : Q.natDegree < d := Nat.lt_of_le_of_lt (natDegree_le_iff_coeff_eq_zero.mpr
        fun k hk ↦ by
          rcases lt_or_eq_of_le (show d ≤ k by omega) with hlt | rfl
          · rw [coeff_sub, coeff_eq_zero_of_natDegree_lt
              ((natDegree_taylor P 1).trans_lt (hd ▸ hlt)),
              coeff_eq_zero_of_natDegree_lt (hd ▸ hlt), sub_zero]
          · rw [coeff_sub, ← hd, coeff_taylor_natDegree, ← coeff_natDegree, sub_self])
        (Nat.sub_lt hdpos zero_lt_one)
      have hQd1 : Q.coeff (d - 1) ≠ 0 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hdpos
        rw [Nat.add_sub_cancel, coeff_sub, taylor_coeff, eval_eq_sum_range' (lt_of_le_of_lt
          (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
            rw [hasseDeriv_coeff, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero])
          (Nat.lt_succ_self 1)),
          Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one, mul_one,
          hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul,
          hasseDeriv_coeff, add_comm 1 m, Nat.choose_succ_self_right, add_sub_cancel_left]
        exact mul_ne_zero (fun hc ↦ Nat.not_lt_of_ge
          (Nat.le_of_dvd hdpos ((CharP.cast_eq_zero_iff K p (m + 1)).mp (by simpa using hc))) hdp)
          (hd ▸ leadingCoeff_ne_zero.mpr hP0)
      exact ih Q.natDegree hQdeg Q rfl (hQdeg.trans hdp)
        (fun h0 ↦ hQd1 (by rw [h0, coeff_zero])) hQroot

private lemma exists_artinSchreier_generator {F K : Type u} [Field F] (p : ℕ) [Fact p.Prime]
    [Field K] [Algebra F K] [CharP K p]
    (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F
      (coordinateRing F (Multiplicative (ZMod p))) K)
    (htriv : PaperLib.AlgebraicGeometry.HopfTorsorClass.mk T ≠ 1) :
    ∃ (u : K) (y : T.carrier), (∀ w : K, w ^ p - w ≠ u) ∧ y ^ p - y = algebraMap K T.carrier u ∧
      ∀ g : Multiplicative (ZMod p),
        tensorCoordinateEquiv F (Multiplicative (ZMod p)) T.carrier
          (Comodule.coact (R := F) (C := coordinateRing F (Multiplicative (ZMod p))) y) g =
          y + (g.toAdd.val : T.carrier) := by
  classical
  let Γ := Multiplicative (ZMod p)
  let A := T.carrier
  have : Nontrivial A :=
    PaperLib.ComoduleAlgebra.IsHopfGaloisOver.nontrivial (F := F) (H := coordinateRing F Γ)
      (K := K) (A := A)
  have : Module.Finite K A :=
    PaperLib.ComoduleAlgebra.IsHopfGaloisOver.finite (F := F) (H := coordinateRing F Γ)
      (K := K) (A := A)
  have : Algebra.Etale K A :=
    PaperLib.ComoduleAlgebra.IsHopfGaloisOver.etale (F := F) (H := coordinateRing F Γ)
      (K := K) (A := A)
  have : CharP A p := charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K A) p
  have hK := T.isHopfGaloisOver.algebraMap_mem_coinvariants
  let evLift (g : Γ) : A ⊗[F] coordinateRing F Γ →ₐ[A] A :=
    Algebra.TensorProduct.lift (AlgHom.id A A) ((Algebra.ofId F A).comp (eval F Γ g))
      fun _ _ ↦ Commute.all _ _
  let evalAct (g : Γ) : A →ₐ[K] A :=
    (evLift g).restrictScalars K |>.comp (TauCeti.ComoduleAlgebra.coactAlgHomOver K hK)
  have hevalAct_apply (g : Γ) (a : A) :
      evalAct g a = evLift g (Comodule.coact (R := F) (C := coordinateRing F Γ) a) := by
    simp [evalAct]
  have hevalAct_base (g : Γ) (a : A) : evalAct g a =
      Comodule.basePointsRepresentation (R := F) (H := coordinateRing F Γ) A
        (toPoints F Γ g) a := by
    have hlid := congrArg (TensorProduct.lid F A)
      (Comodule.endOfPoint_one_tmul_eq_one_tmul_basePointsRepresentation
        (R := F) (H := coordinateRing F Γ) (M := A) (toPoints F Γ g) a)
    rw [TensorProduct.lid_tmul, one_smul] at hlid; rw [← hlid, hevalAct_apply]
    induction Comodule.coact (R := F) (C := coordinateRing F Γ) a
      using TensorProduct.inductionOn with
    | tmul x f => simp [evLift, Algebra.smul_def, mul_comm]
    | add u v hu hv => simp [hu, hv]
  let actHom : Γ →* (A →ₐ[K] A) :=
    { toFun := evalAct
      map_one' := by ext a; rw [hevalAct_base, map_one, map_one]; rfl
      map_mul' g h := by
        ext a; rw [hevalAct_base, map_mul, map_mul]
        exact (hevalAct_base g _).symm.trans (congrArg (evalAct g) (hevalAct_base h a).symm) }
  let _ : MulSemiringAction Γ A :=
    { smul g a := actHom g a
      one_smul a := by change actHom 1 a = a; rw [map_one]; rfl
      mul_smul g h a := by change actHom (g * h) a = _; rw [map_mul]; rfl
      smul_zero g := map_zero (actHom g), smul_add g := map_add (actHom g)
      smul_one g := map_one (actHom g), smul_mul g := map_mul (actHom g) }
  have _ : SMulCommClass Γ K A := ⟨fun g c a ↦ by
    change actHom g (c • a) = c • actHom g a
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, Algebra.smul_def]⟩
  have hcoact_smul (a : A) (g : Γ) :
      tensorCoordinateEquiv F Γ A (Comodule.coact (R := F) (C := coordinateRing F Γ) a) g =
        g • a := by
    change _ = evalAct g a; rw [hevalAct_apply]
    induction Comodule.coact (R := F) (C := coordinateRing F Γ) a
      using TensorProduct.inductionOn with
    | tmul x f => simp [evLift, tensorCoordinateEquiv_tmul]
    | add u v hu hv => simp [hu, hv]
  have hgal : (tensorCoordinateEquiv F Γ A).toAlgHom.comp (TauCeti.ComoduleAlgebra.galoisMap K hK) =
      TauCeti.MulSemiringAction.tensorToPi K A Γ := by
    apply Algebra.TensorProduct.ext'; intro a b; ext g
    simp [tensorCoordinateEquiv_tmul, hcoact_smul]
  have het : TauCeti.Algebra.IsFiniteEtaleTorsor Γ K A :=
    ⟨inferInstance, inferInstance, inferInstance, by
      rw [← hgal, AlgHom.coe_comp, AlgEquiv.coe_toAlgHom]
      exact (tensorCoordinateEquiv F Γ A).bijective.comp T.isHopfGaloisOver.bijective_galoisMap⟩
  obtain ⟨_, hinv, hfree⟩ := TauCeti.Algebra.isFiniteEtaleTorsor_iff.mp het
  obtain ⟨c, hc⟩ := TauCeti.MulSemiringAction.exists_sum_smul_eq_one hfree
  let χ : ZMod p →+* A := ZMod.castHom dvd_rfl A
  let g₁ : Γ := Multiplicative.ofAdd 1
  let y : A := -∑ m : ZMod p, χ m * (Multiplicative.ofAdd m • c)
  have hy_step : g₁ • y = y + 1 := by
    have hsum1 : ∑ m : ZMod p, Multiplicative.ofAdd m • c = 1 :=
      hc ▸ Fintype.sum_equiv Multiplicative.ofAdd _ _ fun _ ↦ rfl
    have hsmul : g₁ • y = -∑ m : ZMod p, χ m * (Multiplicative.ofAdd (1 + m) • c) := by
      change actHom g₁ (-∑ m : ZMod p, χ m * (Multiplicative.ofAdd m • c)) = _
      rw [map_neg, map_sum]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_mul, show actHom g₁ (χ m) = χ m by
        rw [ZMod.castHom_apply, ZMod.cast_eq_val]; exact map_natCast (actHom g₁) m.val]
      rw [show actHom g₁ (Multiplicative.ofAdd m • c) = g₁ • (Multiplicative.ofAdd m • c) from rfl,
        ← mul_smul, ← ofAdd_add]
    rw [hsmul, Fintype.sum_equiv (Equiv.addLeft (1 : ZMod p)) _
      (fun m ↦ χ (m - 1) * (Multiplicative.ofAdd m • c)) (fun m ↦ by simp)]
    simp only [map_sub, map_one, sub_mul, one_mul, Finset.sum_sub_distrib, hsum1]; ring
  have hy_act_nat (n : ℕ) : Multiplicative.ofAdd (n : ZMod p) • y = y + (n : A) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_comm (n : ZMod p) 1, ofAdd_add, mul_smul, ih, smul_add, hy_step,
        show g₁ • (n : A) = (n : A) from map_natCast (actHom g₁) n, Nat.cast_succ]; ring
  have hy_act (g : Γ) : g • y = y + (g.toAdd.val : A) := by
    simpa [ZMod.natCast_zmod_val, ofAdd_toAdd] using hy_act_nat g.toAdd.val
  obtain ⟨u, hu_eq⟩ := hinv.isInvariant (y ^ p - y) fun g ↦ by
    rw [smul_sub, smul_pow', hy_act, show (g.toAdd.val : A) = χ g.toAdd by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val], add_pow_char, ← map_pow, ZMod.pow_card]; ring
  have hno_root := not_aeval_eq_zero_of_natDegree_lt_char p fun P hP ↦ by
    have hg1 := Polynomial.aeval_algHom_apply (actHom g₁) y P
    change aeval (g₁ • y) P = g₁ • aeval y P at hg1; rw [← hy_step, hg1, hP, smul_zero]
  refine ⟨u, y, fun w hw ↦ htriv ?_, hu_eq.symm, fun g ↦ (hcoact_smul y g).trans (hy_act g)⟩
  rw [PaperLib.AlgebraicGeometry.HopfTorsorClass.mk_eq_one_iff_nonempty_algHom]
  let fu : K[X] := X ^ p - X - C u
  have hmonic_fu : fu.Monic := (show X ^ p - (X + C u) = fu by dsimp only [fu]; ring) ▸
    Polynomial.monic_X_pow_sub (by
      rw [Polynomial.degree_X_add_C]; exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hdeg_fu : fu.natDegree = p := by
    dsimp only [fu]
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt]
  let ψA : AdjoinRoot fu →ₐ[K] A := AdjoinRoot.liftAlgHom fu (Algebra.ofId K A) y (by
    change eval₂ (algebraMap K A) y (X ^ p - X - C u) = 0
    rw [eval₂_sub, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, ← hu_eq, sub_self])
  have hψA_inj : Function.Injective ψA := (injective_iff_map_eq_zero ψA).mpr fun z hz ↦ by
    let pb := AdjoinRoot.powerBasis' hmonic_fu
    let R : K[X] := ∑ i : Fin pb.dim, C (pb.basis.repr z i) * X ^ (i : ℕ)
    have hzR : z = aeval (AdjoinRoot.root fu) R := by
      conv_lhs => rw [← pb.basis.sum_repr z]
      simp [R, pb, PowerBasis.basis_eq_pow, AdjoinRoot.powerBasis'_gen, Algebra.smul_def]
    have haevalR : aeval y R = 0 := by
      rw [hzR, ← Polynomial.aeval_algHom_apply ψA] at hz; simpa [ψA] using hz
    by_cases hR0 : R = 0
    · rw [hzR, hR0, map_zero]
    · refine absurd haevalR (hno_root R.natDegree R rfl ?_ hR0)
      have hdim_eq : pb.dim = p := (AdjoinRoot.powerBasis'_dim hmonic_fu).trans hdeg_fu
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦ ?_)
        (Nat.sub_lt (Fact.out : p.Prime).pos zero_lt_one)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow]; have := i.isLt.trans_eq hdim_eq; omega
  let _ : Module.Finite K (AdjoinRoot fu) := (AdjoinRoot.powerBasis' hmonic_fu).finite
  have hfin_eq : Module.finrank K (AdjoinRoot fu) = Module.finrank K A := by
    rw [(AdjoinRoot.powerBasis' hmonic_fu).finrank, AdjoinRoot.powerBasis'_dim, hdeg_fu,
      PaperLib.ComoduleAlgebra.IsHopfGaloisOver.finrank_eq
        (F := F) (H := coordinateRing F Γ) (K := K) (A := A),
      LinearEquiv.finrank_eq (functionAlgEquiv F Γ).toLinearEquiv, Module.finrank_pi,
      ← Nat.card_eq_fintype_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hψA_surj : Function.Surjective ψA :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp
      (show Function.Injective ψA.toLinearMap from hψA_inj)
  let evW : AdjoinRoot fu →ₐ[K] K := AdjoinRoot.liftAlgHom fu (AlgHom.id K K) w (by
    change eval₂ (RingHom.id K) w (X ^ p - X - C u) = 0
    rw [eval₂_sub, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    exact sub_eq_zero.mpr hw)
  exact ⟨evW.comp (AlgEquiv.ofBijective ψA ⟨hψA_inj, hψA_surj⟩).symm.toAlgHom⟩

private lemma coact_actionComoduleAlgebra_eq_sum (F : Type u) (A : Type*) (Γ : Type)
    [CommRing F] [CommRing A] [Algebra F A] [Group Γ] [Fintype Γ] [MulSemiringAction Γ A]
    [SMulCommClass Γ F A] (x : A) :
    (let _ := actionComoduleAlgebra F A Γ
     Comodule.coact (R := F) (C := coordinateRing F Γ) x) =
      ∑ g : Γ, (g • x) ⊗ₜ[F] delta F Γ g := by
  classical
  let _ := actionComoduleAlgebra F A Γ
  apply (tensorCoordinateEquiv F Γ A).injective; ext g
  rw [tensorCoordinateEquiv_coact_actionComoduleAlgebra, map_sum, Finset.sum_apply]
  simp only [tensorCoordinateEquiv_tmul, functionAlgEquiv_delta, Pi.single_apply]
  rw [Finset.sum_eq_single g]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), map_one, mul_one]
  · intro h _ hhg; rw [ite_eq_right_iff.mpr (fun hgh ↦ absurd hgh.symm hhg), map_zero, mul_zero]
  · intro hg; exact absurd (Finset.mem_univ g) hg

private lemma artinSchreier_galoisTorsor_baseChange_equiv {F K K₀ : Type u} [Field F] (p : ℕ)
    [Fact p.Prime] [CharP F p] [Field K] [Algebra F K] [CharP K p] [Field K₀] [Algebra F K₀]
    [Algebra K₀ K] [IsScalarTower F K₀ K]
    (T : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F
      (coordinateRing F (Multiplicative (ZMod p))) K)
    {u₀ : K₀} {y : T.carrier} (hu : ∀ w : K, w ^ p - w ≠ algebraMap K₀ K u₀)
    (hy : y ^ p - y = algebraMap K T.carrier (algebraMap K₀ K u₀))
    (hy_coact : ∀ g : Multiplicative (ZMod p),
      tensorCoordinateEquiv F (Multiplicative (ZMod p)) T.carrier
        (Comodule.coact (R := F) (C := coordinateRing F (Multiplicative (ZMod p))) y) g =
        y + (g.toAdd.val : T.carrier)) :
    ∃ T₀ : PaperLib.AlgebraicGeometry.HopfGaloisTorsor F
      (coordinateRing F (Multiplicative (ZMod p))) K₀,
      Nonempty (PaperLib.AlgebraicGeometry.HopfGaloisTorsorEquiv
        (T₀.baseChange (IsScalarTower.toAlgHom F K₀ K)) T) := by
  classical
  have : Nontrivial T.carrier :=
    PaperLib.ComoduleAlgebra.IsHopfGaloisOver.nontrivial
      (F := F) (H := coordinateRing F (Multiplicative (ZMod p))) (K := K) (A := T.carrier)
  have : Module.Finite K T.carrier :=
    PaperLib.ComoduleAlgebra.IsHopfGaloisOver.finite
      (F := F) (H := coordinateRing F (Multiplicative (ZMod p))) (K := K) (A := T.carrier)
  have : CharP T.carrier p :=
    charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K T.carrier) p
  have : CharP K₀ p := charP_of_injective_algebraMap (algebraMap F K₀).injective p
  let _ : Algebra K₀ T.carrier :=
    RingHom.toAlgebra ((algebraMap K T.carrier).comp (algebraMap K₀ K))
  have _ : IsScalarTower K₀ K T.carrier := IsScalarTower.of_algebraMap_eq' rfl
  have hu₀ : ∀ w₀ : K₀, w₀ ^ p - w₀ ≠ u₀ := fun w₀ hw₀ ↦
    hu (algebraMap K₀ K w₀) (by simpa only [map_sub, map_pow] using congrArg (algebraMap K₀ K) hw₀)
  let f₀ : K₀[X] := X ^ p - X - C u₀
  have hirr₀ : Irreducible f₀ := TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C p hu₀
  have _ : Fact (Irreducible f₀) := ⟨hirr₀⟩
  have hy₀ : (AdjoinRoot.root f₀) ^ p - AdjoinRoot.root f₀ =
      algebraMap K₀ (AdjoinRoot f₀) u₀ := by
    have h0 := AdjoinRoot.eval₂_root f₀; dsimp only [f₀] at h0
    rwa [eval₂_sub, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h0
  have hgen₀ : K₀⟮AdjoinRoot.root f₀⟯ = ⊤ := IntermediateField.adjoin_root_eq_top f₀
  have _ : IsGalois K₀ (AdjoinRoot f₀) := TauCeti.ArtinSchreier.isGalois hy₀ hgen₀
  have hfin_L₀ : Module.finrank K₀ (AdjoinRoot f₀) = p :=
    TauCeti.ArtinSchreier.finrank_eq hy₀ hgen₀ hu₀
  have _ : FiniteDimensional K₀ (AdjoinRoot f₀) :=
    Module.finite_of_finrank_pos (hfin_L₀ ▸ (Fact.out : p.Prime).pos)
  let autEq := TauCeti.ArtinSchreier.autEquivZmod hy₀ hgen₀ hu₀
  let _ : MulSemiringAction (Multiplicative (ZMod p)) (AdjoinRoot f₀) :=
    MulSemiringAction.compHom (AdjoinRoot f₀) autEq.symm.toMonoidHom
  have _ : SMulCommClass (Multiplicative (ZMod p)) K₀ (AdjoinRoot f₀) :=
    ⟨fun g c x ↦ map_smul (autEq.symm g) c x⟩
  have _ : SMulCommClass (Multiplicative (ZMod p)) F (AdjoinRoot f₀) := ⟨fun g c x ↦ by
    rw [← IsScalarTower.algebraMap_smul K₀ c x, smul_comm, IsScalarTower.algebraMap_smul]⟩
  have _ : IsGaloisGroup (Multiplicative (ZMod p)) K₀ (AdjoinRoot f₀) :=
    IsGaloisGroup.of_mulEquiv autEq.symm fun _ _ ↦ rfl
  let T₀ := galoisTorsor F K₀ (AdjoinRoot f₀) (Multiplicative (ZMod p))
  refine ⟨T₀, ?_⟩
  rw [PaperLib.AlgebraicGeometry.HopfGaloisTorsor.baseChange_eq_baseChangeOfAlgebra
    (IsScalarTower.toAlgHom F K₀ K) (fun _ ↦ rfl) T₀]
  let T_bc := PaperLib.AlgebraicGeometry.HopfGaloisTorsor.baseChangeOfAlgebra (K := K₀) K T₀
  change Nonempty (PaperLib.AlgebraicGeometry.HopfGaloisTorsorEquiv T_bc T)
  have hy_u₀ : eval₂ (Algebra.ofId K₀ T.carrier) y f₀ = 0 := by
    change eval₂ (algebraMap K₀ T.carrier) y (X ^ p - X - C u₀) = 0
    rw [eval₂_sub, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, IsScalarTower.algebraMap_apply K₀ K, hy,
      sub_self]
  let φL₀ := AdjoinRoot.liftAlgHom f₀ (Algebra.ofId K₀ T.carrier) y hy_u₀
  have hφL₀_root : φL₀ (AdjoinRoot.root f₀) = y :=
    AdjoinRoot.liftAlgHom_root f₀ (Algebra.ofId K₀ T.carrier) y hy_u₀
  let Φ : K ⊗[K₀] AdjoinRoot f₀ →ₐ[K] T.carrier :=
    Algebra.TensorProduct.lift (Algebra.ofId K T.carrier) φL₀ fun _ _ ↦ Commute.all _ _
  let fu : K[X] := X ^ p - X - C (algebraMap K₀ K u₀)
  have hirr_u : Irreducible fu := TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C p hu
  have _ : Fact (Irreducible fu) := ⟨hirr_u⟩
  have hθ_root : eval₂ (Algebra.ofId K (K ⊗[K₀] AdjoinRoot f₀))
      ((1 : K) ⊗ₜ[K₀] AdjoinRoot.root f₀) fu = 0 := by
    change eval₂ (algebraMap K (K ⊗[K₀] AdjoinRoot f₀)) ((1 : K) ⊗ₜ[K₀] AdjoinRoot.root f₀)
      (X ^ p - X - C (algebraMap K₀ K u₀)) = 0
    rw [eval₂_sub, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C,
      show ((1 : K) ⊗ₜ[K₀] AdjoinRoot.root f₀) ^ p - ((1 : K) ⊗ₜ[K₀] AdjoinRoot.root f₀) =
        (1 : K) ⊗ₜ[K₀] ((AdjoinRoot.root f₀) ^ p - AdjoinRoot.root f₀) by
        rw [← Algebra.TensorProduct.includeRight_apply, ← map_pow, ← map_sub]; rfl, hy₀,
      show (1 : K) ⊗ₜ[K₀] algebraMap K₀ (AdjoinRoot f₀) u₀ =
        algebraMap K (K ⊗[K₀] AdjoinRoot f₀) (algebraMap K₀ K u₀) by
        rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply],
      sub_self]
  let θ := AdjoinRoot.liftAlgHom fu (Algebra.ofId K (K ⊗[K₀] AdjoinRoot f₀))
    ((1 : K) ⊗ₜ[K₀] AdjoinRoot.root f₀) hθ_root
  have hθ_apply_root : θ (AdjoinRoot.root fu) = (1 : K) ⊗ₜ[K₀] AdjoinRoot.root f₀ :=
    AdjoinRoot.liftAlgHom_root fu _ _ hθ_root
  have hψ_root : eval₂ (Algebra.ofId K T.carrier) y fu = 0 := by
    change eval₂ (algebraMap K T.carrier) y (X ^ p - X - C (algebraMap K₀ K u₀)) = 0
    rw [eval₂_sub, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hy, sub_self]
  let ψA := AdjoinRoot.liftAlgHom fu (Algebra.ofId K T.carrier) y hψ_root
  have hΦ_root : Φ ((1 : K) ⊗ₜ[K₀] AdjoinRoot.root f₀) = y := by
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul, hφL₀_root]
  have hΦθ : Φ.comp θ = ψA := AdjoinRoot.algHom_ext (by
    rw [AlgHom.comp_apply, hθ_apply_root, AdjoinRoot.liftAlgHom_root fu _ y hψ_root, hΦ_root])
  let _ : Module.Finite K (AdjoinRoot fu) := (AdjoinRoot.powerBasis hirr_u.ne_zero).finite
  have hfin_fu : Module.finrank K (AdjoinRoot fu) = p := by
    rw [(AdjoinRoot.powerBasis hirr_u.ne_zero).finrank, AdjoinRoot.powerBasis_dim]; dsimp only [fu]
    rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow_sub_X (Fact.out : p.Prime).one_lt]
  have hfin_KL₀ : Module.finrank K (K ⊗[K₀] AdjoinRoot f₀) = p := by
    rw [Module.finrank_baseChange, hfin_L₀]
  have hψA_inj : Function.Injective ψA := RingHom.injective ψA.toRingHom
  have hθ_inj : Function.Injective θ :=
    .of_comp (f := Φ) (by rw [← AlgHom.coe_comp, hΦθ]; exact hψA_inj)
  have hθ_bij : Function.Bijective θ := ⟨hθ_inj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hfin_fu.trans hfin_KL₀.symm)).mp (show Function.Injective θ.toLinearMap from hθ_inj)⟩
  have hfin_A : Module.finrank K T.carrier = p := by
    rw [PaperLib.ComoduleAlgebra.IsHopfGaloisOver.finrank_eq
        (F := F) (H := coordinateRing F (Multiplicative (ZMod p))) (K := K) (A := T.carrier),
      LinearEquiv.finrank_eq
        (functionAlgEquiv F (Multiplicative (ZMod p))).toLinearEquiv, Module.finrank_pi,
      ← Nat.card_eq_fintype_card, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hΦ_bij : Function.Bijective Φ := (Function.Bijective.of_comp_iff Φ hθ_bij).mp (by
    rw [← AlgHom.coe_comp, hΦθ]
    exact ⟨hψA_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hfin_fu.trans hfin_A.symm)).mp (show Function.Injective ψA.toLinearMap from hψA_inj)⟩)
  let eAlg : T_bc.carrier ≃ₐ[K] T.carrier := AlgEquiv.ofBijective Φ hΦ_bij
  refine ⟨{ toAlgEquiv := eAlg, map_coact' := ?_ }⟩
  have hK := T.isHopfGaloisOver.algebraMap_mem_coinvariants
  let _ : TauCeti.ComoduleAlgebra F (coordinateRing F (Multiplicative (ZMod p))) (AdjoinRoot f₀) :=
    actionComoduleAlgebra F (AdjoinRoot f₀) (Multiplicative (ZMod p))
  have hK₀ (c : K₀) :
      algebraMap K₀ (AdjoinRoot f₀) c ∈
        TauCeti.ComoduleAlgebra.coinvariants F (coordinateRing F (Multiplicative (ZMod p)))
          (AdjoinRoot f₀) :=
    T₀.isHopfGaloisOver.algebraMap_mem_coinvariants c
  let rhsF : K ⊗[K₀] AdjoinRoot f₀ →ₐ[F]
      T.carrier ⊗[F] coordinateRing F (Multiplicative (ZMod p)) :=
    (Algebra.TensorProduct.map (Φ.restrictScalars F)
      (AlgHom.id F (coordinateRing F (Multiplicative (ZMod p))))).comp
      ((TauCeti.ComoduleAlgebra.baseChangeCoact K hK₀).restrictScalars F)
  let rhsHom : K ⊗[K₀] AdjoinRoot f₀ →ₐ[K]
      T.carrier ⊗[F] coordinateRing F (Multiplicative (ZMod p)) :=
    { toRingHom := rhsF.toRingHom
      commutes' c := by
        change rhsF (c ⊗ₜ[K₀] 1) = algebraMap K T.carrier c ⊗ₜ[F] 1; dsimp only [rhsF]
        rw [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
          TauCeti.ComoduleAlgebra.baseChangeCoact_tmul, TauCeti.ComoduleAlgebra.coact_one]
        change Algebra.TensorProduct.map (Φ.restrictScalars F) _
          ((Algebra.TensorProduct.assoc F K₀ K K (AdjoinRoot f₀) _).symm (c ⊗ₜ[K₀] (1 ⊗ₜ[F] 1))) = _
        rw [Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.map_tmul,
          AlgHom.coe_restrictScalars', AlgHom.id_apply, Algebra.TensorProduct.lift_tmul,
          map_one, mul_one, Algebra.ofId_apply] }
  have hcomp_θ :
      ((TauCeti.ComoduleAlgebra.coactAlgHomOver K hK).comp Φ).comp θ = rhsHom.comp θ := by
    apply AdjoinRoot.algHom_ext
    apply (tensorCoordinateEquiv F (Multiplicative (ZMod p)) T.carrier).injective; ext g
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, hθ_apply_root, hΦ_root,
      TauCeti.ComoduleAlgebra.coactAlgHomOver_apply, hy_coact]
    change _ = tensorCoordinateEquiv F (Multiplicative (ZMod p)) T.carrier
      (rhsF ((1 : K) ⊗ₜ[K₀] AdjoinRoot.root f₀)) g
    dsimp only [rhsF]
    rw [AlgHom.comp_apply, AlgHom.coe_restrictScalars',
      TauCeti.ComoduleAlgebra.baseChangeCoact_tmul,
      coact_actionComoduleAlgebra_eq_sum F (AdjoinRoot f₀) (Multiplicative (ZMod p))
        (AdjoinRoot.root f₀)]
    simp only [TensorProduct.tmul_sum, map_sum, Finset.sum_apply,
      Algebra.TensorProduct.assoc_symm_tmul, Algebra.TensorProduct.map_tmul,
      AlgHom.coe_restrictScalars', AlgHom.id_apply, tensorCoordinateEquiv_tmul,
      functionAlgEquiv_delta, Pi.single_apply]
    rw [Finset.sum_eq_single g]
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), map_one, mul_one,
        show g • AdjoinRoot.root f₀ = AdjoinRoot.root f₀ + (ZMod.cast g.toAdd : AdjoinRoot f₀) from
          TauCeti.ArtinSchreier.autEquivZmod_symm_apply hy₀ hgen₀ hu₀ g,
        Algebra.TensorProduct.lift_tmul, map_one, one_mul, map_add, hφL₀_root, ZMod.cast_eq_val,
        map_natCast]
    · intro h _ hhg; rw [ite_eq_right_iff.mpr (fun hgh ↦ absurd hgh.symm hhg), map_zero, mul_zero]
    · intro hg; exact absurd (Finset.mem_univ g) hg
  intro z
  obtain ⟨w, hw⟩ := hθ_bij.2 z
  have hz := AlgHom.congr_fun hcomp_θ w
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
    TauCeti.ComoduleAlgebra.coactAlgHomOver_apply, hw] at hz
  have hcoact_z : Comodule.coact (R := F) (C := coordinateRing F (Multiplicative (ZMod p))) z =
      TauCeti.ComoduleAlgebra.baseChangeCoact K hK₀ z :=
    TauCeti.ComoduleAlgebra.coact_baseChange (B' := K) hK₀ z
  exact hz.trans (by rw [hcoact_z]; rfl)

/-- **Artin–Schreier curve descent**: over any field `F` of prime characteristic `p` and any field
extension `K/F`, every `coordinateRing F (Multiplicative (ZMod p))`-torsor class over `K` descends
to an intermediate field $K_0 \subseteq K$ of transcendence degree $\mathrm{trdeg}_F(K_0) \le 1$. -/
theorem exists_descendsTo_trdeg_le_one_of_charP {F K : Type u} [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] [Field K] [Algebra F K]
    (α : PaperLib.AlgebraicGeometry.HopfTorsorClass F
      (coordinateRing F (Multiplicative (ZMod p))) K) :
    ∃ K₀ : IntermediateField F K, α.DescendsTo K₀ ∧ Algebra.trdeg F K₀ ≤ 1 := by
  have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  by_cases htriv : α = 1
  · refine ⟨⊥, (PaperLib.AlgebraicGeometry.HopfTorsorClass.descendsTo_iff _ _).mpr
      ⟨1, by rw [PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange_one, htriv]⟩, ?_⟩
    rw [AlgEquiv.trdeg_eq (IntermediateField.botEquiv F K), trdeg_eq_zero]; exact zero_le_one
  obtain ⟨T, rfl⟩ := PaperLib.AlgebraicGeometry.HopfTorsorClass.exists_rep α
  obtain ⟨u, y, hu, hy, hy_coact⟩ := exists_artinSchreier_generator p T htriv
  let K₀ : IntermediateField F K := F⟮u⟯
  let u₀ : K₀ := ⟨u, IntermediateField.mem_adjoin_simple_self F u⟩
  have hval_eq : IsScalarTower.toAlgHom F K₀ K = K₀.val := AlgHom.ext fun _ ↦ rfl
  obtain ⟨T₀, hT₀⟩ := artinSchreier_galoisTorsor_baseChange_equiv p T (u₀ := u₀) hu hy hy_coact
  refine ⟨K₀, (PaperLib.AlgebraicGeometry.HopfTorsorClass.descendsTo_iff _ _).mpr
    ⟨PaperLib.AlgebraicGeometry.HopfTorsorClass.mk T₀, ?_⟩, ?_⟩
  · rw [← hval_eq, PaperLib.AlgebraicGeometry.HopfTorsorClass.baseChange_mk,
      PaperLib.AlgebraicGeometry.HopfTorsorClass.mk_eq_mk_iff]
    exact hT₀
  · by_cases hu_tr : Transcendental F u
    · exact (Transcendental.trdeg_adjoin_eq_one hu_tr).le
    · rw [Transcendental, not_not] at hu_tr
      have : Algebra.IsAlgebraic F K₀ :=
        IntermediateField.isAlgebraic_adjoin_simple hu_tr.isIntegral
      rw [trdeg_eq_zero]; exact zero_le_one

end TauCeti.ConstantGroup
