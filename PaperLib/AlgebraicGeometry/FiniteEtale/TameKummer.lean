module

public import PaperLib.AlgebraicGeometry.FiniteEtale.TameCovering
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Basic

import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Etale.StandardEtale
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import TauCeti.AlgebraicGeometry.Scheme.DiscreteValuationStalk
import TauCeti.AlgebraicGeometry.Scheme.StalkSpecializes
import TauCeti.FieldTheory.IntermediateField.Adjoin.Defs
import TauCeti.RingTheory.DiscreteValuationRing.BaseChange.Unramified
import TauCeti.RingTheory.DiscreteValuationRing.Kummer
import TauCeti.RingTheory.Etale.AdjoinRoot
import TauCeti.RingTheory.RamificationInertia.Bijective

/-!
# Multi-Kummer Tame Coverings, Split-Torus Tameness, and Positive Witnesses

Under standard Lean axioms, development of standard tame Kummer coverings, the DVR Multi-Kummer
Tameness Theorem,
unconditional scheme-level tameness of standard tame coverings and split-torus Kummer isogenies,
and positive non-isomorphism and non-constant tame local system witnesses in characteristic `3`:

1. **Standard tame coverings**: `standardTameCoverAlgebra`, `standardTameCoverHom`,
   `IsStandardTameCovering`, `isStandardTameCovering_iff`, `isStandardTameCovering_singleRoot`,
   `finite_standardTameCoverAlgebra`, `etale_standardTameCoverAlgebra`, and
   `isStandardTameCovering_specMap_torusMultiPowAlgHom`.
2. **DVR Multi-Kummer Tameness Theorem**: `isTamelyRamifiedWRT_of_adjoin_pow_eq`, proving that
   adjoining `e i`-th roots of elements of `Kˣ` with residue-invertible exponents `e i` yields a
   finite, separable, tamely ramified extension over any discrete valuation ring `A`.
3. **Unconditional scheme-level tameness**: `isTameFiniteEtaleCover_standardTameCoverHom`,
   `isTameFiniteEtaleCover_of_isStandardTameCovering`,
   `isTameFiniteEtaleCover_torusMultiPowIsogeny`, and `isTameFiniteEtaleCover_torusPowIsogeny`.
4. **Positive characteristic-`3` witnesses**:
   `isTameFiniteEtaleCover_torusPowIsogeny_zmod3` (tame, surjective, non-iso), and
   `isTameLocalSystem_and_not_isConstant_zmod3` (non-constant tame local system on `𝔾ₘ¹` over
   `𝔽₃`).
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped IntermediateField TensorProduct

universe u v w

namespace AlgebraicGeometry.FiniteEtale

/-! ### 1. Standard Tame Coverings -/

section StandardTameCoverings

/-- Standard tame covering algebra `R[T_1, ..., T_n] / (T_1^{e_1} - π_1, ..., T_n^{e_n} - π_n)`
adjoining `e i`-th roots of units `π : Fin n → Rˣ`. -/
noncomputable abbrev standardTameCoverAlgebra (R : Type u) [CommRing R] {n : ℕ}
    (π : Fin n → Rˣ) (e : Fin n → ℕ) : Type u :=
  MvPolynomial (Fin n) R ⧸
    Ideal.span (Set.range fun i : Fin n ↦ MvPolynomial.X i ^ e i - MvPolynomial.C (π i : R))

/-- The affine covering morphism `Spec(standardTameCoverAlgebra R π e) ⟶ Spec R`. -/
noncomputable def standardTameCoverHom (R : Type u) [CommRing R] {n : ℕ}
    (π : Fin n → Rˣ) (e : Fin n → ℕ) :
    Spec (.of (standardTameCoverAlgebra R π e)) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (standardTameCoverAlgebra R π e)))

@[simp]
theorem standardTameCoverHom_def (R : Type u) [CommRing R] {n : ℕ}
    (π : Fin n → Rˣ) (e : Fin n → ℕ) :
    standardTameCoverHom R π e =
      Spec.map (CommRingCat.ofHom (algebraMap R (standardTameCoverAlgebra R π e))) := (rfl)

/-- A morphism `f : Y ⟶ Spec R` is a **standard tame covering** relative to characteristic `p` if
`Y` is isomorphic over `Spec R` to `Spec(standardTameCoverAlgebra R π e)` for units
`π : Fin n → Rˣ` and tame exponents `∀ i, IsTameIndex p (e i)`. -/
def IsStandardTameCovering (p : ℕ) {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of R)) : Prop :=
  ∃ (n : ℕ) (π : Fin n → Rˣ) (e : Fin n → ℕ),
    (∀ i, IsTameIndex p (e i)) ∧
      ∃ iso : Y ≅ Spec (.of (standardTameCoverAlgebra R π e)),
        iso.hom ≫ standardTameCoverHom R π e = f

theorem isStandardTameCovering_iff (p : ℕ) {R : Type u} [CommRing R] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of R)) :
    IsStandardTameCovering p f ↔
      ∃ (n : ℕ) (π : Fin n → Rˣ) (e : Fin n → ℕ),
        (∀ i, IsTameIndex p (e i)) ∧
          ∃ iso : Y ≅ Spec (.of (standardTameCoverAlgebra R π e)),
            iso.hom ≫ standardTameCoverHom R π e = f := Iff.rfl

private lemma isStandardTameCovering_of_ringEquiv {p : ℕ} {R S : Type u} [CommRing R] [CommRing S]
    {n : ℕ} (π : Fin n → Rˣ) {e : Fin n → ℕ} (he : ∀ i, IsTameIndex p (e i))
    (f : R →+* S) (eRing : standardTameCoverAlgebra R π e ≃+* S)
    (hcomm : ∀ r : R, eRing (algebraMap R _ r) = f r) :
    IsStandardTameCovering p (Spec.map (CommRingCat.ofHom f)) := by
  refine ⟨n, π, e, he, Scheme.Spec.mapIso eRing.toCommRingCatIso.op, ?_⟩
  rw [standardTameCoverHom, Functor.mapIso_hom]
  change Spec.map eRing.toCommRingCatIso.hom ≫ _ = _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hcomm))

/-- Every single-root `TauCeti.standardTameCover R u k` with `IsTameIndex p k` induces a standard
tame covering `Spec(R[x]/(x^k - u)) ⟶ Spec R`. -/
theorem isStandardTameCovering_singleRoot {p : ℕ} {R : Type u} [CommRing R] (u : Rˣ) {k : ℕ}
    (hk : IsTameIndex p k) :
    IsStandardTameCovering p
      (Spec.map (CommRingCat.ofHom (algebraMap R (TauCeti.standardTameCover R (u : R) k)))) := by
  let I : Ideal (MvPolynomial (Fin 1) R) :=
    Ideal.span (Set.range fun i : Fin 1 ↦ MvPolynomial.X i ^ k - MvPolynomial.C (u : R))
  let Q := MvPolynomial (Fin 1) R ⧸ I
  let A := TauCeti.standardTameCover R (u : R) k
  let fwdPoly : MvPolynomial (Fin 1) R →ₐ[R] A :=
    MvPolynomial.aeval fun _ : Fin 1 ↦ AdjoinRoot.root (Polynomial.X ^ k - Polynomial.C (u : R))
  have hfwdKer : I ≤ RingHom.ker fwdPoly.toRingHom := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
      map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
    have h0 := AdjoinRoot.eval₂_root (Polynomial.X ^ k - Polynomial.C (u : R))
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h0
    rwa [AdjoinRoot.algebraMap_eq]
  let fwd : Q →ₐ[R] A := Ideal.Quotient.liftₐ I fwdPoly (fun _ hx ↦ hfwdKer hx)
  let x₀ : Q := Ideal.Quotient.mk I (MvPolynomial.X 0)
  have hx₀ : x₀ ^ k - algebraMap R Q (u : R) = 0 := by
    have hmk : Ideal.Quotient.mk I
        ((MvPolynomial.X 0 : MvPolynomial (Fin 1) R) ^ k - MvPolynomial.C (u : R)) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨0, rfl⟩)
    rw [map_sub, map_pow] at hmk; exact hmk
  let bwd : A →ₐ[R] Q := AdjoinRoot.liftAlgHom _ (Algebra.ofId R Q) x₀ (by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]; exact hx₀)
  let eAlg : Q ≃ₐ[R] A := AlgEquiv.ofAlgHom fwd bwd
    (AdjoinRoot.algHom_ext (by
      rw [AlgHom.comp_apply, AlgHom.id_apply, AdjoinRoot.liftAlgHom_root]
      exact MvPolynomial.aeval_X _ 0))
    (Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim i 0
      change bwd (fwdPoly (MvPolynomial.X 0)) = x₀
      have hX : fwdPoly (MvPolynomial.X 0) =
          AdjoinRoot.root (Polynomial.X ^ k - Polynomial.C (u : R)) := MvPolynomial.aeval_X _ 0
      rw [hX]; exact AdjoinRoot.liftAlgHom_root _ _ _ _))
  exact isStandardTameCovering_of_ringEquiv
    (fun _ ↦ u) (fun _ ↦ hk) _ eAlg.toRingEquiv eAlg.commutes

/-- Iterated `standardTameCoverAlgebra` isomorphism for inductive finiteness and étaleness. -/
private noncomputable def standardTameCoverAlgebraStepEquiv (R : Type u) [CommRing R] {n : ℕ}
    (π : Fin (n + 1) → Rˣ) (e : Fin (n + 1) → ℕ) :
    TauCeti.standardTameCover
        (standardTameCoverAlgebra R (fun i : Fin n ↦ π i.castSucc) (fun i ↦ e i.castSucc))
        (algebraMap R _ (π (Fin.last n) : R)) (e (Fin.last n)) ≃ₐ[R]
      standardTameCoverAlgebra R π e := by
  let Qn := standardTameCoverAlgebra R (fun i : Fin n ↦ π i.castSucc) (fun i ↦ e i.castSucc)
  let Q := standardTameCoverAlgebra R π e
  let In : Ideal (MvPolynomial (Fin n) R) :=
    Ideal.span (Set.range fun i : Fin n ↦
      MvPolynomial.X i ^ e i.castSucc - MvPolynomial.C (π i.castSucc : R))
  let I : Ideal (MvPolynomial (Fin (n + 1)) R) :=
    Ideal.span (Set.range fun i : Fin (n + 1) ↦
      MvPolynomial.X i ^ e i - MvPolynomial.C (π i : R))
  let xQ : Fin (n + 1) → Q := fun i ↦ Ideal.Quotient.mk I (MvPolynomial.X i)
  have hxQ_pow (i : Fin (n + 1)) : xQ i ^ e i = algebraMap R Q (π i : R) := by
    apply sub_eq_zero.mp
    have hmk : Ideal.Quotient.mk I
        ((MvPolynomial.X i : MvPolynomial (Fin (n + 1)) R) ^ e i - MvPolynomial.C (π i : R)) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨i, rfl⟩)
    rw [map_sub, map_pow] at hmk; exact hmk
  let inclPoly : MvPolynomial (Fin n) R →ₐ[R] Q :=
    MvPolynomial.aeval fun i : Fin n ↦ xQ i.castSucc
  have hinclKer : In ≤ RingHom.ker inclPoly.toRingHom := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
      map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hxQ_pow i.castSucc, sub_self]
  let incl : Qn →ₐ[R] Q := Ideal.Quotient.liftₐ In inclPoly (fun _ hx ↦ hinclKer hx)
  let : Algebra Qn Q := incl.toRingHom.toAlgebra
  have : IsScalarTower R Qn Q := .of_algebraMap_eq fun r ↦ (incl.commutes r).symm
  let A := TauCeti.standardTameCover Qn (algebraMap R Qn (π (Fin.last n) : R)) (e (Fin.last n))
  have hroot : Polynomial.aeval (xQ (Fin.last n))
      (Polynomial.X ^ e (Fin.last n) -
        Polynomial.C (algebraMap R Qn (π (Fin.last n) : R))) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hxQ_pow (Fin.last n)]
    change algebraMap R Q (π (Fin.last n) : R) - incl (algebraMap R Qn (π (Fin.last n) : R)) = 0
    rw [incl.commutes, sub_self]
  let fwdQn : A →ₐ[Qn] Q := AdjoinRoot.liftAlgHom _ (Algebra.ofId Qn Q) (xQ (Fin.last n)) hroot
  let fwd : A →ₐ[R] Q := fwdQn.restrictScalars R
  have hfwd_root : fwd (AdjoinRoot.root _) = xQ (Fin.last n) :=
    AdjoinRoot.liftAlgHom_root _ (Algebra.ofId Qn Q) (xQ (Fin.last n)) hroot
  have hfwd_alg (q : Qn) : fwd (algebraMap Qn A q) = incl q := fwdQn.commutes q
  let yA : Fin (n + 1) → A := Fin.lastCases
    (AdjoinRoot.root (Polynomial.X ^ e (Fin.last n) -
      Polynomial.C (algebraMap R Qn (π (Fin.last n) : R))))
    (fun i : Fin n ↦ algebraMap Qn A (Ideal.Quotient.mk In (MvPolynomial.X i)))
  have hyA_pow (i : Fin (n + 1)) : yA i ^ e i = algebraMap R A (π i : R) := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [yA, Fin.lastCases_last]
      have h0 := AdjoinRoot.eval₂_root (Polynomial.X ^ e (Fin.last n) -
        Polynomial.C (algebraMap R Qn (π (Fin.last n) : R)))
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero,
        ← AdjoinRoot.algebraMap_eq, ← IsScalarTower.algebraMap_apply] at h0
      exact h0
    · simp only [yA, Fin.lastCases_castSucc]
      rw [← map_pow]
      have hmk : Ideal.Quotient.mk In
          ((MvPolynomial.X j : MvPolynomial (Fin n) R) ^ e j.castSucc -
            MvPolynomial.C (π j.castSucc : R)) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨j, rfl⟩)
      rw [map_sub, map_pow, sub_eq_zero] at hmk
      rw [hmk]; exact (IsScalarTower.algebraMap_apply R Qn A (π j.castSucc : R)).symm
  let bwdPoly : MvPolynomial (Fin (n + 1)) R →ₐ[R] A := MvPolynomial.aeval yA
  have hbwdKer : I ≤ RingHom.ker bwdPoly.toRingHom := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
      map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, hyA_pow i, sub_self]
  let bwd : Q →ₐ[R] A := Ideal.Quotient.liftₐ I bwdPoly (fun _ hx ↦ hbwdKer hx)
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply Ideal.Quotient.algHom_ext R; apply MvPolynomial.algHom_ext; intro i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change fwd (bwdPoly (MvPolynomial.X (Fin.last n))) = xQ (Fin.last n)
      simp only [bwdPoly, MvPolynomial.aeval_X, yA, Fin.lastCases_last]
      exact hfwd_root
    · change fwd (bwdPoly (MvPolynomial.X j.castSucc)) = xQ j.castSucc
      simp only [bwdPoly, MvPolynomial.aeval_X, yA, Fin.lastCases_castSucc]
      rw [hfwd_alg]; exact MvPolynomial.aeval_X _ j
  · apply AlgHom.ext; intro a
    have hQn : ∀ q : Qn, bwd (fwd (algebraMap Qn A q)) = algebraMap Qn A q := by
      intro q
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
      induction p using MvPolynomial.induction_on with
      | C c =>
        change bwd (fwd (algebraMap Qn A (algebraMap R Qn c))) =
          algebraMap Qn A (algebraMap R Qn c)
        rw [← IsScalarTower.algebraMap_apply R Qn A, fwd.commutes, bwd.commutes]
      | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
      | mul_X p j ih =>
        simp only [map_mul, ih]; congr 1
        rw [hfwd_alg]
        have h1 : incl (Ideal.Quotient.mk In (MvPolynomial.X j)) = xQ j.castSucc :=
          MvPolynomial.aeval_X _ j
        rw [h1]; change bwdPoly (MvPolynomial.X j.castSucc) = _; simp [bwdPoly, yA]; rfl
    let g1 : A →ₐ[Qn] A := { (bwd.comp fwd).toRingHom with commutes' := hQn }
    have hEq : g1 = AlgHom.id Qn A := AdjoinRoot.algHom_ext <| by
      change bwd (fwd (AdjoinRoot.root _)) = AdjoinRoot.root _
      rw [hfwd_root]; change bwdPoly (MvPolynomial.X (Fin.last n)) = _; simp [bwdPoly, yA]
    exact DFunLike.congr_fun hEq a

/-- For positive exponents `∀ i, 0 < e i`, `standardTameCoverAlgebra R π e` is finite over
`R`. -/
theorem finite_standardTameCoverAlgebra (R : Type u) [CommRing R] :
    ∀ {n : ℕ} (π : Fin n → Rˣ) {e : Fin n → ℕ}, (∀ i, 0 < e i) →
      Module.Finite R (standardTameCoverAlgebra R π e)
  | 0, π, e, _ => by
    let Q := standardTameCoverAlgebra R π e
    let bwd : Q →ₐ[R] R :=
      Ideal.Quotient.liftₐ _ (MvPolynomial.aeval Fin.elim0) fun x hx ↦ by
        have hI : Ideal.span (Set.range fun i : Fin 0 ↦
            MvPolynomial.X i ^ e i - MvPolynomial.C (π i : R)) = ⊥ := by
          simp [Set.range_eq_empty]
        rw [hI, Ideal.mem_bot] at hx; simp [hx]
    let eAlg : R ≃ₐ[R] Q := AlgEquiv.ofAlgHom (Algebra.ofId R Q) bwd
      (Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun i ↦ Fin.elim0 i))
      (AlgHom.ext fun r ↦ bwd.commutes r)
    exact Module.Finite.equiv eAlg.toLinearEquiv
  | n + 1, π, e, he => by
    let Qn := standardTameCoverAlgebra R (fun i : Fin n ↦ π i.castSucc) (fun i ↦ e i.castSucc)
    have : Module.Finite R Qn := finite_standardTameCoverAlgebra R _ fun i ↦ he i.castSucc
    have : NeZero (e (Fin.last n)) := ⟨(he (Fin.last n)).ne'⟩
    have : Module.Finite Qn (TauCeti.standardTameCover Qn
        (algebraMap R Qn (π (Fin.last n) : R)) (e (Fin.last n))) := inferInstance
    have : Module.Finite R (TauCeti.standardTameCover Qn
        (algebraMap R Qn (π (Fin.last n) : R)) (e (Fin.last n))) := Module.Finite.trans Qn _
    exact Module.Finite.equiv (standardTameCoverAlgebraStepEquiv R π e).toLinearEquiv

/-- For positive exponents invertible in `R`, `standardTameCoverAlgebra R π e` is étale over
`R`. -/
theorem etale_standardTameCoverAlgebra (R : Type u) [CommRing R] :
    ∀ {n : ℕ} (π : Fin n → Rˣ) {e : Fin n → ℕ},
      (∀ i, 0 < e i ∧ IsUnit ((e i : ℕ) : R)) →
      Algebra.Etale R (standardTameCoverAlgebra R π e)
  | 0, π, e, _ => by
    let Q := standardTameCoverAlgebra R π e
    let bwd : Q →ₐ[R] R :=
      Ideal.Quotient.liftₐ _ (MvPolynomial.aeval Fin.elim0) fun x hx ↦ by
        have hI : Ideal.span (Set.range fun i : Fin 0 ↦
            MvPolynomial.X i ^ e i - MvPolynomial.C (π i : R)) = ⊥ := by
          simp [Set.range_eq_empty]
        rw [hI, Ideal.mem_bot] at hx; simp [hx]
    let eAlg : R ≃ₐ[R] Q := AlgEquiv.ofAlgHom (Algebra.ofId R Q) bwd
      (Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun i ↦ Fin.elim0 i))
      (AlgHom.ext fun r ↦ bwd.commutes r)
    exact Algebra.Etale.of_equiv eAlg
  | n + 1, π, e, he => by
    let Qn := standardTameCoverAlgebra R (fun i : Fin n ↦ π i.castSucc) (fun i ↦ e i.castSucc)
    have : Algebra.Etale R Qn := etale_standardTameCoverAlgebra R _ fun i ↦ he i.castSucc
    have hu : IsUnit (algebraMap R Qn (π (Fin.last n) : R)) := (π (Fin.last n)).isUnit.map _
    have heu : IsUnit ((e (Fin.last n) : ℕ) : Qn) := by
      simpa using (he (Fin.last n)).2.map (algebraMap R Qn)
    have : Algebra.Etale Qn (TauCeti.standardTameCover Qn
        (algebraMap R Qn (π (Fin.last n) : R)) (e (Fin.last n))) :=
      TauCeti.standardTameCover_etale hu heu
    have : Algebra.Etale R (TauCeti.standardTameCover Qn
        (algebraMap R Qn (π (Fin.last n) : R)) (e (Fin.last n))) := Algebra.Etale.comp R Qn _
    exact Algebra.Etale.of_equiv (standardTameCoverAlgebraStepEquiv R π e)

private def TorusMultiTarget (k : Type u) [CommRing k] {n : ℕ} (_e : Fin n → ℕ) : Type u :=
  splitTorusRing k n

private noncomputable instance instCommRingTorusMultiTarget (k : Type u) [CommRing k] {n : ℕ}
    (e : Fin n → ℕ) : CommRing (TorusMultiTarget k e) :=
  inferInstanceAs (CommRing (splitTorusRing k n))

private noncomputable instance instAlgebraTorusMultiTarget (k : Type u) [CommRing k] {n : ℕ}
    (e : Fin n → ℕ) : Algebra (splitTorusRing k n) (TorusMultiTarget k e) :=
  (torusMultiPowAlgHom k e).toRingHom.toAlgebra

/-- Ring isomorphism identifying `standardTameCoverAlgebra (splitTorusRing k n) _ e`
with `splitTorusRing k n` over `torusMultiPowAlgHom k e`. -/
private noncomputable def standardTameCoverEquivTorusRing (k : Type u) [CommRing k] {n : ℕ}
    {e : Fin n → ℕ} (he : ∀ i, 0 < e i) :
    standardTameCoverAlgebra (splitTorusRing k n) (torusCoordUnit k) e ≃ₐ[splitTorusRing k n]
      TorusMultiTarget k e := by
  let R := splitTorusRing k n
  let π : Fin n → Rˣ := torusCoordUnit k
  let I : Ideal (MvPolynomial (Fin n) R) :=
    Ideal.span (Set.range fun i : Fin n ↦ MvPolynomial.X i ^ e i - MvPolynomial.C (π i : R))
  let Q := MvPolynomial (Fin n) R ⧸ I
  let T := TorusMultiTarget k e
  let fwdPoly : MvPolynomial (Fin n) R →ₐ[R] T :=
    MvPolynomial.aeval (R := R) (S₁ := T) fun i ↦ (π i : R)
  have hfwdKer : I ≤ RingHom.ker fwdPoly.toRingHom := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
      map_pow]
    have hX : fwdPoly (MvPolynomial.X i) = (π i : R) := MvPolynomial.aeval_X _ i
    have hC : fwdPoly (MvPolynomial.C (π i : R)) = torusMultiPowAlgHom k e (π i : R) :=
      MvPolynomial.aeval_C _ (π i : R)
    rw [hX, hC]; change (π i : R) ^ e i - torusMultiPowAlgHom k e (π i : R) = 0
    rw [coe_torusCoordUnit, torusMultiPowAlgHom_single, sub_self]
  let fwd : Q →ₐ[R] T := Ideal.Quotient.liftₐ I fwdPoly (fun _ hx ↦ hfwdKer hx)
  let x : Fin n → Q := fun i ↦ Ideal.Quotient.mk I (MvPolynomial.X i)
  have hxPow (i : Fin n) : x i ^ e i = algebraMap R Q (π i : R) := by
    apply sub_eq_zero.mp
    have hmk : Ideal.Quotient.mk I
        ((MvPolynomial.X i : MvPolynomial (Fin n) R) ^ e i - MvPolynomial.C (π i : R)) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨i, rfl⟩)
    rw [map_sub, map_pow] at hmk; exact hmk
  let u : Fin n → Qˣ := fun i ↦
    Units.mkOfMulEqOne (x i) (algebraMap R Q ((π i)⁻¹ : Rˣ) * x i ^ (e i - 1)) (by
      have hpow : x i * x i ^ (e i - 1) = algebraMap R Q (π i : R) := by
        rw [← pow_succ', Nat.sub_add_cancel (he i), hxPow i]
      calc x i * (algebraMap R Q ((π i)⁻¹ : Rˣ) * x i ^ (e i - 1))
          = algebraMap R Q ((π i)⁻¹ : Rˣ) * (x i * x i ^ (e i - 1)) := by ring
        _ = algebraMap R Q (((π i)⁻¹ : Rˣ) * (π i : R)) := by rw [hpow, map_mul]
        _ = 1 := by simp)
  let bwdK : R →ₐ[k] Q := ((TauCeti.SplitTorus.pointsMulEquiv (R := k) (A := Q)).symm u).ofConv
  have hbwd_single (i : Fin n) : bwdK (π i : R) = x i := by
    rw [coe_torusCoordUnit, TauCeti.SplitTorus.pointsMulEquiv_symm_apply_single]; rfl
  have hbwd_comm : bwdK.comp (torusMultiPowAlgHom k e) = (Algebra.ofId R Q).restrictScalars k :=
    splitTorusAlgHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, coe_torusCoordUnit, torusMultiPowAlgHom_single, map_pow]
      change bwdK (π i : R) ^ e i = algebraMap R Q (π i : R); rw [hbwd_single i, hxPow i]
  let bwd : T →ₐ[R] Q :=
    { bwdK.toRingHom with
      commutes' := fun r ↦ by
        change bwdK (torusMultiPowAlgHom k e r) = algebraMap R Q r
        simpa [AlgHom.comp_apply] using DFunLike.congr_fun hbwd_comm r }
  let fwdK : Q →ₐ[k] R :=
    { fwd.toRingHom with
      commutes' := fun c ↦ by
        change fwd (algebraMap R Q (algebraMap k R c)) = algebraMap k R c; rw [fwd.commutes]
        exact AlgHom.commutes (torusMultiPowAlgHom k e) c }
  exact AlgEquiv.ofAlgHom fwd bwd
    (by
      have hk : fwdK.comp bwdK = AlgHom.id k R := splitTorusAlgHom_ext fun i ↦ by
        change fwd (bwdK (π i : R)) = (π i : R); rw [hbwd_single i]
        exact MvPolynomial.aeval_X _ i
      ext r; exact DFunLike.congr_fun hk r)
    (Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun i ↦ by
      change bwd (fwdPoly (MvPolynomial.X i)) = x i
      have hX : fwdPoly (MvPolynomial.X i) = (π i : R) := MvPolynomial.aeval_X _ i
      rw [hX]; exact hbwd_single i))

/-- For tame exponents over `K`, the multi-power map on `splitTorusScheme K n` is standard tame. -/
theorem isStandardTameCovering_specMap_torusMultiPowAlgHom (K : Type u) [Field K] {n : ℕ}
    {e : Fin n → ℕ} (he : ∀ i, IsTameIndex (ringChar K) (e i)) :
    IsStandardTameCovering (ringChar K)
      (Spec.map (CommRingCat.ofHom (torusMultiPowAlgHom K e).toRingHom)) := by
  let eAlg := standardTameCoverEquivTorusRing K fun i ↦ ((isTameIndex_iff _ _).mp (he i)).1
  let eRing : standardTameCoverAlgebra (splitTorusRing K n) (torusCoordUnit K) e ≃+*
      splitTorusRing K n :=
    { toFun := fun q ↦ eAlg q, invFun := fun r ↦ eAlg.symm r
      left_inv := eAlg.symm_apply_apply, right_inv := eAlg.apply_symm_apply
      map_mul' := eAlg.map_mul, map_add' := eAlg.map_add }
  exact isStandardTameCovering_of_ringEquiv (torusCoordUnit K) he _ eRing eAlg.commutes

end StandardTameCoverings

/-! ### 2. DVR Multi-Kummer Tameness Theorem and Unconditional Scheme-Level Tameness -/

section MultiKummerTameness

/-- Over a DVR `A` with fraction field `K`, any nonzero element `a : K` factors as `u * π ^ r`
with `u : Aˣ` and `r : ℤ`. -/
private theorem exists_unit_mul_zpow_irreducible {A K : Type*} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] [Field K] [Algebra A K] [IsFractionRing A K]
    {π : A} (hπ : Irreducible π) {a : K} (ha : a ≠ 0) :
    ∃ (u : Aˣ) (r : ℤ), a = algebraMap A K (u : A) * (algebraMap A K π) ^ r := by
  obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := A) a
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
  have hp0 : p ≠ 0 := by rintro rfl; simp at ha
  obtain ⟨m, u₁, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp0 hπ
  obtain ⟨k, u₂, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hq0 hπ
  refine ⟨u₁ * u₂⁻¹, (m : ℤ) - (k : ℤ), ?_⟩
  have hπK : algebraMap A K π ≠ 0 :=
    (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr hπ.ne_zero
  have hu₂ : algebraMap A K (u₂ : A) ≠ 0 :=
    (map_ne_zero_iff (algebraMap A K) (IsFractionRing.injective A K)).mpr u₂.ne_zero
  have hinv : algebraMap A K ((u₂⁻¹ : Aˣ) : A) = (algebraMap A K (u₂ : A))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  rw [Units.val_mul, map_mul, map_mul, map_mul, map_pow, map_pow, zpow_sub₀ hπK,
    zpow_natCast, zpow_natCast, hinv]
  field_simp [hπK, hu₂]

/-- Iteratively adjoin `e i`-th roots of units `u i` in a commutative ring `R`, obtaining a finite
étale `R`-algebra mapping onto the roots `γ i` inside a target `R`-algebra `E`. -/
private theorem exists_finite_etale_cover_of_roots {R : Type u} {E : Type v} [CommRing R]
    [CommRing E] [Algebra R E] :
    ∀ {n : ℕ} (u : Fin n → R) (e : Fin n → ℕ) (γ : Fin n → E),
    (∀ i, IsUnit (u i)) → (∀ i, IsUnit (e i : R)) → (∀ i, 0 < e i) →
    (∀ i, γ i ^ e i = algebraMap R E (u i)) →
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S),
      Module.Finite R S ∧ Algebra.Etale R S ∧
      ∃ φ : S →ₐ[R] E, ∀ i, γ i ∈ φ.range
  | 0, _, _, _, _, _, _, _ =>
    ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, Algebra.ofId R E,
      fun i ↦ Fin.elim0 i⟩
  | n + 1, u, e, γ, hu, he, hpos, hpow => by
    obtain ⟨S, hCR, hAlg, hFin, hEt, φ, hrange⟩ :=
      exists_finite_etale_cover_of_roots (fun i : Fin n ↦ u i.castSucc)
        (fun i ↦ e i.castSucc) (fun i ↦ γ i.castSucc)
        (fun i ↦ hu i.castSucc) (fun i ↦ he i.castSucc)
        (fun i ↦ hpos i.castSucc) (fun i ↦ hpow i.castSucc)
    let : CommRing S := hCR
    let : Algebra R S := hAlg
    let : Module.Finite R S := hFin
    let : Algebra.Etale R S := hEt
    let : Algebra S E := φ.toRingHom.toAlgebra
    have : IsScalarTower R S E := .of_algebraMap_eq fun r ↦ (φ.commutes r).symm
    let uLast : S := algebraMap R S (u (Fin.last n))
    let S' := TauCeti.standardTameCover S uLast (e (Fin.last n))
    have : NeZero (e (Fin.last n)) := ⟨(hpos (Fin.last n)).ne'⟩
    have : Module.Finite S S' := inferInstance
    have : Algebra.Etale S S' := TauCeti.standardTameCover_etale
      ((hu (Fin.last n)).map (algebraMap R S))
      (by simpa using (he (Fin.last n)).map (algebraMap R S))
    have hroot : Polynomial.aeval (γ (Fin.last n))
        (Polynomial.X ^ e (Fin.last n) - Polynomial.C uLast) = 0 := by
      rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hpow (Fin.last n)]
      change algebraMap R E (u (Fin.last n)) - φ (algebraMap R S (u (Fin.last n))) = 0
      rw [φ.commutes, sub_self]
    let ψS : S' →ₐ[S] E := AdjoinRoot.liftAlgHom _ (Algebra.ofId S E) (γ (Fin.last n)) hroot
    let ψ : S' →ₐ[R] E := ψS.restrictScalars R
    refine ⟨S', inferInstance, inferInstance, Module.Finite.trans S S', Algebra.Etale.comp R S S',
      ψ, fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · exact ⟨AdjoinRoot.root _,
        AdjoinRoot.liftAlgHom_root _ (Algebra.ofId S E) (γ (Fin.last n)) hroot⟩
    · obtain ⟨s, hs⟩ := hrange j
      refine ⟨algebraMap S S' s, ?_⟩
      change ψS (algebraMap S S' s) = γ j.castSucc
      rw [ψS.commutes]; exact hs

private theorem isTamelyRamifiedWRT_of_adjoin_pow_eq_aux
    {A K L E : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Field E] [Algebra A E] [Algebra K E] [Algebra L E]
    [IsScalarTower A K E] [IsScalarTower K L E]
    {n : ℕ} {a : Fin n → Kˣ} {e : Fin n → ℕ}
    (he_pos : ∀ i, 0 < e i) (heA : ∀ i, IsUnit (e i : A))
    {α : Fin n → L} (hpow : ∀ i, α i ^ e i = algebraMap K L (a i : K))
    (hgen : Algebra.adjoin K (Set.range α) = ⊤)
    {π : A} (hπ : Irreducible π)
    (hm_unit : IsUnit ((∏ i : Fin n, e i : ℕ) : A ⧸ IsLocalRing.maximalIdeal A))
    (hm_pos : 0 < ∏ i : Fin n, e i)
    {β : E} (hβ : β ^ (∏ i : Fin n, e i) = algebraMap A E π)
    (hE_gen : Algebra.adjoin L ({β} : Set E) = ⊤) :
    TauCeti.Algebra.IsTamelyRamifiedWRT A L := by
  let m : ℕ := ∏ i : Fin n, e i
  let K₁ := K⟮β⟯
  have : IsScalarTower A K₁ E := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply A K K₁, ← IsScalarTower.algebraMap_apply K K₁ E,
      ← IsScalarTower.algebraMap_apply A K E]
  have hβ' : IntermediateField.AdjoinSimple.gen K β ^ m = algebraMap A K₁ π :=
    (algebraMap K₁ E).injective <| by
      rw [map_pow, IntermediateField.AdjoinSimple.algebraMap_gen, hβ,
        ← IsScalarTower.algebraMap_apply A K₁ E]
  let A₁ := integralClosure A K₁
  have hK₁_gen : K⟮IntermediateField.AdjoinSimple.gen K β⟯ = ⊤ :=
    IntermediateField.adjoin_adjoinSimple_gen_eq_top β
  have : IsDiscreteValuationRing A₁ :=
    TauCeti.IsDiscreteValuationRing.isDiscreteValuationRing_integralClosure_of_pow_eq_of_irreducible
      hπ hβ' hK₁_gen
  have : FiniteDimensional K K₁ := Module.finite_of_finrank_pos <| by
    rw [TauCeti.IsDiscreteValuationRing.finrank_adjoin_of_pow_eq_of_irreducible hπ hβ]
    exact hm_pos
  have : IsFractionRing A₁ K₁ :=
    IsIntegralClosure.isFractionRing_of_finite_extension A K K₁ A₁
  have : IsScalarTower A₁ K₁ E := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A A₁ E := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply A K₁ E, IsScalarTower.algebraMap_apply A A₁ K₁,
      ← IsScalarTower.algebraMap_apply A₁ K₁ E]
  choose u r har using fun i ↦ exists_unit_mul_zpow_irreducible hπ (a i).ne_zero
  let c : Fin n → ℕ := fun i ↦ ∏ j ∈ Finset.univ.erase i, e j
  have hce (i : Fin n) : c i * e i = m := by
    rw [mul_comm]; exact Finset.mul_prod_erase Finset.univ e (Finset.mem_univ i)
  have hβ_ne : β ≠ 0 := by
    rintro h0
    rw [h0, zero_pow hm_pos.ne', eq_comm, IsScalarTower.algebraMap_apply A K E,
      IsScalarTower.algebraMap_apply K L E, map_eq_zero, map_eq_zero,
      IsFractionRing.to_map_eq_zero_iff] at hβ
    exact hπ.ne_zero hβ
  let γ : Fin n → E := fun i ↦ algebraMap L E (α i) / β ^ ((c i : ℤ) * r i)
  have hγ_pow (i : Fin n) : γ i ^ e i = algebraMap A₁ E (algebraMap A A₁ (u i : A)) := by
    have hpowβ : (β ^ ((c i : ℤ) * r i)) ^ e i = (algebraMap A E π) ^ r i := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm ((c i : ℤ) * r i), ← mul_assoc,
        mul_comm (e i : ℤ), ← Nat.cast_mul, hce i, zpow_mul, zpow_natCast, hβ]
    have hπE_ne : algebraMap A E π ≠ 0 := by rw [← hβ]; exact pow_ne_zero m hβ_ne
    rw [div_pow, ← map_pow, hpow i, ← IsScalarTower.algebraMap_apply K L E, har i, map_mul,
      map_zpow₀, ← IsScalarTower.algebraMap_apply A K E,
      ← IsScalarTower.algebraMap_apply A K E,
      hpowβ, mul_div_cancel_right₀ _ (zpow_ne_zero _ hπE_ne),
      ← IsScalarTower.algebraMap_apply A A₁ E]
  have hu₁ : ∀ i, IsUnit (algebraMap A A₁ (u i : A)) := fun i ↦ (u i).isUnit.map _
  have he₁ : ∀ i, IsUnit (e i : A₁) := fun i ↦ by
    simpa using (heA i).map (algebraMap A A₁)
  obtain ⟨S, hCR, hAlg, hFin, hEt, φ, hrange⟩ :=
    exists_finite_etale_cover_of_roots (R := A₁) (E := E)
      (fun i ↦ algebraMap A A₁ (u i : A)) e γ hu₁ he₁ he_pos hγ_pow
  let : CommRing S := hCR
  let : Algebra A₁ S := hAlg
  let : Module.Finite A₁ S := hFin
  let : Algebra.Etale A₁ S := hEt
  let χ : K₁ ⊗[A₁] S →ₐ[K₁] E :=
    Algebra.TensorProduct.lift (Algebra.ofId K₁ E) φ fun _ _ ↦ .all _ _
  have hχ_tmul : ∀ (x : K₁) (s : S), χ (x ⊗ₜ[A₁] s) = algebraMap K₁ E x * φ s := fun x s ↦
    Algebra.TensorProduct.lift_tmul _ _ _ x s
  have hχ_surj : Function.Surjective χ := by
    rw [← AlgHom.range_eq_top]
    have hβ_mem : β ∈ χ.range := ⟨IntermediateField.AdjoinSimple.gen K β ⊗ₜ[A₁] 1, by
      change χ (IntermediateField.AdjoinSimple.gen K β ⊗ₜ[A₁] 1) = β
      rw [hχ_tmul, map_one, mul_one]; exact IntermediateField.AdjoinSimple.algebraMap_gen K β⟩
    have hK_le : ∀ x : K, algebraMap K E x ∈ χ.range := fun x ↦ ⟨algebraMap K K₁ x ⊗ₜ[A₁] 1, by
      change χ (algebraMap K K₁ x ⊗ₜ[A₁] 1) = algebraMap K E x
      rw [hχ_tmul, map_one, mul_one, ← IsScalarTower.algebraMap_apply K K₁ E]⟩
    have hα_mem : ∀ i, algebraMap L E (α i) ∈ χ.range := fun i ↦ by
      obtain ⟨s, hs⟩ := hrange i
      have hγ_mem : γ i ∈ χ.range := ⟨1 ⊗ₜ[A₁] s, by
        change χ (1 ⊗ₜ[A₁] s) = γ i
        rw [hχ_tmul, map_one, one_mul]; exact hs⟩
      have hpow_mem : β ^ ((c i : ℤ) * r i) ∈ χ.range :=
        ⟨((IntermediateField.AdjoinSimple.gen K β) ^ ((c i : ℤ) * r i)) ⊗ₜ[A₁] (1 : S), by
          change χ (((IntermediateField.AdjoinSimple.gen K β) ^ ((c i : ℤ) * r i)) ⊗ₜ[A₁] 1) = _
          rw [hχ_tmul, map_one, mul_one, map_zpow₀, IntermediateField.AdjoinSimple.algebraMap_gen]⟩
      rw [← div_mul_cancel₀ (algebraMap L E (α i)) (zpow_ne_zero _ hβ_ne)]
      exact mul_mem hγ_mem hpow_mem
    have hL_le : ∀ l : L, algebraMap L E l ∈ χ.range := fun l ↦ by
      have hl : l ∈ Algebra.adjoin K (Set.range α) := by rw [hgen]; trivial
      induction hl using Algebra.adjoin_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hα_mem i
      | algebraMap r => rw [← IsScalarTower.algebraMap_apply K L E]; exact hK_le r
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    rw [eq_top_iff]; intro z _
    have hz : z ∈ Algebra.adjoin L ({β} : Set E) := by rw [hE_gen]; trivial
    exact Algebra.adjoin_induction
      (fun x hx ↦ by rcases Set.mem_singleton_iff.mp hx with rfl; exact hβ_mem)
      (fun r ↦ hL_le r)
      (fun _ _ _ _ hx hy ↦ add_mem hx hy)
      (fun _ _ _ _ hx hy ↦ mul_mem hx hy) hz
  have hE_unram : TauCeti.Algebra.IsUnramifiedWRT A₁ E :=
    AlgHom.isUnramifiedWRT_of_surjective χ hχ_surj
  exact by
    open TauCeti.IsDiscreteValuationRing in
    exact isTamelyRamifiedWRT_of_isUnramifiedWRT_of_pow_eq_of_irreducible hπ hm_unit hβ hE_unram

/-- **DVR Multi-Kummer Tameness Theorem**: let `A` be a discrete valuation ring with fraction field
`K`, and let `L / K` be a field extension generated over `K` by finitely many elements `α i` whose
`e i`-th powers equal `a i ∈ Kˣ`, where each exponent `e i` is invertible in the residue field of
`A`. Then `L / K` is finite and separable, and `L` is tamely ramified with respect to `A`. -/
theorem isTamelyRamifiedWRT_of_adjoin_pow_eq
    {A K L : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L]
    {n : ℕ} {a : Fin n → Kˣ} {e : Fin n → ℕ}
    (hu : ∀ i, IsUnit ((e i : ℕ) : A ⧸ IsLocalRing.maximalIdeal A))
    {α : Fin n → L} (hpow : ∀ i, α i ^ e i = algebraMap K L (a i : K))
    (hgen : Algebra.adjoin K (Set.range α) = ⊤) :
    FiniteDimensional K L ∧ Algebra.IsSeparable K L ∧
      TauCeti.Algebra.IsTamelyRamifiedWRT A L := by
  have he_pos : ∀ i, 0 < e i := fun i ↦ Nat.pos_of_ne_zero fun h0 ↦ by
    have := hu i; simp [h0] at this
  have heA : ∀ i, IsUnit (e i : A) := fun i ↦
    (isUnit_map_iff (IsLocalRing.residue A) _).mp (by rw [map_natCast]; exact hu i)
  have heK : ∀ i, (e i : K) ≠ 0 := fun i ↦ by
    have h1 : IsUnit ((e i : ℕ) : K) := by simpa using (heA i).map (algebraMap A K)
    exact h1.ne_zero
  have hint_range : ∀ x ∈ Set.range α, _root_.IsIntegral K x := by
    rintro _ ⟨i, rfl⟩
    exact _root_.IsIntegral.of_pow (he_pos i) (by rw [hpow i]; exact isIntegral_algebraMap)
  have hfin : FiniteDimensional K L := by
    have hfinA : Module.Finite K (Algebra.adjoin K (Set.range α)) :=
      Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range α) hint_range
    exact Module.Finite.equiv
      ((Subalgebra.equivOfEq _ _ hgen).trans Subalgebra.topEquiv).toLinearEquiv
  have hsep : Algebra.IsSeparable K L := by
    have hMtop : IntermediateField.adjoin K (Set.range α) = ⊤ := by
      have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
      rwa [IntermediateField.adjoin_eq_top_iff]
    rw [← IntermediateField.isSeparable_top (F := K) (E := L), ← hMtop]
    have hsep_gen : ∀ x ∈ Set.range α, IsSeparable K x := by
      rintro _ ⟨i, rfl⟩
      have hp : (Polynomial.X ^ e i - Polynomial.C (a i : K)).Separable :=
        Polynomial.separable_X_pow_sub_C _ (heK i) (a i).ne_zero
      have heval : Polynomial.aeval (α i) (Polynomial.X ^ e i - Polynomial.C (a i : K)) = 0 := by
        rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, hpow i, sub_self]
      exact hp.of_dvd (minpoly.dvd K (α i) heval)
    exact (IntermediateField.isSeparable_adjoin_iff_isSeparable (F := K) (S := Set.range α)).mpr
      hsep_gen
  refine ⟨hfin, hsep, ?_⟩
  let m : ℕ := ∏ i : Fin n, e i
  have hm_unit : IsUnit (m : A ⧸ IsLocalRing.maximalIdeal A) := by
    rw [Nat.cast_prod]
    exact Finset.prod_induction _ (fun x ↦ IsUnit x) (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
      fun i _ ↦ hu i
  have hm_pos : 0 < m := Finset.prod_pos fun i _ ↦ he_pos i
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  let Ω := AlgebraicClosure L
  obtain ⟨β₀, hβ₀⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap A Ω π) hm_pos
  let E := L⟮β₀⟯
  let : Algebra A E := ((algebraMap L E).comp (algebraMap A L)).toAlgebra
  have : IsScalarTower A L E := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A E Ω := .of_algebraMap_eq fun a ↦ by
    change algebraMap A Ω a = algebraMap L Ω (algebraMap A L a)
    exact IsScalarTower.algebraMap_apply A L Ω a
  have : IsScalarTower A K E := .of_algebraMap_eq fun a ↦ by
    change algebraMap L E (algebraMap A L a) = algebraMap L E (algebraMap K L (algebraMap A K a))
    rw [← IsScalarTower.algebraMap_apply A K L]
  let β : E := IntermediateField.AdjoinSimple.gen L β₀
  have hβ : β ^ m = algebraMap A E π := (algebraMap E Ω).injective <| by
    rw [map_pow, IntermediateField.AdjoinSimple.algebraMap_gen, hβ₀,
      ← IsScalarTower.algebraMap_apply A E Ω]
  have hβ₀_int : _root_.IsIntegral L β₀ :=
    _root_.IsIntegral.of_pow hm_pos (by
      rw [hβ₀, IsScalarTower.algebraMap_apply A L Ω]; exact isIntegral_algebraMap)
  have hE_fin : FiniteDimensional L E :=
    IntermediateField.adjoin.finiteDimensional hβ₀_int
  have : Algebra.IsAlgebraic L E := Algebra.IsAlgebraic.of_finite L E
  have hE_gen : Algebra.adjoin L ({β} : Set E) = ⊤ := by
    rw [← IntermediateField.adjoin_eq_top_iff]
    exact IntermediateField.adjoin_adjoinSimple_gen_eq_top β₀
  exact isTamelyRamifiedWRT_of_adjoin_pow_eq_aux (E := E) he_pos heA hpow hgen hπ hm_unit hm_pos
    hβ hE_gen

private lemma adjoin_standardTame_eq_top {R : Type u} [CommRing R] {n : ℕ}
    (π : Fin n → Rˣ) (e : Fin n → ℕ)
    {Cbar : Scheme.{u}} {U : Cbar.Opens} (c : U.toScheme ⟶ Spec (.of R))
    (y : (Limits.pullback (standardTameCoverHom R π e) c : Scheme.{u}))
    [IsFinite (standardTameCoverHom R π e)] :
    let f := standardTameCoverHom R π e
    let Q := standardTameCoverAlgebra R π e
    let g := Limits.pullback.snd f c
    let p₁ := Limits.pullback.fst f c
    let K := Cbar.residueField ((g ≫ U.ι) y)
    let L := (Limits.pullback f c).residueField y
    let : Algebra K L := ((g ≫ U.ι).residueFieldMap y).hom.toAlgebra
    let evalQ : Q →+* L :=
      ((Scheme.ΓSpecIso (.of Q)).inv ≫ (Spec (.of Q)).Γevaluation (p₁ y) ≫
        p₁.residueFieldMap y).hom
    let I : Ideal (MvPolynomial (Fin n) R) :=
      Ideal.span (Set.range fun i : Fin n ↦ MvPolynomial.X i ^ e i - MvPolynomial.C (π i : R))
    let α : Fin n → L := fun i ↦ evalQ (Ideal.Quotient.mk I (MvPolynomial.X i))
    let ιK := asIso (U.ι.residueFieldMap (g y))
    let evalR : R →+* K :=
      ((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).Γevaluation (c (g y)) ≫
        c.residueFieldMap (g y) ≫ ιK.inv).hom
    (∀ r : R, evalQ (algebraMap R Q r) = algebraMap K L (evalR r)) →
    Algebra.adjoin K (Set.range α) = ⊤ := by
  intro f Q g p₁ K L _ evalQ I α ιK evalR hR_comm
  let M : IntermediateField K L := IntermediateField.adjoin K (Set.range α)
  suffices hM : M = ⊤ by
    have : LocallyQuasiFinite (g ≫ U.ι) :=
      MorphismProperty.comp_mem _ _ _ inferInstance inferInstance
    have : FiniteDimensional K L :=
      RingHom.finite_algebraMap.mp (Scheme.Hom.finite_residueField (g ≫ U.ι) y)
    have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
    rwa [← IntermediateField.adjoin_eq_top_iff]
  have hclos := Scheme.Pullback.closure_range_residueFieldMap_eq_top (f := f) (g := c) y
    (RingHom.Finite.to_isIntegral (Scheme.Hom.finite_residueField f _))
  rw [eq_top_iff]; intro z _
  have hz : z ∈ Subring.closure (Set.range (p₁.residueFieldMap y) ∪
      Set.range (g.residueFieldMap y)) := by rw [hclos]; trivial
  have heval_mem : ∀ r : Q, evalQ r ∈ M := fun r ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
    induction p using MvPolynomial.induction_on with
    | C c =>
      change evalQ (algebraMap R Q c) ∈ M
      rw [hR_comm c]; exact M.algebraMap_mem _
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add]; exact add_mem ih₁ ih₂
    | mul_X p i ih =>
      rw [map_mul, map_mul]
      exact mul_mem ih (IntermediateField.subset_adjoin K (Set.range α) ⟨i, rfl⟩)
  have hle : Subring.closure (Set.range (p₁.residueFieldMap y) ∪
      Set.range (g.residueFieldMap y)) ≤ M.toSubring := by
    rw [Subring.closure_le]
    rintro w (⟨u, rfl⟩ | ⟨v, rfl⟩)
    · let q : PrimeSpectrum Q := p₁ y
      have hqPrime : q.asIdeal.IsPrime := q.isPrime
      let isoQ := Scheme.Spec.residueFieldIso (.of Q) q
      obtain ⟨u', rfl⟩ : ∃ u' : q.asIdeal.ResidueField, isoQ.inv u' = u :=
        (ConcreteCategory.bijective_of_isIso isoQ.inv).2 u
      obtain ⟨num, den, _, rfl⟩ := IsFractionRing.div_surjective (A := Q ⧸ q.asIdeal) u'
      obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective num
      obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective den
      have heval_eq : ∀ r : Q,
          p₁.residueFieldMap y (isoQ.inv (algebraMap (Q ⧸ q.asIdeal) q.asIdeal.ResidueField
            (Ideal.Quotient.mk q.asIdeal r))) = evalQ r := fun r ↦ by
        have h1 : CommRingCat.ofHom (algebraMap Q q.asIdeal.ResidueField) ≫ isoQ.inv =
            (Scheme.ΓSpecIso (.of Q)).inv ≫ (Spec (.of Q)).Γevaluation q :=
          Scheme.Spec.algebraMap_residueFieldIso_inv (.of Q) q
        have h2 : CommRingCat.ofHom (algebraMap Q q.asIdeal.ResidueField) ≫ isoQ.inv ≫
            p₁.residueFieldMap y =
            (Scheme.ΓSpecIso (.of Q)).inv ≫ (Spec (.of Q)).Γevaluation (p₁ y) ≫
              p₁.residueFieldMap y := by
          rw [← Category.assoc, h1, Category.assoc]
        exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom h2) r
      rw [map_div₀, map_div₀, heval_eq, heval_eq]
      exact M.div_mem (heval_mem r₁) (heval_mem r₂)
    · obtain ⟨k₀, rfl⟩ : ∃ k₀ : K, ιK.hom k₀ = v :=
        (ConcreteCategory.bijective_of_isIso ιK.hom).2 v
      have hcomp : g.residueFieldMap y (ιK.hom k₀) = algebraMap K L k₀ :=
        (RingHom.congr_fun
          (congrArg CommRingCat.Hom.hom (Scheme.residueFieldMap_comp g U.ι y)) k₀).symm
      rw [hcomp]; exact M.algebraMap_mem k₀
  exact hle hz

/-- **Unconditional Tameness of Standard Tame Coverings**: over any commutative ring `R`, for
units `π : Fin n → Rˣ` and positive exponents `e : Fin n → ℕ` invertible in `R`, the standard
tame covering morphism `standardTameCoverHom R π e` is a curve-tested tame finite étale
covering. -/
theorem isTameFiniteEtaleCover_standardTameCoverHom {R : Type u} [CommRing R] {n : ℕ}
    (π : Fin n → Rˣ) {e : Fin n → ℕ} (he : ∀ i, 0 < e i ∧ IsUnit ((e i : ℕ) : R)) :
    IsTameFiniteEtaleCover (standardTameCoverHom R π e) := by
  have hfin : IsFinite (standardTameCoverHom R π e) := by
    rw [standardTameCoverHom, IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr (finite_standardTameCoverAlgebra R π fun i ↦ (he i).1)
  have het : Etale (standardTameCoverHom R π e) := by
    rw [standardTameCoverHom, HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr (etale_standardTameCoverAlgebra R π he)
  rw [isTameFiniteEtaleCover_iff]
  refine ⟨hfin, het, fun Cbar U c hbd ↦ ?_⟩
  rw [Scheme.Hom.isTamelyRamifiedInCodimOne_def]
  intro ξ hξ y h
  let f := standardTameCoverHom R π e
  let Q := standardTameCoverAlgebra R π e
  let g := Limits.pullback.snd f c
  let p₁ := Limits.pullback.fst f c
  let x : Cbar := (g ≫ U.ι) y
  let A := Cbar.presheaf.stalk ξ
  let K := Cbar.residueField x
  let L := (Limits.pullback f c).residueField y
  rw [hasEquicharRegularBoundary_iff] at hbd
  have hreg : IsRegularLocalRing A := (hbd ξ hξ).1
  have hξ_dvr : IsDiscreteValuationRing A :=
    TauCeti.AlgebraicGeometry.CodimensionOnePoint.isDiscreteValuationRing_stalk ξ
  have hne : x ≠ ξ := fun heq ↦ hξ (heq ▸ (g y).2)
  let : Algebra A K := (Cbar.presheaf.stalkSpecializes h ≫ Cbar.residue x).hom.toAlgebra
  let : Algebra K L := ((g ≫ U.ι).residueFieldMap y).hom.toAlgebra
  let : Algebra A L := (Cbar.presheaf.stalkSpecializes h ≫ Cbar.residue x ≫
    (g ≫ U.ι).residueFieldMap y).hom.toAlgebra
  have : IsScalarTower A K L := .of_algebraMap_eq fun _ ↦ rfl
  have : IsFractionRing A K :=
    TauCeti.AlgebraicGeometry.Scheme.isFractionRing_residueField_of_specializes h hne
  have hchar : ringChar (IsLocalRing.ResidueField A) = ringChar K := (hbd ξ hξ).2 x h hne
  let ιK := asIso (U.ι.residueFieldMap (g y))
  let evalRHom : CommRingCat.of R ⟶ K :=
    (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).Γevaluation (c (g y)) ≫
      c.residueFieldMap (g y) ≫ ιK.inv
  let evalR : R →+* K := evalRHom.hom
  have hu_res : ∀ i, IsUnit ((e i : ℕ) : A ⧸ IsLocalRing.maximalIdeal A) := fun i ↦ by
    have huK : IsUnit ((e i : ℕ) : K) := by simpa [map_natCast] using (he i).2.map evalR
    have hneK : ((e i : ℕ) : K) ≠ 0 := huK.ne_zero
    have hndvd : ¬ ringChar K ∣ e i := fun hdvd ↦ hneK ((ringChar.spec K (e i)).mpr hdvd)
    let : Field (A ⧸ IsLocalRing.maximalIdeal A) := Ideal.Quotient.field _
    rw [isUnit_iff_ne_zero]; intro h0
    have hdvdA : ringChar (IsLocalRing.ResidueField A) ∣ e i :=
      (ringChar.spec (IsLocalRing.ResidueField A) (e i)).mp h0
    rw [hchar] at hdvdA; exact hndvd hdvdA
  let evalQHom : CommRingCat.of Q ⟶ L :=
    (Scheme.ΓSpecIso (.of Q)).inv ≫ (Spec (.of Q)).Γevaluation (p₁ y) ≫ p₁.residueFieldMap y
  let evalQ : Q →+* L := evalQHom.hom
  let I : Ideal (MvPolynomial (Fin n) R) :=
    Ideal.span (Set.range fun i : Fin n ↦ MvPolynomial.X i ^ e i - MvPolynomial.C (π i : R))
  let α : Fin n → L := fun i ↦ evalQ (Ideal.Quotient.mk I (MvPolynomial.X i))
  let a : Fin n → Kˣ := fun i ↦ Units.map evalR.toMonoidHom (π i)
  have hR_comm : ∀ r : R, evalQ (algebraMap R Q r) = algebraMap K L (evalR r) := fun r ↦ by
    have hcond : p₁ ≫ f = g ≫ c := Limits.pullback.condition
    have htop : f.appTop ≫ p₁.appTop = c.appTop ≫ g.appTop := by
      simpa only [Scheme.Hom.comp_appTop] using congrArg Scheme.Hom.appTop hcond
    have h1 : (Spec (.of R)).Γevaluation (f (p₁ y)) ≫ f.residueFieldMap (p₁ y) ≫
        p₁.residueFieldMap y =
        f.appTop ≫ p₁.appTop ≫ (Limits.pullback f c).Γevaluation y := by
      rw [Scheme.Γevaluation_naturality_assoc, Scheme.Γevaluation_naturality]
    have h2 : (Spec (.of R)).Γevaluation (c (g y)) ≫ c.residueFieldMap (g y) ≫
        g.residueFieldMap y = c.appTop ≫ g.appTop ≫ (Limits.pullback f c).Γevaluation y := by
      rw [Scheme.Γevaluation_naturality_assoc, Scheme.Γevaluation_naturality]
    have hmap : (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).Γevaluation (f (p₁ y)) ≫
          f.residueFieldMap (p₁ y) ≫ p₁.residueFieldMap y =
        (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).Γevaluation (c (g y)) ≫
          c.residueFieldMap (g y) ≫ g.residueFieldMap y := by
      rw [h1, h2, ← Category.assoc (f := f.appTop), ← Category.assoc (f := c.appTop), htop]
    have hf_top : (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop =
        CommRingCat.ofHom (algebraMap R Q) ≫ (Scheme.ΓSpecIso (.of Q)).inv :=
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R Q))).symm
    have hrhs : (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).Γevaluation (c (g y)) ≫
          c.residueFieldMap (g y) ≫ g.residueFieldMap y =
        (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).Γevaluation (c (g y)) ≫
          c.residueFieldMap (g y) ≫ ιK.inv ≫ (g ≫ U.ι).residueFieldMap y := by
      have h1' : ιK.inv ≫ (g ≫ U.ι).residueFieldMap y = g.residueFieldMap y := by
        rw [Scheme.residueFieldMap_comp, ← Category.assoc]
        exact Iso.inv_hom_id_assoc ιK (g.residueFieldMap y)
      rw [h1']
    have hlhs : (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).Γevaluation (f (p₁ y)) ≫
          f.residueFieldMap (p₁ y) ≫ p₁.residueFieldMap y =
        CommRingCat.ofHom (algebraMap R Q) ≫ evalQHom := by
      rw [Scheme.Γevaluation_naturality_assoc, reassoc_of% hf_top]
    have hEqHom : CommRingCat.ofHom (algebraMap R Q) ≫ evalQHom =
        (Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).Γevaluation (c (g y)) ≫
          c.residueFieldMap (g y) ≫ ιK.inv ≫ (g ≫ U.ι).residueFieldMap y := by
      rw [← hlhs, ← hrhs]; exact hmap
    exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hEqHom) r
  have hpow : ∀ i, α i ^ e i = algebraMap K L (a i : K) := fun i ↦ by
    have hmk : Ideal.Quotient.mk I
        ((MvPolynomial.X i : MvPolynomial (Fin n) R) ^ e i - MvPolynomial.C (π i : R)) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨i, rfl⟩)
    rw [map_sub, map_pow, sub_eq_zero] at hmk
    calc α i ^ e i = evalQ (Ideal.Quotient.mk I (MvPolynomial.X i) ^ e i) := (map_pow _ _ _).symm
      _ = evalQ (algebraMap R Q (π i : R)) := by rw [hmk]; rfl
      _ = algebraMap K L (evalR (π i : R)) := hR_comm (π i : R)
      _ = algebraMap K L (a i : K) := rfl
  have hgen : Algebra.adjoin K (Set.range α) = ⊤ :=
    adjoin_standardTame_eq_top π e c y hR_comm
  exact (isTamelyRamifiedWRT_of_adjoin_pow_eq hu_res hpow hgen).2.2

/-- Over a field `K`, every standard tame covering `IsStandardTameCovering (ringChar K) f` on an
affine `K`-scheme `Spec R` is unconditionally a curve-tested tame finite étale covering. -/
theorem isTameFiniteEtaleCover_of_isStandardTameCovering {K R : Type u} [Field K] [CommRing R]
    [Algebra K R] {Y : Scheme.{u}} {f : Y ⟶ Spec (.of R)}
    (hf : IsStandardTameCovering (ringChar K) f) :
    IsTameFiniteEtaleCover f := by
  obtain ⟨n, π, e, he, iso, rfl⟩ := hf
  rw [isTameFiniteEtaleCover_comp_iso_iff]
  refine isTameFiniteEtaleCover_standardTameCoverHom π fun i ↦ ?_
  obtain ⟨hpos, huK⟩ := (isTameIndex_ringChar_iff_isUnit K (e i)).mp (he i)
  exact ⟨hpos, by simpa using huK.map (algebraMap K R)⟩

/-- **Unconditional Tameness of Split-Torus Multi-Power Kummer Isogenies**: over any commutative
ring `k`, for any positive exponents `e : Fin n → ℕ` invertible in `k`, the multi-power Kummer
isogeny `[e] : 𝔾ₘⁿ ⟶ 𝔾ₘⁿ` is a curve-tested tame finite étale covering. -/
theorem isTameFiniteEtaleCover_torusMultiPowIsogeny (k : Type u) [CommRing k] {n : ℕ}
    {e : Fin n → ℕ} (he : ∀ i, 0 < e i ∧ IsUnit ((e i : ℕ) : k)) :
    IsTameFiniteEtaleCover (torusMultiPowIsogeny k e) := by
  let eAlg := standardTameCoverEquivTorusRing k fun i ↦ (he i).1
  let eRing : standardTameCoverAlgebra (splitTorusRing k n) (torusCoordUnit k) e ≃+*
      splitTorusRing k n :=
    { toFun := fun q ↦ eAlg q, invFun := fun r ↦ eAlg.symm r
      left_inv := eAlg.symm_apply_apply, right_inv := eAlg.apply_symm_apply
      map_mul' := eAlg.map_mul, map_add' := eAlg.map_add }
  let iso : splitTorusScheme k n ≅
      Spec (.of (standardTameCoverAlgebra (splitTorusRing k n) (torusCoordUnit k) e)) :=
    Scheme.Spec.mapIso eRing.toCommRingCatIso.op
  have hfac : iso.hom ≫ standardTameCoverHom (splitTorusRing k n) (torusCoordUnit k) e =
      torusMultiPowIsogeny k e := by
    rw [standardTameCoverHom, torusMultiPowIsogeny_def, Functor.mapIso_hom]
    change Spec.map eRing.toCommRingCatIso.hom ≫ _ = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext eAlg.commutes))
  rw [← hfac, isTameFiniteEtaleCover_comp_iso_iff]
  exact isTameFiniteEtaleCover_standardTameCoverHom (torusCoordUnit k) fun i ↦
    ⟨(he i).1, by simpa using (he i).2.map (algebraMap k (splitTorusRing k n))⟩

/-- **Unconditional Tameness of Diagonal Split-Torus Kummer Isogenies**: `[m] : 𝔾ₘⁿ ⟶ 𝔾ₘⁿ` is
a curve-tested tame finite étale covering whenever `0 < m` and `m` is invertible in `k`. -/
theorem isTameFiniteEtaleCover_torusPowIsogeny (k : Type u) [CommRing k] (n : ℕ) {m : ℕ}
    (hm : 0 < m ∧ IsUnit (m : k)) :
    IsTameFiniteEtaleCover (torusPowIsogeny k n m) := by
  rw [torusPowIsogeny_def]
  exact isTameFiniteEtaleCover_torusMultiPowIsogeny k fun _ ↦ hm

end MultiKummerTameness

/-! ### 3. Representable Étale Sheaves and Positive Characteristic-`3` Witnesses -/

section PositiveWitnesses

/-- **Positive Non-Isomorphism Witness in Positive Characteristic**: over `ZMod 3`, the squaring
Kummer isogeny `[2] : 𝔾ₘ¹ ⟶ 𝔾ₘ¹` is a surjective curve-tested tame finite étale covering that
is not an isomorphism. -/
theorem isTameFiniteEtaleCover_torusPowIsogeny_zmod3 :
    IsTameFiniteEtaleCover (torusPowIsogeny (ZMod 3) 1 2) ∧
      Surjective (torusPowIsogeny (ZMod 3) 1 2) ∧
      ¬ IsIso (torusPowIsogeny (ZMod 3) 1 2) := by
  refine ⟨isTameFiniteEtaleCover_torusPowIsogeny (ZMod 3) 1
      ⟨by decide, (ZMod.isUnit_iff_coprime 2 3).mpr (by decide)⟩,
    surjective_torusPowIsogeny (ZMod 3) 1 (by decide), fun hiso ↦ ?_⟩
  rw [torusPowIsogeny_def, torusMultiPowIsogeny_def] at hiso
  have hbij : Function.Bijective (torusMultiPowAlgHom (ZMod 3) (fun _ : Fin 1 ↦ 2)).toRingHom :=
    (AlgebraicGeometry.isIso_SpecMap_iff.mp hiso)
  let t0 : Multiplicative (Fin 1 →₀ ℤ) := Multiplicative.ofAdd (Finsupp.single 0 (1 : ℤ))
  obtain ⟨f, hf⟩ := hbij.2 (MonoidAlgebra.single t0 (1 : ZMod 3))
  have hcoeff : (torusMultiPowAlgHom (ZMod 3) (fun _ : Fin 1 ↦ 2) f).coeff t0 =
      (MonoidAlgebra.single t0 (1 : ZMod 3)).coeff t0 :=
    congrArg (fun g : splitTorusRing (ZMod 3) 1 ↦ g.coeff t0) hf
  have hlhs : (torusMultiPowAlgHom (ZMod 3) (fun _ : Fin 1 ↦ 2) f).coeff t0 = 0 := by
    rw [torusMultiPowAlgHom_def, MonoidAlgebra.mapDomainAlgHom_apply, MonoidAlgebra.mapDomain]
    change Finsupp.mapDomain (torusExponentMulHom (fun _ : Fin 1 ↦ 2))
      (MonoidAlgebra.coeffEquiv f) t0 = 0
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨x, hx⟩
    have h0 := congrFun (congrArg DFunLike.coe (congrArg Multiplicative.toAdd hx)) 0
    simp only [torusExponentMulHom_toAdd_apply, t0, toAdd_ofAdd, Finsupp.single_eq_same] at h0
    omega
  have hrhs : (MonoidAlgebra.single t0 (1 : ZMod 3)).coeff t0 = 1 := by simp
  rw [hlhs, hrhs] at hcoeff
  exact zero_ne_one hcoeff

private noncomputable def negCoordAlgZMod3 :
    splitTorusRing (ZMod 3) 1 →ₐ[ZMod 3] splitTorusRing (ZMod 3) 1 :=
  ((TauCeti.SplitTorus.pointsMulEquiv (R := ZMod 3) (A := splitTorusRing (ZMod 3) 1)).symm
    (fun i ↦ -(torusCoordUnit (ZMod 3) i))).ofConv

private lemma negCoordAlgZMod3_apply_coord :
    negCoordAlgZMod3 (torusCoordUnit (ZMod 3) (0 : Fin 1) : splitTorusRing (ZMod 3) 1) =
      -(torusCoordUnit (ZMod 3) (0 : Fin 1) : splitTorusRing (ZMod 3) 1) := by
  rw [coe_torusCoordUnit, negCoordAlgZMod3, TauCeti.SplitTorus.pointsMulEquiv_symm_apply_single]
  rfl

private lemma negCoordAlgZMod3_comp_sq :
    negCoordAlgZMod3.comp (torusMultiPowAlgHom (ZMod 3) (fun _ : Fin 1 ↦ 2)) =
      torusMultiPowAlgHom (ZMod 3) (fun _ : Fin 1 ↦ 2) :=
  splitTorusAlgHom_ext fun i ↦ by
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rw [AlgHom.comp_apply, coe_torusCoordUnit, torusMultiPowAlgHom_single, map_pow,
      ← coe_torusCoordUnit, negCoordAlgZMod3_apply_coord, neg_sq]

/-- Pulling the representable étale sheaf of `[2] : 𝔾ₘ¹ ⟶ 𝔾ₘ¹` over `ZMod 3` back along `[2]`
itself yields a constant étale sheaf. -/
theorem isConstant_smallEtalePullback_torusSq_zmod3 :
    let X := splitTorusScheme (ZMod 3) 1
    let f := torusPowIsogeny (ZMod 3) 1 2
    have : Etale f :=
      ((isTameFiniteEtaleCover_iff f).mp isTameFiniteEtaleCover_torusPowIsogeny_zmod3.1).2.1
    ((f.smallEtalePullback (Type 0)).obj
      (X.smallEtaleTopology.yoneda.obj (Scheme.Etale.mk f))).IsConstant X.smallEtaleTopology := by
  let R := splitTorusRing (ZMod 3) 1
  let X := splitTorusScheme (ZMod 3) 1
  let f := torusPowIsogeny (ZMod 3) 1 2
  have hcov : IsTameFiniteEtaleCover f := isTameFiniteEtaleCover_torusPowIsogeny_zmod3.1
  have : Etale f := ((isTameFiniteEtaleCover_iff f).mp hcov).2.1
  let U : X.Etale := Scheme.Etale.mk f
  let φ : R →ₐ[ZMod 3] R := torusMultiPowAlgHom (ZMod 3) (fun _ : Fin 1 ↦ 2)
  let p₁Ring : R →+* (Bool → R) :=
    RingHom.pi fun b ↦ if b then RingHom.id R else negCoordAlgZMod3.toRingHom
  let p₂Ring : R →+* (Bool → R) := Pi.constRingHom Bool R
  have hsqRing : p₁Ring.comp φ.toRingHom = p₂Ring.comp φ.toRingHom := by
    refine RingHom.ext fun r ↦ funext fun b ↦ ?_
    cases b with
    | true => rfl
    | false => exact DFunLike.congr_fun negCoordAlgZMod3_comp_sq r
  let q₁ : Spec (.of (Bool → R)) ⟶ X := Spec.map (CommRingCat.ofHom p₁Ring)
  let q₂ : Spec (.of (Bool → R)) ⟶ X := Spec.map (CommRingCat.ofHom p₂Ring)
  have hpb : IsPullback q₁ q₂ f f := by
    have hpo : IsPushout (CommRingCat.ofHom φ.toRingHom) (CommRingCat.ofHom φ.toRingHom)
        (CommRingCat.ofHom p₁Ring) (CommRingCat.ofHom p₂Ring) := by
      refine IsPushout.of_isColimit (PushoutCocone.isColimitAux'
        (PushoutCocone.mk (CommRingCat.ofHom p₁Ring) (CommRingCat.ofHom p₂Ring)
          (CommRingCat.hom_ext hsqRing)) fun s ↦ ?_)
      let g₁ : R →+* s.pt := s.inl.hom
      let g₂ : R →+* s.pt := s.inr.hom
      have hcond : ∀ r : R, g₁ (φ r) = g₂ (φ r) := fun r ↦
        ConcreteCategory.congr_hom s.condition r
      let t : R := (torusCoordUnit (ZMod 3) (0 : Fin 1) : R)
      let tInv : R := ((torusCoordUnit (ZMod 3) (0 : Fin 1))⁻¹ : Rˣ)
      have ht_inv : g₂ t * g₂ tInv = 1 := by
        rw [← map_mul]; exact (congrArg g₂ (Units.mul_inv _)).trans (map_one g₂)
      let w : s.pt := g₁ t * g₂ tInv
      have hw2 : w * w = 1 := by
        have ht2 : g₁ (t ^ 2) = g₂ (t ^ 2) := by
          have hφt : φ t = t ^ 2 := by
            rw [show t = (torusCoordUnit (ZMod 3) (0 : Fin 1) : R) from rfl,
              coe_torusCoordUnit, torusMultiPowAlgHom_single, ← coe_torusCoordUnit]
          rw [← hφt]; exact hcond t
        calc w * w = g₁ (t ^ 2) * (g₂ tInv * g₂ tInv) := by rw [map_pow]; ring
          _ = g₂ (t ^ 2) * (g₂ tInv * g₂ tInv) := by rw [ht2]
          _ = (g₂ t * g₂ tInv) * (g₂ t * g₂ tInv) := by rw [map_pow]; ring
          _ = 1 := by rw [ht_inv, mul_one]
      have hchar3 : (3 : s.pt) = 0 := by
        have h0 : g₁ (algebraMap (ZMod 3) R (3 : ZMod 3)) = 0 := by
          rw [show (3 : ZMod 3) = 0 by decide, map_zero, map_zero]
        simpa only [map_ofNat] using h0
      have h22 : (2 : s.pt) * 2 = 1 :=
        sub_eq_zero.mp (by linear_combination hchar3)
      let eT : s.pt := (2 : s.pt) * (1 + w)
      let eF : s.pt := (2 : s.pt) * (1 - w)
      have heT_idem : eT * eT = eT := by
        calc eT * eT = ((2 : s.pt) * 2) * (1 + 2 * w + w * w) := by ring
          _ = eT := by rw [h22, hw2]; ring
      have heF_idem : eF * eF = eF := by
        calc eF * eF = ((2 : s.pt) * 2) * (1 - 2 * w + w * w) := by ring
          _ = eF := by rw [h22, hw2]; ring
      have heTF : eT * eF = 0 := by
        calc eT * eF = ((2 : s.pt) * 2) * (1 - w * w) := by ring
          _ = 0 := by rw [hw2, sub_self, mul_zero]
      have heSum : eT + eF = 1 := by
        calc eT + eF = (2 : s.pt) * 2 := by ring
          _ = 1 := h22
      let descHom : (Bool → R) →+* s.pt :=
        { toFun := fun v ↦ g₂ (v true) * eT + g₂ (v false) * eF
          map_one' := by simp [heSum]
          map_mul' := fun x y ↦ by
            simp only [Pi.mul_apply, map_mul]
            linear_combination g₂ (x true) * g₂ (y true) * heT_idem.symm +
              g₂ (x false) * g₂ (y false) * heF_idem.symm +
              (g₂ (x true) * g₂ (y false) + g₂ (x false) * g₂ (y true)) * heTF.symm
          map_zero' := by simp
          map_add' := fun x y ↦ by simp only [Pi.add_apply, map_add]; ring }
      have hcomp_inr : CommRingCat.ofHom p₂Ring ≫ CommRingCat.ofHom descHom = s.inr := by
        apply CommRingCat.hom_ext; refine RingHom.ext fun r ↦ ?_
        change g₂ r * eT + g₂ r * eF = g₂ r; rw [← mul_add, heSum, mul_one]
      have hcomp_inl : CommRingCat.ofHom p₁Ring ≫ CommRingCat.ofHom descHom = s.inl := by
        apply CommRingCat.hom_ext
        let : Algebra (ZMod 3) s.pt := (g₂.comp (algebraMap (ZMod 3) R)).toAlgebra
        have h1z : ∀ c : ZMod 3, g₁ (algebraMap (ZMod 3) R c) =
            g₂ (algebraMap (ZMod 3) R c) := fun c ↦ by
          simpa [AlgHom.commutes] using hcond (algebraMap (ZMod 3) R c)
        let lhsA : R →ₐ[ZMod 3] s.pt :=
          { (descHom.comp p₁Ring) with
            commutes' := fun c ↦ by
              change g₂ (algebraMap (ZMod 3) R c) * eT +
                g₂ (negCoordAlgZMod3 (algebraMap (ZMod 3) R c)) * eF =
                g₂ (algebraMap (ZMod 3) R c)
              rw [negCoordAlgZMod3.commutes, ← mul_add, heSum, mul_one] }
        let rhsA : R →ₐ[ZMod 3] s.pt := { g₁ with commutes' := h1z }
        have hAlg : lhsA = rhsA := splitTorusAlgHom_ext fun i ↦ by
          obtain rfl : i = 0 := Subsingleton.elim i 0
          change g₂ t * eT + g₂ (negCoordAlgZMod3 t) * eF = g₁ t
          rw [negCoordAlgZMod3_apply_coord, map_neg]
          have hmul : g₂ t * w = g₁ t := by linear_combination g₁ t * ht_inv
          linear_combination g₂ t * w * h22 + hmul
        exact congrArg AlgHom.toRingHom hAlg
      refine ⟨CommRingCat.ofHom descHom, hcomp_inl, hcomp_inr, fun {m} hm₁ hm₂ ↦ ?_⟩
      apply CommRingCat.hom_ext; refine RingHom.ext fun v ↦ ?_
      let δT : Bool → R := fun b ↦ if b then 1 else 0
      let δF : Bool → R := fun b ↦ if b then 0 else 1
      have hv : v = p₂Ring (v true) * δT + p₂Ring (v false) * δF := by
        funext b; cases b <;> simp [p₂Ring, δT, δF]
      have hδsum : δT + δF = 1 := by funext b; cases b <;> simp [δT, δF]
      have hsumM : m.hom δT + m.hom δF = 1 := by rw [← map_add, hδsum, map_one]
      have hmT : m.hom δT = eT := by
        have h1 : m.hom (p₁Ring t) = g₁ t := ConcreteCategory.congr_hom hm₁ t
        have h2 : m.hom (p₂Ring t) = g₂ t := ConcreteCategory.congr_hom hm₂ t
        have hp1 : p₁Ring t = p₂Ring t * (δT - δF) := by
          funext b
          cases b with
          | true => simp [p₁Ring, p₂Ring, δT, δF]
          | false =>
            change negCoordAlgZMod3 t = t * (0 - 1)
            rw [negCoordAlgZMod3_apply_coord]; ring
        have hdiff : m.hom δT - m.hom δF = w := by
          have htw : g₂ t * (m.hom δT - m.hom δF) = g₁ t := by
            rw [← map_sub, ← h2, ← map_mul, ← hp1, h1]
          linear_combination (m.hom δT - m.hom δF) * ht_inv.symm + g₂ tInv * htw
        linear_combination m.hom δT * h22.symm + (2 : s.pt) * (hsumM + hdiff)
      have hmF : m.hom δF = eF := by linear_combination hsumM - heSum - hmT
      conv_lhs => rw [hv]
      rw [map_add, map_mul, map_mul, hmT, hmF]
      have h2t : m.hom (p₂Ring (v true)) = g₂ (v true) := ConcreteCategory.congr_hom hm₂ (v true)
      have h2f : m.hom (p₂Ring (v false)) = g₂ (v false) := ConcreteCategory.congr_hom hm₂ (v false)
      rw [h2t, h2f]; rfl
    have hpb' := Scheme.Spec.map_isPullback hpo.op.flip
    have hf_eq : f = Spec.map (CommRingCat.ofHom φ.toRingHom) := by
      dsimp only [f]; rw [torusPowIsogeny_def, torusMultiPowIsogeny_def]
    rw [hf_eq]; exact hpb'
  have : Etale q₂ := etale_specMap_piConst
  let W : X.Etale := Scheme.Etale.mk q₂
  have hisoEt : f.smallEtaleBaseChange.obj U ≅ W := by
    have hOver : (Scheme.Etale.forget X).obj (f.smallEtaleBaseChange.obj U) ≅
        (Scheme.Etale.forget X).obj W :=
      (f.smallEtaleBaseChangeCompForgetIso.app U) ≪≫
        CategoryTheory.Over.isoMk hpb.isoPullback.symm (by
          change hpb.isoPullback.inv ≫ q₂ = Limits.pullback.snd f f
          exact hpb.isoPullback_inv_snd)
    exact (Scheme.Etale.forgetFullyFaithful X).preimageIso hOver
  exact Sheaf.isConstant_of_iso X.smallEtaleTopology
    (smallEtalePullbackYonedaIso f U ≪≫
      X.smallEtaleTopology.yoneda.mapIso hisoEt ≪≫ yonedaSpecPiIsoConstantSheaf)

private lemma isTameLocalSystem_torusSq_zmod3 :
    let X := splitTorusScheme (ZMod 3) 1
    let f := torusPowIsogeny (ZMod 3) 1 2
    have : Etale f :=
      ((isTameFiniteEtaleCover_iff f).mp isTameFiniteEtaleCover_torusPowIsogeny_zmod3.1).2.1
    IsTameLocalSystem (X.smallEtaleTopology.yoneda.obj (Scheme.Etale.mk f)) :=
  (isTameLocalSystem_iff _).mpr
    ⟨_, _, isTameFiniteEtaleCover_torusPowIsogeny_zmod3.1,
      isTameFiniteEtaleCover_torusPowIsogeny_zmod3.2.1,
      isConstant_smallEtalePullback_torusSq_zmod3⟩

private lemma not_isConstant_torusSq_zmod3 :
    let X := splitTorusScheme (ZMod 3) 1
    let f := torusPowIsogeny (ZMod 3) 1 2
    have : Etale f :=
      ((isTameFiniteEtaleCover_iff f).mp isTameFiniteEtaleCover_torusPowIsogeny_zmod3.1).2.1
    ¬ (X.smallEtaleTopology.yoneda.obj (Scheme.Etale.mk f)).IsConstant X.smallEtaleTopology := by
  intro X f _ hconst
  let R := splitTorusRing (ZMod 3) 1
  let U : X.Etale := Scheme.Etale.mk f
  let F : Sheaf X.smallEtaleTopology (Type 0) := X.smallEtaleTopology.yoneda.obj U
  let φ : R →ₐ[ZMod 3] R := torusMultiPowAlgHom (ZMod 3) (fun _ : Fin 1 ↦ 2)
  obtain ⟨M, ⟨eM⟩⟩ := hconst.mem_essImage
  let TX : X.Etale := Scheme.Etale.mk (𝟙 X)
  have hTX : IsTerminal TX :=
    IsTerminal.isTerminalOfObj (Scheme.Etale.forget X) _ CategoryTheory.Over.mkIdTerminal
  have hEmptySec : IsEmpty (F.obj.obj (op TX)) := by
    refine ⟨fun s ↦ ?_⟩
    let sHom : TX ⟶ U := (X.smallEtaleTopology.yonedaEquiv.symm s).hom.app (op TX) (𝟙 TX)
    let sLeft : X ⟶ X := ((Scheme.Etale.forget X).map sHom).left
    have hs : sLeft ≫ f = 𝟙 X := by
      simpa [TX, U, sLeft] using CategoryTheory.Over.w ((Scheme.Etale.forget X).map sHom)
    let sRing : R →+* R :=
      ((Scheme.ΓSpecIso (.of R)).inv ≫ sLeft.appTop ≫ (Scheme.ΓSpecIso (.of R)).hom).hom
    have hscomp : ∀ r : R, sRing (φ r) = r := fun r ↦ by
      have htop : f.appTop ≫ sLeft.appTop = 𝟙 Γ(X, ⊤) := by
        simpa [Scheme.Hom.comp_appTop] using congrArg Scheme.Hom.appTop hs
      have h1 : (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop ≫ sLeft.appTop ≫
          (Scheme.ΓSpecIso (.of R)).hom = 𝟙 (CommRingCat.of R) := by
        rw [← Category.assoc (f := f.appTop), htop, Category.id_comp, Iso.inv_hom_id]
      have hf_nat : (Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop =
          CommRingCat.ofHom φ.toRingHom ≫ (Scheme.ΓSpecIso (.of R)).inv := by
        dsimp only [f]; rw [torusPowIsogeny_def, torusMultiPowIsogeny_def]
        exact (Scheme.ΓSpecIso_inv_naturality _).symm
      have h2 := ConcreteCategory.congr_hom h1 r
      rw [← Category.assoc (f := (Scheme.ΓSpecIso (.of R)).inv), hf_nat, Category.assoc] at h2
      exact h2
    let ev2 : R →ₐ[ZMod 3] ZMod 3 :=
      ((TauCeti.SplitTorus.pointsMulEquiv (R := ZMod 3) (A := ZMod 3)).symm
        (fun _ ↦ Units.mkOfMulEqOne (2 : ZMod 3) 2 (by decide))).ofConv
    let u : ZMod 3 := ev2 (sRing (torusCoordUnit (ZMod 3) (0 : Fin 1) : R))
    have hu2 : u ^ 2 = 2 := by
      have h1 : sRing ((torusCoordUnit (ZMod 3) (0 : Fin 1) : R) ^ 2) =
          (torusCoordUnit (ZMod 3) (0 : Fin 1) : R) := by
        have h2 := hscomp (torusCoordUnit (ZMod 3) (0 : Fin 1) : R)
        have hφ : φ (torusCoordUnit (ZMod 3) (0 : Fin 1) : R) =
            (torusCoordUnit (ZMod 3) (0 : Fin 1) : R) ^ 2 := by
          rw [coe_torusCoordUnit, torusMultiPowAlgHom_single, ← coe_torusCoordUnit]
        rwa [hφ] at h2
      calc u ^ 2 = ev2 (sRing ((torusCoordUnit (ZMod 3) (0 : Fin 1) : R) ^ 2)) := by
            rw [← map_pow ev2, ← map_pow sRing]
        _ = 2 := by
            rw [h1, coe_torusCoordUnit, TauCeti.SplitTorus.pointsMulEquiv_symm_apply_single]; rfl
    exact (by decide : ∀ x : ZMod 3, x ^ 2 ≠ 2) u hu2
  have hEmptyM : IsEmpty M := ⟨fun m ↦
    hEmptySec.elim (((constantSheafAdj X.smallEtaleTopology (Type 0) hTX).homEquiv M F eM.hom) m)⟩
  have hSubF : Subsingleton (F ⟶ F) := by
    have : Subsingleton (M ⟶ ((sheafSections X.smallEtaleTopology (Type 0)).obj (op TX)).obj F) :=
      TypeCat.homEquiv.subsingleton
    exact ((Iso.homCongr eM.symm (Iso.refl F)).trans
      ((constantSheafAdj X.smallEtaleTopology (Type 0) hTX).homEquiv M F)).subsingleton
  let σ : U ⟶ U :=
    MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom negCoordAlgZMod3.toRingHom)) (by
      change Spec.map _ ≫ f = f
      dsimp only [f]
      rw [torusPowIsogeny_def, torusMultiPowIsogeny_def, ← Spec.map_comp]
      exact congrArg Spec.map
        (CommRingCat.hom_ext (congrArg AlgHom.toRingHom negCoordAlgZMod3_comp_sq)))
  have hEqU : σ = 𝟙 U := X.smallEtaleTopology.yoneda.map_injective (Subsingleton.elim _ _)
  have hEqSpec : Spec.map (CommRingCat.ofHom negCoordAlgZMod3.toRingHom) = 𝟙 X :=
    congrArg (fun g : U ⟶ U ↦ ((Scheme.Etale.forget X).map g).left) hEqU
  have hEqRing : negCoordAlgZMod3.toRingHom = RingHom.id R := by
    have h1 : Scheme.Spec.map (CommRingCat.ofHom negCoordAlgZMod3.toRingHom).op =
        Scheme.Spec.map (𝟙 (CommRingCat.of R)).op := by
      rw [op_id, CategoryTheory.Functor.map_id]; exact hEqSpec
    exact congrArg CommRingCat.Hom.hom (Quiver.Hom.op_inj (Scheme.Spec.map_injective h1))
  have htEq : -(torusCoordUnit (ZMod 3) (0 : Fin 1) : R) =
      (torusCoordUnit (ZMod 3) (0 : Fin 1) : R) := by
    rw [← negCoordAlgZMod3_apply_coord]; exact DFunLike.congr_fun hEqRing _
  let ev1 : R →ₐ[ZMod 3] ZMod 3 :=
    ((TauCeti.SplitTorus.pointsMulEquiv (R := ZMod 3) (A := ZMod 3)).symm (fun _ ↦ 1)).ofConv
  have h1 := congrArg ev1 htEq
  have hev1 : ev1 (torusCoordUnit (ZMod 3) (0 : Fin 1) : R) = 1 := by
    rw [coe_torusCoordUnit, TauCeti.SplitTorus.pointsMulEquiv_symm_apply_single]; rfl
  rw [map_neg, hev1] at h1
  exact (by decide : (-1 : ZMod 3) ≠ 1) h1

/-- **Positive Non-Constant Tame Local System Witness in Characteristic `3`**: on `𝔾ₘ¹` over
`ZMod 3`, the representable small étale sheaf `F` of the squaring Kummer cover
`[2] : 𝔾ₘ¹ ⟶ 𝔾ₘ¹` is a tame local system (`IsTameLocalSystem F`) and is NOT a constant étale
sheaf (`¬ F.IsConstant X.smallEtaleTopology`). -/
theorem isTameLocalSystem_and_not_isConstant_zmod3 :
    let X := splitTorusScheme (ZMod 3) 1
    let f := torusPowIsogeny (ZMod 3) 1 2
    have : Etale f :=
      ((isTameFiniteEtaleCover_iff f).mp isTameFiniteEtaleCover_torusPowIsogeny_zmod3.1).2.1
    let F : Sheaf X.smallEtaleTopology (Type 0) :=
      X.smallEtaleTopology.yoneda.obj (Scheme.Etale.mk f)
    IsTameLocalSystem F ∧ ¬ F.IsConstant X.smallEtaleTopology :=
  ⟨isTameLocalSystem_torusSq_zmod3, not_isConstant_torusSq_zmod3⟩

end PositiveWitnesses

end AlgebraicGeometry.FiniteEtale
