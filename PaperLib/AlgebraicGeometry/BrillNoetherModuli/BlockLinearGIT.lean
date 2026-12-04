module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.BlockHilbertMumford
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.BlockLinearReductivity
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Ring.ULift
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Linear GIT for Products of General Linear Groups

Symmetric-power invariant separation and integral descent for polynomial matrix representations
of a block general linear group `H = ∏_{k : Fin m} GL_{d k}`:

1. **Symmetric-power representation and invariant separation
   (`exists_invariant_poly_of_zero_not_in_closure`)**: combining `BlockLinearRep` with complete
   reducibility (`exists_invariant_complement` from `BlockLinearReductivity`) produces an
   `H(F)`-invariant polynomial vanishing at `0` and nonvanishing at `v` whenever `0` does not lie
   in the Zariski closure of the orbit `H(F) · v` over a characteristic-`0` field `F`.
2. **Integral descent (`exists_int_invariant_poly_of_semistable`)**: combining the
   Hilbert–Mumford numerical criterion (`exists_destabilizing_onePS_of_zero_in_closure` from
   `BlockHilbertMumford`) with invariant separation and rationality descent yields an integral
   `H(K)`-invariant polynomial vanishing at `0` and nonvanishing at any Hilbert–Mumford semistable
   nonzero vector `v` over a characteristic-`0` field `K`.

## Main declarations

In `TauCeti.AlgebraicGeometry.KempfFlag`:

* `exists_invariant_poly_of_zero_not_in_closure`: invariant polynomial separation over any
  characteristic-`0` field `F`.
* `exists_int_invariant_poly_of_semistable`: integral invariant polynomial descent for
  Hilbert–Mumford semistable nonzero vectors over any characteristic-`0` field `K`.
-/

@[expose] public section

namespace TauCeti.AlgebraicGeometry.KempfFlag

open scoped Matrix

universe u

/-! ### Symmetric-Power Representation and Invariant Polynomials -/

private noncomputable def invVarSubst {m : ℕ} (d : Fin m → ℕ) :
    BlockGroupVar d → MvPolynomial (BlockGroupVar d) ℤ
  | Sum.inl ⟨k, p, q⟩ =>
      MvPolynomial.X (Sum.inr k) *
        (Matrix.adjugate
          (Matrix.of fun r s : Fin (d k) ↦ MvPolynomial.X (Sum.inl ⟨k, r, s⟩))) p q
  | Sum.inr k =>
      (Matrix.of fun r s : Fin (d k) ↦ MvPolynomial.X (Sum.inl ⟨k, r, s⟩)).det

private lemma aeval_invVarSubst {R : Type*} [CommRing R] {m : ℕ} {d : Fin m → ℕ}
    (g : ∀ k : Fin m, GL (Fin (d k)) R) (v : BlockGroupVar d) :
    MvPolynomial.aeval (blockGroupEval g) (invVarSubst d v) =
      blockGroupEval (fun k ↦ (g k)⁻¹) v := by
  cases v with
  | inl s =>
    rcases s with ⟨k, p, q⟩
    dsimp only [invVarSubst]
    rw [map_mul (MvPolynomial.aeval (R := ℤ) (blockGroupEval g)),
      MvPolynomial.aeval_X (R := ℤ) (blockGroupEval g),
      blockGroupEval_inl, blockGroupEval_inr]
    have hadj : MvPolynomial.aeval (R := ℤ) (blockGroupEval g)
        ((Matrix.adjugate (Matrix.of fun r s : Fin (d k) ↦
          MvPolynomial.X (Sum.inl ⟨k, r, s⟩ : BlockGroupVar d))) p q) =
        (Matrix.adjugate (g k).val) p q := by
      have hm := (MvPolynomial.aeval (R := ℤ) (blockGroupEval g)).map_adjugate
        (Matrix.of fun r s : Fin (d k) ↦ MvPolynomial.X (Sum.inl ⟨k, r, s⟩ : BlockGroupVar d))
      have harg : (MvPolynomial.aeval (R := ℤ) (blockGroupEval g)).mapMatrix
          (Matrix.of fun r s : Fin (d k) ↦
            MvPolynomial.X (Sum.inl ⟨k, r, s⟩ : BlockGroupVar d)) =
          (g k).val := by ext r s; simp
      rw [harg] at hm
      exact congrFun (congrFun hm p) q
    rw [hadj]
    have hinv_mat : (g k)⁻¹.val =
        (((Matrix.GeneralLinearGroup.det (g k))⁻¹ : Rˣ) : R) • Matrix.adjugate (g k).val := by
      have hmul : (g k).val *
          ((((Matrix.GeneralLinearGroup.det (g k))⁻¹ : Rˣ) : R) •
            Matrix.adjugate (g k).val) = 1 := by
        rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul]
        have h1 :
            (((Matrix.GeneralLinearGroup.det (g k))⁻¹ : Rˣ) : R) * (g k).val.det = 1 := by
          change (((Matrix.GeneralLinearGroup.det (g k))⁻¹ : Rˣ) : R) *
            ((Matrix.GeneralLinearGroup.det (g k) : Rˣ) : R) = 1
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
        rw [h1, one_smul]
      calc (g k)⁻¹.val = (g k)⁻¹.val * 1 := (Matrix.mul_one _).symm
        _ = (g k)⁻¹.val * ((g k).val *
              ((((Matrix.GeneralLinearGroup.det (g k))⁻¹ : Rˣ) : R) •
                Matrix.adjugate (g k).val)) := by rw [hmul]
        _ = ((g k)⁻¹.val * (g k).val) * _ := (Matrix.mul_assoc _ _ _).symm
        _ = _ := by rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.GeneralLinearGroup.coe_one, Matrix.one_mul]
    rw [hinv_mat, Matrix.smul_apply, smul_eq_mul]
  | inr k =>
    simp only [invVarSubst, blockGroupEval_inr]
    have hdet : MvPolynomial.aeval (R := ℤ) (blockGroupEval g)
        (Matrix.of fun r s : Fin (d k) ↦
          MvPolynomial.X (Sum.inl ⟨k, r, s⟩ : BlockGroupVar d)).det =
        (g k).val.det := by
      rw [AlgHom.map_det]
      congr 1; ext r s; simp
    rw [hdet]
    simp [map_inv]

private noncomputable def actPoly {R : Type u} [CommRing R] {m M : ℕ} {d : Fin m → ℕ}
    (ρ : BlockLinearRep.{u} d M) (g : ∀ k : Fin m, GL (Fin (d k)) R) :
    MvPolynomial (Fin M) R →ₐ[R] MvPolynomial (Fin M) R :=
  MvPolynomial.aeval fun i ↦
    ∑ j : Fin M, MvPolynomial.C (ρ.eval (fun k ↦ (g k)⁻¹) i j) * MvPolynomial.X j

private lemma actPoly_C {R : Type u} [CommRing R] {m M : ℕ} {d : Fin m → ℕ}
    (ρ : BlockLinearRep.{u} d M) (g : ∀ k : Fin m, GL (Fin (d k)) R) (r : R) :
    actPoly ρ g (MvPolynomial.C r) = MvPolynomial.C r :=
  MvPolynomial.aeval_C _ r

private lemma eval_actPoly {R : Type u} [CommRing R] {m M : ℕ} {d : Fin m → ℕ}
    (ρ : BlockLinearRep.{u} d M) (g : ∀ k : Fin m, GL (Fin (d k)) R) (w : Fin M → R)
    (P : MvPolynomial (Fin M) R) :
    MvPolynomial.eval w (actPoly ρ g P) =
      MvPolynomial.eval (ρ.eval (fun k ↦ (g k)⁻¹) *ᵥ w) P := by
  have hcomp : (MvPolynomial.eval w).comp (actPoly ρ g).toRingHom =
      MvPolynomial.eval (ρ.eval (fun k ↦ (g k)⁻¹) *ᵥ w) :=
    MvPolynomial.ringHom_ext (fun r ↦ by simp [actPoly]) (fun i ↦ by
      simp [actPoly, Matrix.mulVec, dotProduct])
  exact RingHom.congr_fun hcomp P

private lemma actPoly_one {R : Type u} [CommRing R] {m M : ℕ} {d : Fin m → ℕ}
    (ρ : BlockLinearRep.{u} d M) :
    actPoly ρ (fun _ ↦ (1 : GL (Fin (d _)) R)) = AlgHom.id R (MvPolynomial (Fin M) R) := by
  apply MvPolynomial.algHom_ext; intro i
  simp only [actPoly, inv_one, ρ.eval_one', Matrix.one_apply, MvPolynomial.aeval_X,
    AlgHom.id_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji.symm]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma actPoly_mul {R : Type u} [CommRing R] {m M : ℕ} {d : Fin m → ℕ}
    (ρ : BlockLinearRep.{u} d M) (g h : ∀ k : Fin m, GL (Fin (d k)) R) :
    actPoly ρ (fun k ↦ g k * h k) = (actPoly ρ g).comp (actPoly ρ h) := by
  apply MvPolynomial.algHom_ext; intro i
  simp only [actPoly, mul_inv_rev, ρ.eval_mul', AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum,
    map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_mul, ← map_sum]
  rfl

private abbrev MonIdx (M D : ℕ) : Type :=
  {α : Fin M → Fin (D + 1) // ∑ i : Fin M, (α i).1 ≤ D}

private noncomputable def monIdxToFinsupp {M D : ℕ} (α : MonIdx M D) : Fin M →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (α.1 i).1

private lemma monIdxToFinsupp_inj {M D : ℕ} :
    Function.Injective (monIdxToFinsupp (M := M) (D := D)) := by
  intro α β h
  apply Subtype.ext; funext i; apply Fin.ext
  exact congrFun (Finsupp.equivFunOnFinite.symm.injective h) i

private lemma exists_monIdx_eq_of_sum_le {M D : ℕ} {s : Fin M →₀ ℕ}
    (hs : s.sum (fun _ k ↦ k) ≤ D) :
    ∃ α : MonIdx M D, monIdxToFinsupp α = s := by
  have hsum : ∑ j : Fin M, s j = s.sum (fun _ k ↦ k) :=
    (Finsupp.sum_of_support_subset s (Finset.subset_univ _) (fun _ k ↦ k) (fun _ _ ↦ rfl)).symm
  have hle_i : ∀ i : Fin M, s i < D + 1 := fun i ↦ by
    have h1 : s i ≤ ∑ j : Fin M, s j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  exact ⟨⟨fun i ↦ ⟨s i, hle_i i⟩, hsum.symm ▸ hs⟩, by ext i; rfl⟩

private lemma eq_sum_monIdx_of_totalDegree_le {R : Type u} [CommRing R] {M D : ℕ}
    (e : MonIdx M D ≃ Fin (Fintype.card (MonIdx M D)))
    {P : MvPolynomial (Fin M) R} (hP : P.totalDegree ≤ D) :
    P = ∑ a : Fin (Fintype.card (MonIdx M D)),
      MvPolynomial.C (P.coeff (monIdxToFinsupp (e.symm a))) *
        MvPolynomial.monomial (monIdxToFinsupp (e.symm a)) 1 := by
  apply MvPolynomial.ext; intro s
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  by_cases hs : s.sum (fun _ k ↦ k) ≤ D
  · obtain ⟨α, hα⟩ := exists_monIdx_eq_of_sum_le hs
    rw [Finset.sum_eq_single (e α)]
    · simp [hα]
    · intro a _ ha
      have hne : monIdxToFinsupp (e.symm a) ≠ s := fun heq ↦
        ha (by
          rw [← e.apply_symm_apply a]
          exact congrArg e (monIdxToFinsupp_inj (heq.trans hα.symm)))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have h0 : P.coeff s = 0 := by
      by_contra hne
      have hmem : s ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
      exact hs ((Finset.le_sup (f := fun s : Fin M →₀ ℕ ↦ s.sum fun _ k ↦ k) hmem).trans hP)
    rw [h0]
    symm; refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hne : monIdxToFinsupp (e.symm a) ≠ s := fun heq ↦ hs (by
      rw [← heq]
      have h2 : (monIdxToFinsupp (e.symm a)).sum (fun _ k ↦ k) =
          ∑ i : Fin M, ((e.symm a).1 i).1 :=
        Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl)
      rw [h2]; exact (e.symm a).2)
    simp [hne]

private lemma totalDegree_actPoly_le {R : Type u} [CommRing R] {m M : ℕ} {d : Fin m → ℕ}
    (ρ : BlockLinearRep.{u} d M) (g : ∀ k : Fin m, GL (Fin (d k)) R)
    {P : MvPolynomial (Fin M) R} {D : ℕ} (hP : P.totalDegree ≤ D) :
    (actPoly ρ g P).totalDegree ≤ D := by
  rw [P.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  have hsD : s.sum (fun _ e ↦ e) ≤ D :=
    (Finset.le_sup (f := fun s : Fin M →₀ ℕ ↦ s.sum fun _ e ↦ e) hs).trans hP
  have hmon : actPoly ρ g (MvPolynomial.monomial s (P.coeff s)) =
      MvPolynomial.C (P.coeff s) * ∏ i ∈ s.support,
        (∑ j : Fin M,
          MvPolynomial.C (ρ.eval (fun k ↦ (g k)⁻¹) i j) * MvPolynomial.X j) ^ (s i) := by
    simp only [actPoly, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  rw [hmon]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  have hprod : ∀ T : Finset (Fin M),
      (∏ i ∈ T,
        (∑ j : Fin M,
          MvPolynomial.C (ρ.eval (fun k ↦ (g k)⁻¹) i j) * MvPolynomial.X j) ^ (s i)).totalDegree ≤
        ∑ i ∈ T, s i := by
    intro T; induction T using Finset.induction_on with
    | empty => simp
    | insert i T hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ ih)
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      have hlin : (∑ j : Fin M,
          MvPolynomial.C (ρ.eval (fun k ↦ (g k)⁻¹) i j) * MvPolynomial.X j).totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_monomial_le (Finsupp.single j 1) (1 : R)).trans (by simp)
      calc s i * _ ≤ s i * 1 := Nat.mul_le_mul_left _ hlin
        _ = s i := mul_one _
  exact (hprod s.support).trans hsD

private noncomputable def symRep {m M : ℕ} {d : Fin m → ℕ}
    (ρ : BlockLinearRep.{u} d M) (D : ℕ) :
    BlockLinearRep.{u} d (Fintype.card (MonIdx M D)) := by
  let e : MonIdx M D ≃ Fin (Fintype.card (MonIdx M D)) := Fintype.equivFin (MonIdx M D)
  let A := MvPolynomial (BlockGroupVar d) ℤ
  let ρInvPoly : Matrix (Fin M) (Fin M) A :=
    fun i j ↦ MvPolynomial.bind₁ (invVarSubst d) (ρ.poly i j)
  let linForm : Fin M → MvPolynomial (Fin M) A := fun i ↦
    ∑ j : Fin M, MvPolynomial.C (ρInvPoly i j) * MvPolynomial.X j
  let imgMon : MonIdx M D → MvPolynomial (Fin M) A := fun β ↦
    ∏ i : Fin M, (linForm i) ^ (β.1 i).1
  let polyMat : Matrix (Fin (Fintype.card (MonIdx M D))) (Fin (Fintype.card (MonIdx M D))) A :=
    fun a b ↦ (imgMon (e.symm b)).coeff (monIdxToFinsupp (e.symm a))
  have hmap_img : ∀ (R : Type u) [CommRing R] (g : ∀ k, GL (Fin (d k)) R) (β : MonIdx M D),
      MvPolynomial.map (MvPolynomial.aeval (R := ℤ) (blockGroupEval g)).toRingHom (imgMon β) =
        actPoly ρ g (MvPolynomial.monomial (monIdxToFinsupp β) 1) := by
    intro R _ g β
    have hρinv : ∀ i j, MvPolynomial.aeval (R := ℤ) (blockGroupEval g) (ρInvPoly i j) =
        ρ.eval (fun k ↦ (g k)⁻¹) i j := fun i j ↦ by
      simp only [ρInvPoly, BlockLinearRep.eval_apply, MvPolynomial.aeval_bind₁]
      congr 2; funext v; exact aeval_invVarSubst g v
    have hmon_eq : MvPolynomial.monomial (monIdxToFinsupp β) (1 : R) =
        ∏ i : Fin M, (MvPolynomial.X i) ^ (β.1 i).1 := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset _
        (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
      rfl
    rw [hmon_eq, map_prod]
    simp only [linForm, map_prod, map_pow, map_sum, map_mul, MvPolynomial.map_C,
      MvPolynomial.map_X, actPoly, MvPolynomial.aeval_X]
    refine Finset.prod_congr rfl fun i _ ↦ congrArg (· ^ (β.1 i).1) ?_
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * MvPolynomial.X j) ?_
    exact congrArg MvPolynomial.C (hρinv i j)
  have hcoeff_img : ∀ (R : Type u) [CommRing R] (g : ∀ k, GL (Fin (d k)) R) (a b : Fin _),
      MvPolynomial.aeval (R := ℤ) (blockGroupEval g) (polyMat a b) =
        (actPoly ρ g (MvPolynomial.monomial (monIdxToFinsupp (e.symm b)) 1)).coeff
          (monIdxToFinsupp (e.symm a)) := by
    intro R _ g a b
    rw [← hmap_img R g (e.symm b), MvPolynomial.coeff_map]; rfl
  have hexpand : ∀ (R : Type u) [CommRing R] (P : MvPolynomial (Fin M) R), P.totalDegree ≤ D →
      P = ∑ a : Fin (Fintype.card (MonIdx M D)),
        MvPolynomial.C (P.coeff (monIdxToFinsupp (e.symm a))) *
          MvPolynomial.monomial (monIdxToFinsupp (e.symm a)) 1 :=
    fun _ _ _ hP ↦ eq_sum_monIdx_of_totalDegree_le e hP
  exact
    { poly := polyMat
      eval_one := fun R _ ↦ by
        ext a b
        rw [hcoeff_img R _ a b, actPoly_one, AlgHom.id_apply, MvPolynomial.coeff_monomial,
          Matrix.one_apply]
        by_cases h : a = b
        · subst h; simp
        · have hne : monIdxToFinsupp (e.symm b) ≠ monIdxToFinsupp (e.symm a) := fun heq ↦
            h (e.symm.injective (monIdxToFinsupp_inj heq)).symm
          simp [h, hne]
      eval_mul := fun R _ g h ↦ by
        ext a b
        simp only [Matrix.of_apply, Matrix.mul_apply, hcoeff_img R _ a b, actPoly_mul,
          AlgHom.comp_apply]
        have hdeg : (actPoly ρ h
            (MvPolynomial.monomial (monIdxToFinsupp (e.symm b)) 1)).totalDegree ≤ D := by
          refine totalDegree_actPoly_le ρ h ?_
          refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
          have h2 : (monIdxToFinsupp (e.symm b)).sum (fun _ ↦ id) =
              ∑ i : Fin M, ((e.symm b).1 i).1 :=
            Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl)
          rw [h2]; exact (e.symm b).2
        conv_lhs => rw [hexpand R _ hdeg]
        simp only [map_sum, map_mul, actPoly_C, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [hcoeff_img R g a c, hcoeff_img R h c b, mul_comm]
      weight := fun a s ↦ - ∑ i : Fin M, (((e.symm a).1 i).1 : ℤ) * ρ.weight i s
      eval_diag := fun R _ t ↦ by
        ext a b
        rw [hcoeff_img R _ a b, Matrix.diagonal_apply]
        have hmon_diag : actPoly ρ (fun k ↦ glDiagonal (t k))
            (MvPolynomial.monomial (monIdxToFinsupp (e.symm b)) 1) =
            MvPolynomial.C (∏ s : Σ k : Fin m, Fin (d k),
              (((t s.1 s.2) ^
                (- ∑ i : Fin M, (((e.symm b).1 i).1 : ℤ) * ρ.weight i s) : Rˣ) : R)) *
              MvPolynomial.monomial (monIdxToFinsupp (e.symm b)) 1 := by
          have hmon_eq : MvPolynomial.monomial (monIdxToFinsupp (e.symm b)) (1 : R) =
              ∏ i : Fin M, (MvPolynomial.X i) ^ ((e.symm b).1 i).1 := by
            rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset _
              (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]; rfl
          rw [hmon_eq, map_prod]
          have hlin : ∀ i : Fin M, actPoly ρ (fun k ↦ glDiagonal (t k)) (MvPolynomial.X i) =
              MvPolynomial.C (∏ s : Σ k : Fin m, Fin (d k),
                (((t s.1 s.2) ^ (- ρ.weight i s) : Rˣ) : R)) * MvPolynomial.X i := fun i ↦ by
            simp only [actPoly, glDiagonal_inv, ρ.eval_diag', MvPolynomial.aeval_X,
              Matrix.diagonal_apply]
            rw [Finset.sum_eq_single i]
            · simp [zpow_neg]
            · intro j _ hji; simp [hji.symm]
            · intro h; exact absurd (Finset.mem_univ i) h
          simp_rw [map_pow, hlin, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod]
          congr 2
          have hu : (∏ i : Fin M,
              (∏ s : Σ k : Fin m, Fin (d k), (t s.1 s.2) ^ (-ρ.weight i s)) ^
                ((e.symm b).1 i).1 : Rˣ) =
              ∏ s : Σ k : Fin m, Fin (d k),
                (t s.1 s.2) ^ (- ∑ i : Fin M, (((e.symm b).1 i).1 : ℤ) * ρ.weight i s) := by
            have h1 : ∀ i : Fin M,
                (∏ s : Σ k : Fin m, Fin (d k), (t s.1 s.2) ^ (-ρ.weight i s)) ^
                  ((e.symm b).1 i).1 =
                ∏ s : Σ k : Fin m, Fin (d k),
                  (t s.1 s.2) ^ (-(((e.symm b).1 i).1 : ℤ) * ρ.weight i s) := fun i ↦ by
              rw [← Finset.prod_pow]
              refine Finset.prod_congr rfl fun s _ ↦ ?_
              rw [← zpow_natCast, ← zpow_mul]; congr 1; ring
            simp_rw [h1]; rw [Finset.prod_comm]
            refine Finset.prod_congr rfl fun s _ ↦ ?_
            have hzpow_sum : ∀ (u : Rˣ) (f : Fin M → ℤ) (T : Finset (Fin M)),
                ∏ i ∈ T, u ^ (f i) = u ^ (∑ i ∈ T, f i) := by
              intro u f T; induction T using Finset.induction_on with
              | empty => simp
              | insert x T hx ih =>
                rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add]
            rw [hzpow_sum]; congr 1
            simp [Finset.sum_neg_distrib]
          have hval := congrArg (Units.coeHom R) hu
          simpa only [map_prod, map_pow, Units.coeHom_apply] using hval
        rw [hmon_diag, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
        by_cases h : a = b
        · subst h; simp
        · have hne : monIdxToFinsupp (e.symm b) ≠ monIdxToFinsupp (e.symm a) := fun heq ↦
            h (e.symm.injective (monIdxToFinsupp_inj heq)).symm
          simp [h, hne] }

/-- For any characteristic-`0` field `F`, any polynomial representation `ρ` of
`H = ∏_{k : Fin m} GL_{d k}`, and any vector `v : Fin M → F` whose orbit ideal `orbitIdeal ρ v`
contains a polynomial nonvanishing at `0` (so `0` does not lie in the Zariski closure of
`H(F) · v`), there exists an `H(F)`-invariant polynomial `P : MvPolynomial (Fin M) F` satisfying
`MvPolynomial.eval 0 P = 0` and `MvPolynomial.aeval v P ≠ 0`. -/
theorem exists_invariant_poly_of_zero_not_in_closure {F : Type u} [Field F] [CharZero F]
    {m M : ℕ} {d : Fin m → ℕ} (ρ : BlockLinearRep.{u} d M) (v : Fin M → F)
    (hsep : ∃ Q ∈ orbitIdeal ρ v, MvPolynomial.eval 0 Q ≠ 0) :
    ∃ P : MvPolynomial (Fin M) F,
      MvPolynomial.eval 0 P = 0 ∧
      MvPolynomial.aeval v P ≠ 0 ∧
      ∀ (g : ∀ k : Fin m, GL (Fin (d k)) F) (w : Fin M → F),
        MvPolynomial.aeval (ρ.eval g *ᵥ w) P = MvPolynomial.aeval w P := by
  classical
  obtain ⟨Q, hQorb, hQ0⟩ := hsep
  let D := Q.totalDegree
  let e : MonIdx M D ≃ Fin (Fintype.card (MonIdx M D)) := Fintype.equivFin (MonIdx M D)
  let σ := symRep ρ D
  let toPoly : (Fin (Fintype.card (MonIdx M D)) → F) →ₗ[F] MvPolynomial (Fin M) F :=
    { toFun := fun c ↦
        ∑ a, MvPolynomial.C (c a) * MvPolynomial.monomial (monIdxToFinsupp (e.symm a)) 1
      map_add' := fun c₁ c₂ ↦ by simp [← Finset.sum_add_distrib, add_mul]
      map_smul' := fun r c ↦ by simp [MvPolynomial.smul_eq_C_mul, Finset.mul_sum, mul_assoc] }
  have htoPoly_act : ∀ (g : ∀ k, GL (Fin (d k)) F) (c : Fin _ → F),
      toPoly (σ.eval g *ᵥ c) = actPoly ρ g (toPoly c) := by
    intro g c
    have hcoeff_eq : ∀ a b, σ.eval g a b =
        (actPoly ρ g (MvPolynomial.monomial (monIdxToFinsupp (e.symm b)) 1)).coeff
          (monIdxToFinsupp (e.symm a)) := by
      intro a b
      rw [BlockLinearRep.eval_apply]
      have hmap : MvPolynomial.map (MvPolynomial.aeval (R := ℤ) (blockGroupEval g)).toRingHom
          (∏ i : Fin M,
            (∑ j : Fin M,
              MvPolynomial.C (MvPolynomial.bind₁ (invVarSubst d) (ρ.poly i j)) *
                MvPolynomial.X j) ^ ((e.symm b).1 i).1) =
          actPoly ρ g (MvPolynomial.monomial (monIdxToFinsupp (e.symm b)) 1) := by
        have hmon_eq : MvPolynomial.monomial (monIdxToFinsupp (e.symm b)) (1 : F) =
            ∏ i : Fin M, (MvPolynomial.X i) ^ ((e.symm b).1 i).1 := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_of_support_subset _
            (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]; rfl
        rw [hmon_eq, map_prod]
        simp only [map_prod, map_pow, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X,
          actPoly, MvPolynomial.aeval_X]
        refine Finset.prod_congr rfl fun i _ ↦ congrArg (· ^ ((e.symm b).1 i).1) ?_
        refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * MvPolynomial.X j) ?_
        congr 1
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, BlockLinearRep.eval_apply,
          MvPolynomial.aeval_bind₁]
        congr 2; funext x; exact aeval_invVarSubst g x
      rw [← hmap, MvPolynomial.coeff_map]; rfl
    apply MvPolynomial.ext; intro s
    simp only [toPoly, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, actPoly_C,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    by_cases hs : ∃ a, monIdxToFinsupp (e.symm a) = s
    · obtain ⟨a, rfl⟩ := hs
      rw [Finset.sum_eq_single a]
      · simp only [MvPolynomial.coeff_monomial, ↓reduceIte, mul_one, Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun b _ ↦ by rw [hcoeff_eq a b, mul_comm]
      · intro a' _ ha'
        have hne : monIdxToFinsupp (e.symm a') ≠ monIdxToFinsupp (e.symm a) := fun heq ↦
          ha' (e.symm.injective (monIdxToFinsupp_inj heq))
        simp [MvPolynomial.coeff_monomial, hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    · push Not at hs
      have hLHS : ∑ a, (σ.eval g *ᵥ c) a *
          (MvPolynomial.monomial (monIdxToFinsupp (e.symm a)) (1 : F)).coeff s = 0 :=
        Finset.sum_eq_zero fun a _ ↦ by simp [MvPolynomial.coeff_monomial, hs a]
      rw [hLHS]; symm
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hdeg : (actPoly ρ g
          (MvPolynomial.monomial (monIdxToFinsupp (e.symm b)) (1 : F))).totalDegree ≤ D := by
        refine totalDegree_actPoly_le ρ g ((MvPolynomial.totalDegree_monomial_le _ _).trans ?_)
        have h2 : (monIdxToFinsupp (e.symm b)).sum (fun _ ↦ id) =
            ∑ i : Fin M, ((e.symm b).1 i).1 :=
          Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ rfl)
        rw [h2]; exact (e.symm b).2
      have hc0 : (actPoly ρ g
          (MvPolynomial.monomial (monIdxToFinsupp (e.symm b)) (1 : F))).coeff s = 0 := by
        by_contra hne
        have hsum_le : s.sum (fun _ k ↦ k) ≤ D :=
          (Finset.le_sup (f := fun s : Fin M →₀ ℕ ↦ s.sum fun _ k ↦ k)
            (MvPolynomial.mem_support_iff.mpr hne)).trans hdeg
        obtain ⟨α, hα⟩ := exists_monIdx_eq_of_sum_le hsum_le
        exact hs (e α) (by simpa only [Equiv.symm_apply_apply] using hα)
      rw [hc0, mul_zero]
  let W₁ : Submodule F (Fin (Fintype.card (MonIdx M D)) → F) :=
    { carrier := {c | MvPolynomial.eval 0 (toPoly c) = 0 ∧
        ∃ a : F, ∀ g : ∀ k, GL (Fin (d k)) F, MvPolynomial.eval (ρ.eval g *ᵥ v) (toPoly c) = a}
      add_mem' := fun ⟨h0₁, a₁, ha₁⟩ ⟨h0₂, a₂, ha₂⟩ ↦
        ⟨by rw [map_add, map_add, h0₁, h0₂, add_zero], a₁ + a₂, fun g ↦ by
          rw [map_add, map_add, ha₁ g, ha₂ g]⟩
      zero_mem' := ⟨by simp, 0, fun _ ↦ by simp⟩
      smul_mem' := fun r _ ⟨h0, a, ha⟩ ↦
        ⟨by rw [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, h0, mul_zero],
          r * a, fun g ↦ by
            rw [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, ha g]⟩ }
  let W₀ : Submodule F (Fin (Fintype.card (MonIdx M D)) → F) :=
    { carrier := {c | MvPolynomial.eval 0 (toPoly c) = 0 ∧
        ∀ g : ∀ k, GL (Fin (d k)) F, MvPolynomial.eval (ρ.eval g *ᵥ v) (toPoly c) = 0}
      add_mem' := fun ⟨h0₁, ha₁⟩ ⟨h0₂, ha₂⟩ ↦
        ⟨by rw [map_add, map_add, h0₁, h0₂, add_zero], fun g ↦ by
          rw [map_add, map_add, ha₁ g, ha₂ g, add_zero]⟩
      zero_mem' := ⟨by simp, fun _ ↦ by simp⟩
      smul_mem' := fun r _ ⟨h0, ha⟩ ↦
        ⟨by rw [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, h0, mul_zero],
          fun g ↦ by
            rw [map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, ha g,
              mul_zero]⟩ }
  have hW_inv : ∀ (g : ∀ k, GL (Fin (d k)) F) (c : Fin _ → F),
      MvPolynomial.eval 0 (toPoly (σ.eval g *ᵥ c)) = MvPolynomial.eval 0 (toPoly c) ∧
      ∀ h, MvPolynomial.eval (ρ.eval h *ᵥ v) (toPoly (σ.eval g *ᵥ c)) =
        MvPolynomial.eval (ρ.eval (fun k ↦ (g k)⁻¹ * h k) *ᵥ v) (toPoly c) := fun g c ↦ by
    rw [htoPoly_act]
    refine ⟨by rw [eval_actPoly, Matrix.mulVec_zero], fun h ↦ ?_⟩
    rw [eval_actPoly, Matrix.mulVec_mulVec, ← ρ.eval_mul']
  obtain ⟨U, hUle, hUinv, hUsup, hUinf⟩ := exists_invariant_complement σ W₀ W₁
    (fun _ ⟨h0, ha⟩ ↦ ⟨h0, 0, ha⟩)
    (fun g c ⟨h0, ha⟩ ↦ ⟨(hW_inv g c).1.trans h0, fun h ↦ ((hW_inv g c).2 h).trans (ha _)⟩)
    (fun g c ⟨h0, a, ha⟩ ↦ ⟨(hW_inv g c).1.trans h0, a, fun h ↦ ((hW_inv g c).2 h).trans (ha _)⟩)
  -- Express `f₀ = Q - C (eval 0 Q)` as `toPoly c₀` with `c₀ ∈ W₁`.
  let f₀ : MvPolynomial (Fin M) F := Q - MvPolynomial.C (MvPolynomial.eval 0 Q)
  let c₀ : Fin (Fintype.card (MonIdx M D)) → F := fun a ↦
    f₀.coeff (monIdxToFinsupp (e.symm a))
  have htoPoly_c₀ : toPoly c₀ = f₀ := by
    have hdeg : f₀.totalDegree ≤ D :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le le_rfl (by simp))
    exact (eq_sum_monIdx_of_totalDegree_le e hdeg).symm
  have hc₀_W₁ : c₀ ∈ W₁ := by
    refine ⟨by rw [htoPoly_c₀]; simp [f₀], -MvPolynomial.eval 0 Q, fun g ↦ ?_⟩
    rw [htoPoly_c₀]
    have hQg : MvPolynomial.eval (ρ.eval g *ᵥ v) Q = 0 := hQorb g
    simp [f₀, hQg]
  rw [← hUsup] at hc₀_W₁
  obtain ⟨cA, hcA, cP, hcP, hsum_c⟩ := Submodule.mem_sup.mp hc₀_W₁
  refine ⟨toPoly cP, (hUle hcP).1, ?_, ?_⟩
  · have hv_eq : MvPolynomial.eval v (toPoly cP) = -MvPolynomial.eval 0 Q := by
      have h1 := congrArg (fun c ↦ MvPolynomial.eval v (toPoly c)) hsum_c
      rw [map_add, map_add, htoPoly_c₀] at h1
      have hA1 : MvPolynomial.eval v (toPoly cA) = 0 := by
        simpa [ρ.eval_one'] using hcA.2 (fun _ ↦ 1)
      have hQ1 : MvPolynomial.eval v Q = 0 := by simpa [ρ.eval_one'] using hQorb (fun _ ↦ 1)
      simp only [f₀, map_sub, MvPolynomial.eval_C, hQ1, zero_sub, hA1, zero_add] at h1
      exact h1
    simpa [MvPolynomial.aeval_eq_eval, hv_eq] using neg_ne_zero.mpr hQ0
  · intro g w
    have hfix : σ.eval (fun k ↦ (g k)⁻¹) *ᵥ cP = cP := by
      have hsubU : σ.eval (fun k ↦ (g k)⁻¹) *ᵥ cP - cP ∈ U :=
        U.sub_mem (hUinv _ cP hcP) hcP
      have hsubW₀ : σ.eval (fun k ↦ (g k)⁻¹) *ᵥ cP - cP ∈ W₀ := by
        obtain ⟨h0, a, ha⟩ := hUle hcP
        refine ⟨by rw [map_sub, map_sub, (hW_inv _ cP).1, sub_self], fun h ↦ ?_⟩
        rw [map_sub, map_sub, (hW_inv _ cP).2 h, ha _, ha h, sub_self]
      have h0 := (Submodule.mem_bot F).mp (hUinf ▸ Submodule.mem_inf.mpr ⟨hsubW₀, hsubU⟩)
      exact sub_eq_zero.mp h0
    have h1 := congrArg (fun c ↦ MvPolynomial.eval w (toPoly c)) hfix
    rw [htoPoly_act, eval_actPoly] at h1
    simpa [MvPolynomial.aeval_eq_eval] using h1

/-! ### Descent of the Invariant Polynomial to `ℤ` -/

private lemma eval_qDiff.{v} {m M : ℕ} {d : Fin m → ℕ} (ρ : BlockLinearRep.{u} d M)
    (P : MvPolynomial (Fin M) ℚ) {S : Type v} [CommRing S] [Algebra ℚ S]
    (gS : ∀ k, GL (Fin (d k)) S) (wS : Fin M → S) :
    MvPolynomial.eval₂Hom (algebraMap ℚ S) (Sum.elim (blockGroupEval gS) wS)
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun i ↦ ∑ j : Fin M,
            (MvPolynomial.map (Int.castRingHom ℚ) (ρ.poly i j)).rename Sum.inl *
              MvPolynomial.X (Sum.inr j)) P - P.rename Sum.inr) =
      MvPolynomial.aeval
          (fun i ↦ ∑ j, MvPolynomial.aeval (blockGroupEval gS) (ρ.poly i j) * wS j) P -
        MvPolynomial.aeval wS P := by
  rw [map_sub]
  congr 1
  · have hcomp : (MvPolynomial.eval₂Hom (algebraMap ℚ S)
          (Sum.elim (blockGroupEval gS) wS)).comp
        (MvPolynomial.eval₂Hom MvPolynomial.C (fun i ↦ ∑ j : Fin M,
          (MvPolynomial.map (Int.castRingHom ℚ) (ρ.poly i j)).rename Sum.inl *
            MvPolynomial.X (Sum.inr j))) =
        (MvPolynomial.aeval
          (fun i ↦ ∑ j,
            MvPolynomial.aeval (blockGroupEval gS) (ρ.poly i j) * wS j)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro q; simp
      · intro i
        simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', map_sum, map_mul,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, Sum.elim_inr]
        refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * wS j) ?_
        have hr : (MvPolynomial.eval₂Hom (algebraMap ℚ S)
              (Sum.elim (blockGroupEval gS) wS)).comp
            ((MvPolynomial.rename
                (Sum.inl : BlockGroupVar d → BlockGroupVar d ⊕ Fin M)).toRingHom.comp
              (MvPolynomial.map (Int.castRingHom ℚ))) =
            (MvPolynomial.aeval (R := ℤ) (blockGroupEval gS)).toRingHom :=
          MvPolynomial.ringHom_ext (fun n ↦ by simp) (fun b ↦ by simp)
        exact RingHom.congr_fun hr (ρ.poly i j)
    exact RingHom.congr_fun hcomp P
  · have hr : (MvPolynomial.eval₂Hom (algebraMap ℚ S) (Sum.elim (blockGroupEval gS) wS)).comp
        (MvPolynomial.rename (Sum.inr : Fin M → BlockGroupVar d ⊕ Fin M)).toRingHom =
        (MvPolynomial.aeval wS).toRingHom :=
      MvPolynomial.ringHom_ext (fun q ↦ by simp) (fun i ↦ by simp)
    exact RingHom.congr_fun hr P

/-- For any characteristic-`0` field `K`, any polynomial representation `ρ` of
`H = ∏_{k : Fin m} GL_{d k}`, and any nonzero vector `v : Fin M → K` satisfying the
Hilbert–Mumford semistability criterion over `AlgebraicClosure K` (every `h ∈ H(AlgebraicClosure K)`
and integral one-parameter subgroup `μ` admits a nonzero coordinate of `ρ.eval h *ᵥ v` with
nonpositive `μ`-weight), there exists an integral polynomial `P : MvPolynomial (Fin M) ℤ` with
`MvPolynomial.eval 0 P = 0`, `MvPolynomial.aeval v P ≠ 0`, and `H(K)`-invariance on `Fin M → K`. -/
theorem exists_int_invariant_poly_of_semistable {K : Type u} [Field K] [CharZero K]
    {m M : ℕ} {d : Fin m → ℕ} (ρ : BlockLinearRep.{u} d M) (v : Fin M → K) (hv : v ≠ 0)
    (hss : ∀ (h : ∀ k : Fin m, GL (Fin (d k)) (AlgebraicClosure K))
        (μ : (Σ k : Fin m, Fin (d k)) → ℤ),
      ∃ i : Fin M,
        (ρ.eval h *ᵥ (algebraMap K (AlgebraicClosure K) ∘ v)) i ≠ 0 ∧
        ∑ s : Σ k : Fin m, Fin (d k), ρ.weight i s * μ s ≤ 0) :
    ∃ P : MvPolynomial (Fin M) ℤ,
      MvPolynomial.eval 0 P = 0 ∧
      MvPolynomial.aeval v P ≠ 0 ∧
      ∀ (g : ∀ k : Fin m, GL (Fin (d k)) K) (w : Fin M → K),
        MvPolynomial.aeval (ρ.eval g *ᵥ w) P = MvPolynomial.aeval w P := by
  classical
  let F := AlgebraicClosure K
  let ιKF : K →+* F := algebraMap K F
  let vF : Fin M → F := ιKF ∘ v
  have hvF : vF ≠ 0 := fun h0 ↦ hv (funext fun i ↦
    ιKF.injective ((congrFun h0 i).trans (map_zero ιKF).symm))
  have hsep : ∃ Q ∈ orbitIdeal ρ vF, MvPolynomial.eval 0 Q ≠ 0 := by
    by_contra hall; push Not at hall
    obtain ⟨h, μ, hμ⟩ := exists_destabilizing_onePS_of_zero_in_closure ρ vF hvF hall
    obtain ⟨i, hi_ne, hi_le⟩ := hss h μ
    exact not_lt_of_ge hi_le (hμ i hi_ne)
  obtain ⟨PF, hPF0, hPFv, hPFinv⟩ := exists_invariant_poly_of_zero_not_in_closure ρ vF hsep
  -- Decompose `PF` over a `ℚ`-basis of the span of its coefficients.
  let Wℚ : Submodule ℚ F := Submodule.span ℚ ((PF.support.image PF.coeff : Finset F) : Set F)
  have hWℚ_fd : FiniteDimensional ℚ Wℚ :=
    FiniteDimensional.span_of_finite ℚ (Finset.finite_toSet _)
  let r := Module.finrank ℚ Wℚ
  let b : Module.Basis (Fin r) ℚ Wℚ :=
    @Module.finBasis ℚ Wℚ _ _ _ (Module.Free.of_divisionRing ℚ Wℚ) _ hWℚ_fd
  let α : Fin r → F := fun t ↦ (b t).1
  have hα_ind : LinearIndependent ℚ α :=
    b.linearIndependent.map' Wℚ.subtype (Submodule.ker_subtype Wℚ)
  have hcoeff_mem : ∀ s ∈ PF.support, PF.coeff s ∈ Wℚ := fun s hs ↦
    Submodule.subset_span (Finset.mem_image_of_mem PF.coeff hs)
  let Pℚ : Fin r → MvPolynomial (Fin M) ℚ := fun t ↦
    ∑ s ∈ PF.support,
      MvPolynomial.monomial s
        (if hs : s ∈ PF.support then b.repr ⟨PF.coeff s, hcoeff_mem s hs⟩ t else 0)
  have hPF_decomp : PF = ∑ t : Fin r, MvPolynomial.C (α t) *
      MvPolynomial.map (algebraMap ℚ F) (Pℚ t) := by
    apply MvPolynomial.ext; intro s
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]
    by_cases hs : s ∈ PF.support
    · have hrepr := congrArg Wℚ.subtype (b.sum_repr ⟨PF.coeff s, hcoeff_mem s hs⟩)
      simp only [map_sum, map_smul, Submodule.coe_subtype, Algebra.smul_def] at hrepr
      rw [← hrepr]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hcs : (Pℚ t).coeff s = b.repr ⟨PF.coeff s, hcoeff_mem s hs⟩ t := by
        simp only [Pℚ, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        rw [Finset.sum_eq_single s]
        · simp [hs]
        · intro s' _ hne; simp [hne]
        · intro h; exact absurd hs h
      rw [hcs, mul_comm]
    · have h0 : PF.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hs
      rw [h0]; symm
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hcs : (Pℚ t).coeff s = 0 := by
        simp only [Pℚ, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        refine Finset.sum_eq_zero fun s' hs' ↦ ?_
        have hne : s' ≠ s := fun h ↦ hs (h ▸ hs')
        simp [hne]
      rw [hcs, map_zero, mul_zero]
  -- `eval 0 (Pℚ t) = 0` for all `t`.
  have hPℚ0 : ∀ t : Fin r, MvPolynomial.eval 0 (Pℚ t) = 0 := by
    have hsum : ∑ t : Fin r, (MvPolynomial.eval 0 (Pℚ t)) • α t = 0 := by
      have h1 := congrArg (MvPolynomial.eval (0 : Fin M → F)) hPF_decomp
      rw [hPF0, map_sum] at h1
      rw [h1]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hr : (MvPolynomial.eval (0 : Fin M → F)).comp (MvPolynomial.map (algebraMap ℚ F)) =
          (algebraMap ℚ F).comp (MvPolynomial.eval (0 : Fin M → ℚ)) :=
        MvPolynomial.ringHom_ext (fun q ↦ by simp) (fun i ↦ by simp)
      have hev0 : MvPolynomial.eval (0 : Fin M → F) (MvPolynomial.map (algebraMap ℚ F) (Pℚ t)) =
          algebraMap ℚ F (MvPolynomial.eval 0 (Pℚ t)) := RingHom.congr_fun hr (Pℚ t)
      rw [map_mul, MvPolynomial.eval_C, hev0, Algebra.smul_def, mul_comm]
    exact fun t ↦ Fintype.linearIndependent_iff.mp hα_ind _ hsum t
  -- Every `Pℚ t` is `H(ℚ)`-invariant, hence `H(K)`-invariant via `exists_clearDetDenom`.
  have hPℚ_inv_ℚ : ∀ t : Fin r, ∀ (g : ∀ k, GL (Fin (d k)) ℚ) (w : Fin M → ℚ),
      MvPolynomial.eval
          (fun i ↦ ∑ j, MvPolynomial.aeval (blockGroupEval g) (ρ.poly i j) * w j) (Pℚ t) =
        MvPolynomial.eval w (Pℚ t) := by
    intro t g w
    let ιℚF : ℚ →+* F := algebraMap ℚ F
    let gF : ∀ k, GL (Fin (d k)) F := fun k ↦ Matrix.GeneralLinearGroup.map ιℚF (g k)
    let wF : Fin M → F := ιℚF ∘ w
    have hgv : ρ.eval gF *ᵥ wF =
        ιℚF ∘ (fun i ↦ ∑ j, MvPolynomial.aeval (blockGroupEval g) (ρ.poly i j) * w j) := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply, map_sum, map_mul, wF, gF,
        BlockLinearRep.eval_apply]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * ιℚF (w j)) ?_
      have hr : ιℚF.comp (MvPolynomial.aeval (R := ℤ) (blockGroupEval g)).toRingHom =
          (MvPolynomial.aeval (R := ℤ) (blockGroupEval gF)).toRingHom :=
        MvPolynomial.ringHom_ext (fun n ↦ by simp) (fun v ↦ by
          simpa using congrFun (map_blockGroupEval ιℚF g) v)
      exact (RingHom.congr_fun hr (ρ.poly i j)).symm
    have hsum : ∑ s : Fin r,
        (MvPolynomial.eval
            (fun i ↦ ∑ j, MvPolynomial.aeval (blockGroupEval g) (ρ.poly i j) * w j) (Pℚ s) -
          MvPolynomial.eval w (Pℚ s)) • α s = 0 := by
      have h1 : MvPolynomial.eval (ρ.eval gF *ᵥ wF) PF - MvPolynomial.eval wF PF = 0 :=
        sub_eq_zero.mpr (by simpa [MvPolynomial.aeval_eq_eval] using hPFinv gF wF)
      rw [← h1, hPF_decomp, map_sum, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hev_map : ∀ u : Fin M → ℚ,
          MvPolynomial.eval (ιℚF ∘ u) (MvPolynomial.map ιℚF (Pℚ s)) =
          ιℚF (MvPolynomial.eval u (Pℚ s)) := fun u ↦ by
        have hr : (MvPolynomial.eval (ιℚF ∘ u)).comp (MvPolynomial.map ιℚF) =
            ιℚF.comp (MvPolynomial.eval u) :=
          MvPolynomial.ringHom_ext (fun q ↦ by simp) (fun i ↦ by simp)
        exact RingHom.congr_fun hr (Pℚ s)
      rw [hgv, map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_C, hev_map, hev_map,
        ← mul_sub, ← map_sub, Algebra.smul_def, mul_comm]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hα_ind _ hsum t)
  have hPℚ_inv_K : ∀ t : Fin r, ∀ (g : ∀ k, GL (Fin (d k)) K) (w : Fin M → K),
      MvPolynomial.aeval (ρ.eval g *ᵥ w) (Pℚ t) = MvPolynomial.aeval w (Pℚ t) := by
    intro t g w
    let qDiff : MvPolynomial (BlockGroupVar d ⊕ Fin M) ℚ :=
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun i ↦ ∑ j : Fin M,
          (MvPolynomial.map (Int.castRingHom ℚ) (ρ.poly i j)).rename Sum.inl *
            MvPolynomial.X (Sum.inr j)) (Pℚ t) - (Pℚ t).rename Sum.inr
    obtain ⟨D, num, hnum⟩ := exists_clearDetDenom.{0, 0, u} qDiff
    have hprod0 : blockDetAllPoly ℚ d (Fin M) * num = 0 := by
      apply MvPolynomial.funext; intro x; rw [map_zero, map_mul]
      by_cases hdetx : MvPolynomial.eval x (blockDetAllPoly ℚ d (Fin M)) = 0
      · rw [hdetx, zero_mul]
      · have hdetk : ∀ k : Fin m,
            (Matrix.of fun p q : Fin (d k) ↦ x (Sum.inl ⟨k, p, q⟩)).det ≠ 0 := by
          intro k hk; apply hdetx; rw [blockDetAllPoly_def, map_prod]
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          rw [blockDetPoly_def, RingHom.map_det]
          have hmat : (MvPolynomial.eval x).mapMatrix (Matrix.of fun p q : Fin (d k) ↦
              MvPolynomial.X (Sum.inl ⟨k, p, q⟩ : BlockEntryVar d ⊕ Fin M)) =
              Matrix.of fun p q ↦ x (Sum.inl ⟨k, p, q⟩) := by ext p q; simp
          rw [hmat]; exact hk
        let gℚ : ∀ k, GL (Fin (d k)) ℚ := fun k ↦
          Matrix.GeneralLinearGroup.mkOfDetNeZero
            (Matrix.of fun p q ↦ x (Sum.inl ⟨k, p, q⟩)) (hdetk k)
        let wℚ : Fin M → ℚ := fun i ↦ x (Sum.inr i)
        have hx_eq : x = Sum.elim (fun s : BlockEntryVar d ↦ (gℚ s.1).val s.2.1 s.2.2) wℚ :=
          funext fun y ↦ by cases y with | inl s => rfl | inr i => rfl
        let ιU : ℚ →+* ULift.{u} ℚ := ULift.ringEquiv.symm.toRingHom
        let gU : ∀ k, GL (Fin (d k)) (ULift.{u} ℚ) :=
          fun k ↦ Matrix.GeneralLinearGroup.map ιU (gℚ k)
        let wU : Fin M → ULift.{u} ℚ := ιU ∘ wℚ
        have hcomp_num : ULift.ringEquiv.toRingHom.comp
            (MvPolynomial.eval₂Hom ιU
              (Sum.elim (fun s : BlockEntryVar d ↦ (gU s.1).val s.2.1 s.2.2) wU)) =
            MvPolynomial.eval x :=
          MvPolynomial.ringHom_ext (fun q ↦ by simp [ιU]) (fun y ↦ by
            cases y with
            | inl s => simp [hx_eq, gU, ιU]
            | inr i => simp [hx_eq, wU, ιU])
        have hcomp_q : ULift.ringEquiv.toRingHom.comp
            (MvPolynomial.eval₂Hom ιU (Sum.elim (blockGroupEval gU) wU)) =
            MvPolynomial.eval₂Hom (RingHom.id ℚ) (Sum.elim (blockGroupEval gℚ) wℚ) :=
          MvPolynomial.ringHom_ext (fun q ↦ by simp [ιU]) (fun y ↦ by
            cases y with
            | inl v =>
              have hv := congrFun (map_blockGroupEval ιU gℚ) v
              simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', Sum.elim_inl]
              change ULift.down (blockGroupEval gU v) = blockGroupEval gℚ v
              rw [show blockGroupEval gU v = ιU (blockGroupEval gℚ v) from hv.symm]; rfl
            | inr i => simp [wU, ιU])
        have h2 := eval_qDiff ρ (Pℚ t) gℚ wℚ
        have hq0 : MvPolynomial.eval₂Hom (RingHom.id ℚ) (Sum.elim (blockGroupEval gℚ) wℚ) qDiff =
            0 := by
          simpa [qDiff, hPℚ_inv_ℚ t gℚ wℚ] using h2
        have hnum_x : MvPolynomial.eval x num = 0 := by
          rw [← RingHom.congr_fun hcomp_num num, RingHom.comp_apply]
          change ULift.ringEquiv (MvPolynomial.eval₂Hom ιU _ num) = 0
          rw [hnum ιU gU wU, map_mul]
          have hqU : ULift.ringEquiv
              (MvPolynomial.eval₂Hom ιU (Sum.elim (blockGroupEval gU) wU) qDiff) = 0 :=
            (RingHom.congr_fun hcomp_q qDiff).trans hq0
          rw [hqU, mul_zero]
        rw [hnum_x, mul_zero]
    have hnum0 : num = 0 :=
      (mul_eq_zero.mp hprod0).resolve_left (blockDetAllPoly_ne_zero d (Fin M))
    have hK := hnum (algebraMap ℚ K) g w
    rw [hnum0, map_zero, eval_qDiff ρ (Pℚ t) g w] at hK
    have hdetK : (∏ k : Fin m, (g k).val.det) ^ D ≠ 0 := pow_ne_zero _
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ Matrix.GeneralLinearGroup.det_ne_zero (g k))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hK.symm).resolve_left hdetK)
  -- Pick `t₀` with `aeval v (Pℚ t₀) ≠ 0`.
  have hex_t₀ : ∃ t₀ : Fin r, MvPolynomial.aeval v (Pℚ t₀) ≠ 0 := by
    by_contra hall; push Not at hall
    apply hPFv
    rw [hPF_decomp, map_sum]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [map_mul, MvPolynomial.aeval_C]
    have hmap_v : MvPolynomial.aeval vF (MvPolynomial.map (algebraMap ℚ F) (Pℚ t)) =
        ιKF (MvPolynomial.aeval v (Pℚ t)) := by
      have hr : (MvPolynomial.aeval vF).toRingHom.comp (MvPolynomial.map (algebraMap ℚ F)) =
          ιKF.comp (MvPolynomial.aeval v).toRingHom :=
        MvPolynomial.ringHom_ext (fun q ↦ by simp [ιKF, IsScalarTower.algebraMap_apply ℚ K F])
          (fun i ↦ by simp [vF])
      exact RingHom.congr_fun hr (Pℚ t)
    rw [hmap_v, hall t, map_zero, mul_zero]
  obtain ⟨t₀, ht₀⟩ := hex_t₀
  -- Clear denominators from `Pℚ t₀` to `ℤ`.
  let q := Pℚ t₀
  let D : ℕ := ∏ s ∈ q.support, (q.coeff s).den
  have hD_pos : 0 < D := Finset.prod_pos fun s _ ↦ (q.coeff s).pos
  let P : MvPolynomial (Fin M) ℤ :=
    ∑ s ∈ q.support, MvPolynomial.monomial s ((q.coeff s).num * ((D / (q.coeff s).den : ℕ) : ℤ))
  have hP_cast : MvPolynomial.map (Int.castRingHom ℚ) P = (D : ℚ) • q := by
    apply MvPolynomial.ext; intro s
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_smul, smul_eq_mul]
    simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hs : s ∈ q.support
    · rw [Finset.sum_eq_single s]
      · simp only [↓reduceIte, Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
        have hdvd : (q.coeff s).den ∣ D := Finset.dvd_prod_of_mem (fun u ↦ (q.coeff u).den) hs
        have hden_pos : (0 : ℚ) < ((q.coeff s).den : ℚ) := Nat.cast_pos.mpr (q.coeff s).pos
        have hD_eq : ((D / (q.coeff s).den : ℕ) : ℚ) * ((q.coeff s).den : ℚ) = (D : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hdvd
        conv_rhs => rw [← Rat.num_div_den (q.coeff s)]
        field_simp [hden_pos.ne']
        calc ((q.coeff s).num : ℚ) * ((D / (q.coeff s).den : ℕ) : ℚ) * ((q.coeff s).den : ℚ)
            = ((q.coeff s).num : ℚ) *
                (((D / (q.coeff s).den : ℕ) : ℚ) * ((q.coeff s).den : ℚ)) := by ring
          _ = ((q.coeff s).num : ℚ) * (D : ℚ) := by rw [hD_eq]
      · intro s' _ hne; simp [hne]
      · intro h; exact absurd hs h
    · have h0 : q.coeff s = 0 := MvPolynomial.notMem_support_iff.mp hs
      rw [h0, mul_zero]
      have hsum0 : ∑ x ∈ q.support,
          (if x = s then (q.coeff x).num * ((D / (q.coeff x).den : ℕ) : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hne : x ≠ s := fun h ↦ hs (h ▸ hx)
          simp [hne]
      rw [hsum0, map_zero]
  have haeval_P : ∀ w : Fin M → K, MvPolynomial.aeval w P = (D : K) * MvPolynomial.aeval w q := by
    intro w
    have hr : (MvPolynomial.aeval w).toRingHom.comp (MvPolynomial.map (Int.castRingHom ℚ)) =
        (MvPolynomial.aeval (R := ℤ) w).toRingHom :=
      MvPolynomial.ringHom_ext (fun n ↦ by simp) (fun i ↦ by simp)
    have h1 := RingHom.congr_fun hr P
    rw [RingHom.comp_apply, hP_cast] at h1
    simpa [Algebra.smul_def] using h1.symm
  refine ⟨P, ?_, ?_, ?_⟩
  · have hq0 : ((MvPolynomial.eval 0 P : ℤ) : ℚ) = 0 := by
      have hr : (MvPolynomial.eval (0 : Fin M → ℚ)).comp (MvPolynomial.map (Int.castRingHom ℚ)) =
          (Int.castRingHom ℚ).comp (MvPolynomial.eval (0 : Fin M → ℤ)) :=
        MvPolynomial.ringHom_ext (fun n ↦ by simp) (fun i ↦ by simp)
      have h1 := RingHom.congr_fun hr P
      rw [RingHom.comp_apply, RingHom.comp_apply, hP_cast, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.eval_C, hPℚ0 t₀, mul_zero] at h1
      exact h1.symm
    exact Int.cast_injective hq0
  · rw [haeval_P v]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hD_pos.ne') ht₀
  · intro g w
    rw [haeval_P, haeval_P, hPℚ_inv_K t₀ g w]

end TauCeti.AlgebraicGeometry.KempfFlag
