module

public import PaperLib.RingTheory.GradedResolution.CastelnuovoMumfordReg.Basic
public import PaperLib.RingTheory.GradedResolution.CastelnuovoMumfordReg.Hyperplane
public import PaperLib.RingTheory.GradedResolution.CastelnuovoMumfordReg.Syzygy
public import PaperLib.RingTheory.Ideal.Colon
public import PaperLib.RingTheory.Ideal.RegularityGenerators
public import PaperLib.RingTheory.Ideal.WaldschmidtConstant
public import Mathlib.RingTheory.MvPolynomial.Ideal

import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.EquivFin
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Castelnuovo–Mumford Regularity of Products and Powers in Dimension at Most One

For a standard `ℤ`-graded polynomial ring `R = MvPolynomial (Fin n) K` over a field `K` with
irrelevant maximal ideal `𝔪 = MvPolynomial.idealOfVars (Fin n) K`, this module proves the
Chandler and Conca–Herzog linear regularity bounds for products and ordinary powers of homogeneous
ideals whose quotient has Krull dimension at most one:

1. **Saturation comparison from regularity**: for a proper nonzero homogeneous ideal `I` of `R`
   with `Ideal.castelnuovoMumfordReg I hI ≤ v` (`v : ℕ`), the irrelevant-ideal saturation
   `I.idealSaturation 𝔪` coincides with `I` in all degrees `p ≥ v`
   (`Ideal.mem_of_mem_idealSaturation_of_castelnuovoMumfordReg_le`).
2. **Chandler and Conca–Herzog product and power regularity bounds**: if `I` and `M` are
   homogeneous ideals with `reg I ≤ v` and `reg M ≤ u` (`v, u : ℕ`) and there exists a degree-`1`
   linear form `ℓ` such that `R ⧸ (I + ⟨ℓ⟩)` (`TauCeti.quotByElemObj (Ideal.quotientObj I hI) ℓ hℓ`)
   is finite-dimensional over `K`, then `reg (I * M) ≤ v + u`
   (`Ideal.castelnuovoMumfordReg_mul_le_of_exists_quotByElem_finite`), and consequently
   `reg (J ^ r) ≤ r * w` for every `r ≥ 1` whenever `reg J ≤ w` and `R ⧸ (J + ⟨ℓ⟩)` is
   finite-dimensional over `K` (`Ideal.castelnuovoMumfordReg_pow_le_of_exists_quasiRegular`),
   and over an infinite field `K` this applies to every homogeneous ideal `J` containing a symbolic
   power `I(X)^{(c)}` (`c ≥ 1`) of a finite set `X` of projective points
   (`Ideal.castelnuovoMumfordReg_pow_le_of_projPointsIdeal_le`).

## Main declarations

* `Ideal.isHomogeneous_pow_mvPolynomialIntegerGrade`: powers of `ℤ`-homogeneous ideals in
  `MvPolynomial (Fin n) K` are homogeneous.
* `Ideal.mem_of_mem_idealSaturation_of_castelnuovoMumfordReg_le`: equality of `I.idealSaturation 𝔪`
  and `I` in degrees `≥ reg I`.
* `Ideal.castelnuovoMumfordReg_mul_le_of_exists_quotByElem_finite`: Chandler and Conca–Herzog
  product regularity bound `reg (I * M) ≤ v + u` when `dim (R ⧸ I) ≤ 1`.
* `Ideal.castelnuovoMumfordReg_pow_le_of_exists_quasiRegular`: Conca–Herzog power regularity bound
  `reg (J ^ r) ≤ r * w` for `r ≥ 1`.
* `Ideal.idealOfVars_le_projPointIdeal_sup_span`: `𝔪 ≤ I(P) + ⟨ℓ⟩` for a linear form `ℓ`
  nonvanishing at `P`.
* `Ideal.castelnuovoMumfordReg_pow_le_of_projPointsIdeal_le`: specialization of
  `reg (J ^ r) ≤ r * w` over an infinite field to ideals containing a symbolic power of a finite
  set of projective points.
-/

public section

namespace Ideal

open TauCeti CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open scoped DirectSum BigOperators

universe u

section ConcaHerzogPowers

variable {K : Type u} [Field K]

attribute [local instance] TauCeti.mvPolynomialIntegerGradedAlgebra

private theorem decompose_homogeneousSubmodule_eq' {n : ℕ}
    [GradedRing (MvPolynomial.homogeneousSubmodule (Fin n) K)]
    (f : MvPolynomial (Fin n) K) (d : ℕ) :
    (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin n) K) f d :
        MvPolynomial (Fin n) K) =
      MvPolynomial.homogeneousComponent d f := by
  have hmem (k : ℕ) :
      MvPolynomial.homogeneousComponent k f ∈ MvPolynomial.homogeneousSubmodule (Fin n) K k :=
    (MvPolynomial.mem_homogeneousSubmodule k _).mpr
      (MvPolynomial.homogeneousComponent_isHomogeneous k f)
  have hsum : f = ∑ i ∈ Finset.range (f.totalDegree + 1),
      MvPolynomial.homogeneousComponent i f := (MvPolynomial.sum_homogeneousComponent f).symm
  have hdec : DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin n) K) f =
      ∑ i ∈ Finset.range (f.totalDegree + 1),
        DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin n) K)
          (MvPolynomial.homogeneousComponent i f) := by
    conv_lhs => rw [hsum]
    exact map_sum (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule (Fin n) K)) _ _
  have hterm (k : ℕ) :
      (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin n) K)
        (MvPolynomial.homogeneousComponent k f) d : MvPolynomial (Fin n) K) =
      if k = d then MvPolynomial.homogeneousComponent d f else 0 := by
    by_cases hkd : k = d
    · subst hkd
      simp [DirectSum.decompose_of_mem_same (MvPolynomial.homogeneousSubmodule (Fin n) K) (hmem k)]
    · simp [hkd, @DirectSum.decompose_of_mem_ne _ _ _ _ _ _ _ _ _
        (MvPolynomial.homogeneousComponent k f) k d (hmem k) hkd]
  calc
    (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin n) K) f d :
        MvPolynomial (Fin n) K)
      = ∑ i ∈ Finset.range (f.totalDegree + 1),
          (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin n) K)
            (MvPolynomial.homogeneousComponent i f) d : MvPolynomial (Fin n) K) := by
        rw [hdec, DirectSum.sum_apply, Submodule.coe_sum]
    _ = ∑ i ∈ Finset.range (f.totalDegree + 1),
          if i = d then MvPolynomial.homogeneousComponent d f else 0 :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = MvPolynomial.homogeneousComponent d f := by
        by_cases hd : d ∈ Finset.range (f.totalDegree + 1)
        · simp [hd]
        · rw [Finset.sum_eq_zero fun i hi ↦
            ite_eq_right (by rw [Finset.mem_range] at hi hd; omega)]
          exact (MvPolynomial.homogeneousComponent_eq_zero d f
            (by rw [Finset.mem_range] at hd; omega)).symm


private theorem isHomogeneous_mul_integerGrade {n : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n)) :
    (I * J).IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n) :=
  Ideal.IsHomogeneous.mul hI hJ

/-- Every natural-number power `J ^ r` of a `ℤ`-homogeneous ideal `J` of `MvPolynomial (Fin n) K`
is homogeneous. -/
theorem isHomogeneous_pow_mvPolynomialIntegerGrade {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) K)}
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n)) (r : ℕ) :
    (J ^ r).IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n) := by
  induction r with
  | zero => rw [pow_zero, Ideal.one_eq_top]; exact fun _ _ _ ↦ Submodule.mem_top
  | succ k ih => rw [pow_succ]; exact isHomogeneous_mul_integerGrade ih hJ

private theorem isHomogeneous_sup_integerGrade {n : ℕ}
    {I J : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n))
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n)) :
    (I ⊔ J).IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n) :=
  Ideal.IsHomogeneous.sup hI hJ

private theorem isHomogeneous_span_singleton_integerGrade {n : ℕ}
    {ℓ : MvPolynomial (Fin n) K} {q : ℤ}
    (hℓ : ℓ ∈ TauCeti.mvPolynomialIntegerGrade K n q) :
    (Ideal.span {ℓ}).IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n) :=
  Ideal.homogeneous_span (TauCeti.mvPolynomialIntegerGrade K n) {ℓ} fun _ hx ↦
    ⟨q, (Set.mem_singleton_iff.mp hx) ▸ hℓ⟩

private theorem castelnuovoMumfordReg_submodule_le_of_finite {n : ℕ}
    (M : GradedModuleCat.{u} (TauCeti.mvPolynomialIntegerGrade K n))
    [Module.Finite (MvPolynomial (Fin n) K) M]
    (U : Submodule (MvPolynomial (Fin n) K) M)
    (hU : DirectSum.SetLike.IsHomogeneous M.grading.piece U) :
    let U_obj : GradedModuleCat.{u} (TauCeti.mvPolynomialIntegerGrade K n) :=
      { carrier := U
        grading := M.grading.submodule U hU
        gradedSMul := ⟨fun {_ _} _ _ ha hx ↦ (InternalGrading.mem_submodule_piece ..).mpr
          (SetLike.GradedSMul.smul_mem ha ((InternalGrading.mem_submodule_piece ..).mp hx))⟩ }
    Module.Finite K U_obj →
      TauCeti.castelnuovoMumfordReg U_obj ≤ TauCeti.castelnuovoMumfordReg M := by
  classical
  intro U_obj hUfin
  let R := MvPolynomial (Fin n) K
  rw [TauCeti.castelnuovoMumfordReg_eq_maxDeg_of_finite U_obj]
  by_cases hne : U_obj.grading.finite_piece_ne_bot.toFinset.Nonempty
  · obtain ⟨d₀, hd₀_mem, hd₀_max⟩ :=
      Finset.exists_mem_eq_sup _ hne (fun p : ℤ ↦ (p : WithBot ℤ))
    rw [hd₀_max]
    have htop (q : ℤ) (hq : q > d₀) : U_obj.grading.piece q = ⊥ := by_contra fun hqne ↦
      not_lt_of_ge (WithBot.coe_le_coe.mp (hd₀_max ▸ Finset.le_sup
        (f := fun p : ℤ ↦ (p : WithBot ℤ))
        (U_obj.grading.finite_piece_ne_bot.mem_toFinset.mpr hqne))) hq
    have hnsU := TauCeti.not_subsingleton_gradedExt_top_of_finite U_obj
      (U_obj.grading.finite_piece_ne_bot.mem_toFinset.mp hd₀_mem) htop
    let Q_obj : GradedModuleCat.{u} (TauCeti.mvPolynomialIntegerGrade K n) :=
      { carrier := M ⧸ U
        grading := M.grading.quotient U hU
        gradedSMul := ⟨fun {_ _} a y ha hy ↦ by
          rw [InternalGrading.mem_quotient_piece_iff] at hy ⊢
          obtain ⟨x, hx, rfl⟩ := hy
          exact ⟨a • x, SetLike.GradedSMul.smul_mem ha hx, rfl⟩⟩ }
    have : Module.Finite R Q_obj :=
      Module.Finite.of_surjective (Submodule.mkQ U) (Submodule.mkQ_surjective U)
    obtain ⟨b, hb⟩ := TauCeti.exists_boundedBelow_of_finite Q_obj
    have hsubQ := TauCeti.subsingleton_gradedExt_of_gt Q_obj b hb (n + 1)
      (Nat.lt_succ_self n) (d₀ + n)
    let S : ShortComplex (GradedModuleCat.{u} (TauCeti.mvPolynomialIntegerGrade K n)) :=
      ShortComplex.mk
        (GradedModuleCat.ofHom (M := U_obj) (N := M) U.subtype
          (TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
            rw [add_zero]; exact (InternalGrading.mem_submodule_piece ..).mp hx))
        (GradedModuleCat.ofHom (M := M) (N := Q_obj) (Submodule.mkQ U)
          (TauCeti.LinearMap.isHomogeneous_def.mpr fun _ x hx ↦ by
            rw [add_zero, InternalGrading.mem_quotient_piece_iff]; exact ⟨x, hx, rfl⟩))
        (GradedModuleCat.hom_ext (LinearMap.ext fun x ↦
          (Submodule.Quotient.mk_eq_zero _).mpr x.2))
    have hS : S.ShortExact :=
      { exact := GradedModuleCat.exact_iff.mpr (LinearMap.exact_subtype_mkQ U)
        mono_f := (GradedModuleCat.mono_iff_injective _).mpr Subtype.val_injective
        epi_g := (GradedModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective U) }
    let Y := ((GradedModuleCat.shift (TauCeti.mvPolynomialIntegerGrade K n)) ^ (d₀ + n)).functor.obj
      (TauCeti.mvPolynomialResidueObj K n)
    have hnsM : ¬ Subsingleton (GradedExt.{u}
        (GradedModuleCat.shift (TauCeti.mvPolynomialIntegerGrade K n))
        M (TauCeti.mvPolynomialResidueObj K n) n (d₀ + n)) := fun hsubM ↦ hnsU <|
      subsingleton_of_forall_eq 0 fun x₁ ↦ by
        obtain ⟨x₂, rfl⟩ := Ext.contravariant_sequence_exact₁ hS Y x₁
          (add_comm 1 n) (hsubQ.elim _ 0)
        rw [hsubM.elim x₂ 0, Ext.comp_zero]
    simpa [add_sub_cancel_right] using TauCeti.le_castelnuovoMumfordReg_of_not_subsingleton hnsM
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sup_empty]; exact bot_le

private theorem finite_of_piece_eq_bot_ge {n : ℕ}
    (M : GradedModuleCat.{u} (TauCeti.mvPolynomialIntegerGrade K n))
    [Module.Finite (MvPolynomial (Fin n) K) M]
    {B : ℤ} (htop : ∀ p : ℤ, B ≤ p → M.grading.piece p = ⊥) :
    Module.Finite K M := by
  classical
  obtain ⟨b, hb⟩ := TauCeti.exists_boundedBelow_of_finite M
  have hfin : {p : ℤ | M.grading.piece p ≠ ⊥}.Finite :=
    (Set.finite_Ico b B).subset fun p hp ↦
      ⟨by_contra fun hlt ↦ hp (hb p (lt_of_not_ge hlt)),
       by_contra fun hge ↦ hp (htop p (le_of_not_gt hge))⟩
  obtain ⟨I, hIfin, d, f, hf⟩ := GradedModuleCat.exists_finite_free_surjection M
  let : Fintype I := Fintype.ofFinite I
  let F := GradedModuleCat.free (TauCeti.mvPolynomialIntegerGrade K n) d
  have hpiece_fin (p : ℤ) : Module.Finite K (M.grading.piece p) := by
    let e : F.grading.piece p ≃ₗ[K] ∀ i : I, TauCeti.mvPolynomialIntegerGrade K n (p - d i) :=
      { toFun := fun x i ↦ ⟨x.1 i, (GradedModuleCat.mem_free_piece_iff _ _ p x.1).mp x.2 i⟩
        invFun := fun g ↦
          ⟨∑ i : I, DirectSum.of (fun _ : I ↦ MvPolynomial (Fin n) K) i (g i).1,
            (GradedModuleCat.mem_free_piece_iff _ _ p _).mpr fun i ↦ by
              rw [DirectSum.sum_apply, Finset.sum_eq_single i
                (fun j _ hji ↦ DirectSum.of_eq_of_ne (β := fun _ : I ↦ _) j i _ (Ne.symm hji))
                (fun hi ↦ absurd (Finset.mem_univ i) hi), DirectSum.of_eq_same]
              exact (g i).2⟩
        left_inv := fun x ↦ Subtype.ext (DFinsupp.ext fun i ↦ by
          rw [DirectSum.sum_apply, Finset.sum_eq_single i
            (fun j _ hji ↦ DirectSum.of_eq_of_ne (β := fun _ : I ↦ _) j i _ (Ne.symm hji))
            (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp)
        right_inv := fun g ↦ funext fun i ↦ Subtype.ext (by
          change (∑ j : I, DirectSum.of (fun _ : I ↦ MvPolynomial (Fin n) K) j (g j).1) i = (g i).1
          rw [DirectSum.sum_apply, Finset.sum_eq_single i
            (fun j _ hji ↦ DirectSum.of_eq_of_ne (β := fun _ : I ↦ _) j i _ (Ne.symm hji))
            (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hfin_i (i : I) : Module.Finite K (TauCeti.mvPolynomialIntegerGrade K n (p - d i)) := by
      rcases lt_or_ge (p - d i) 0 with hlt | hge
      · rw [TauCeti.mvPolynomialIntegerGrade_of_neg K n hlt]; infer_instance
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hge
        rw [hm, TauCeti.mvPolynomialIntegerGrade_natCast]
        exact Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin n) K m)
    have : Module.Finite K (F.grading.piece p) := Module.Finite.equiv e.symm
    let fp : F.grading.piece p →ₗ[K] M.grading.piece p :=
      (f.hom.restrictScalars K).restrict fun _ hx ↦ GradedModuleCat.map_mem f hx
    refine Module.Finite.of_surjective fp fun ⟨y, hy⟩ ↦ ?_
    obtain ⟨x, hx⟩ := hf y
    refine ⟨DirectSum.decompose F.grading.piece x p, Subtype.ext ?_⟩
    have hdec := f.isHomogeneous.map_decompose p x
    rw [add_zero, hx, DirectSum.decompose_of_mem_same M.grading.piece hy] at hdec
    exact hdec
  let S := hfin.toFinset
  have (p : S) : Module.Finite K (M.grading.piece p.1) := hpiece_fin p.1
  let ψ : (∀ p : S, M.grading.piece p.1) →ₗ[K] M :=
    { toFun := fun g ↦ ∑ p : S, (g p : M)
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum] }
  refine Module.Finite.of_surjective ψ fun x ↦ ⟨fun p ↦ DirectSum.decompose M.grading.piece x p.1,
    ?_⟩
  change ∑ p : S, (DirectSum.decompose M.grading.piece x p.1 : M) = x
  rw [Finset.sum_coe_sort S (fun q ↦ (DirectSum.decompose M.grading.piece x q : M))]
  conv_rhs => rw [← DirectSum.sum_support_decompose M.grading.piece x]
  symm
  refine Finset.sum_subset (fun q hq ↦ hfin.mem_toFinset.mpr fun hbot ↦ ?_)
    (fun q _ hq ↦ by rw [DFinsupp.notMem_support_iff.mp hq]; rfl)
  exact DFinsupp.mem_support_iff.mp hq (Subtype.ext
    ((Submodule.eq_bot_iff _).mp hbot _ (DirectSum.decompose M.grading.piece x q).2))

private theorem finite_of_ann_pow_idealOfVars {n S : ℕ}
    (M : GradedModuleCat.{u} (TauCeti.mvPolynomialIntegerGrade K n))
    [Module.Finite (MvPolynomial (Fin n) K) M]
    (hann : ∀ m ∈ MvPolynomial.idealOfVars (Fin n) K ^ S, ∀ x : M, m • x = 0) :
    Module.Finite K M := by
  classical
  obtain ⟨I, hIfin, d, f, hf⟩ := GradedModuleCat.exists_finite_free_surjection M
  let : Fintype I := Fintype.ofFinite I
  let F := GradedModuleCat.free (TauCeti.mvPolynomialIntegerGrade K n) d
  let D : ℤ := (Finset.univ.sup fun i : I ↦ (max (d i) 0).toNat) + (S : ℤ)
  refine finite_of_piece_eq_bot_ge M (B := D) fun p hp ↦ (Submodule.eq_bot_iff _).mpr fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := hf y
  have hdec := f.isHomogeneous.map_decompose p x
  rw [add_zero, DirectSum.decompose_of_mem_same M.grading.piece hy] at hdec
  rw [← hdec]
  let xp : F := (DirectSum.decompose F.grading.piece x p : F)
  have hxp_mem : xp ∈ F.grading.piece p := (DirectSum.decompose F.grading.piece x p).2
  change f.hom xp = 0
  rw [← DirectSum.sum_support_of xp, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hxi := (GradedModuleCat.mem_free_piece_iff _ _ p xp).mp hxp_mem i
  have hdi_le : d i ≤ (Finset.univ.sup fun j : I ↦ (max (d j) 0).toNat : ℕ) := by
    have h1 := Finset.le_sup (f := fun j : I ↦ (max (d j) 0).toNat) (Finset.mem_univ i); omega
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ p - d i)
  have hxi_hom : (xp i).IsHomogeneous q := by
    rwa [hq, TauCeti.mvPolynomialIntegerGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hxi
  have hxi_mS : xp i ∈ MvPolynomial.idealOfVars (Fin n) K ^ S :=
    (MvPolynomial.mem_pow_idealOfVars_iff S (xp i)).mpr fun α hα ↦ by
      have hdeg : α.degree = q := by
        rw [Finsupp.degree_eq_weight_one]; exact hxi_hom (MvPolynomial.mem_support_iff.mp hα)
      omega
  have hsmul : DirectSum.of (fun _ : I ↦ MvPolynomial (Fin n) K) i (xp i) =
      (xp i) • DirectSum.of (fun _ : I ↦ MvPolynomial (Fin n) K) i 1 := by
    rw [← DirectSum.of_smul, smul_eq_mul, mul_one]
  rw [hsmul, f.hom.map_smul]
  exact hann (xp i) hxi_mS _

private theorem castelnuovoMumfordReg_le_sub_one_of_piece_eq_bot {n : ℕ}
    (M : GradedModuleCat.{u} (TauCeti.mvPolynomialIntegerGrade K n))
    [Module.Finite K M] {B : ℤ} (htop : ∀ p : ℤ, B ≤ p → M.grading.piece p = ⊥) :
    TauCeti.castelnuovoMumfordReg M ≤ (((B - 1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
  rw [TauCeti.castelnuovoMumfordReg_eq_maxDeg_of_finite M, WithTop.coe_le_coe]
  refine Finset.sup_le fun d hd ↦ ?_
  have hd_ne : M.grading.piece d ≠ ⊥ := M.grading.finite_piece_ne_bot.mem_toFinset.mp hd
  have hlt : d < B := by_contra fun hge ↦ hd_ne (htop d (le_of_not_gt hge))
  rw [WithBot.coe_le_coe]; omega

private theorem idealOfVars_pow_le_of_quotient_piece_eq_bot {n D : ℕ}
    {L : Ideal (MvPolynomial (Fin n) K)}
    (hL : L.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n))
    (hbot : ∀ p : ℤ, (D : ℤ) ≤ p → (Ideal.quotientObj L hL).grading.piece p = ⊥) :
    MvPolynomial.idealOfVars (Fin n) K ^ D ≤ L := by
  intro f hf
  rw [← MvPolynomial.sum_homogeneousComponent f]
  refine Ideal.sum_mem L fun k _ ↦ ?_
  rcases lt_or_ge k D with hkD | hDk
  · have h0 : MvPolynomial.homogeneousComponent k f = 0 := by
      ext α; rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
      split_ifs with hdeg
      · exact (MvPolynomial.mem_pow_idealOfVars_iff' D f).mp hf α (by omega)
      · rfl
    rw [h0]; exact L.zero_mem
  · have hmem : MvPolynomial.homogeneousComponent k f ∈
        TauCeti.mvPolynomialIntegerGrade K n (k : ℤ) := by
      rw [TauCeti.mvPolynomialIntegerGrade_natCast, MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.homogeneousComponent_isHomogeneous k f
    have hq_mem : Ideal.Quotient.mk L (MvPolynomial.homogeneousComponent k f) ∈
        (Ideal.quotientObj L hL).grading.piece (k : ℤ) :=
      (Ideal.mem_quotientObj_piece_iff L hL).mpr ⟨_, hmem, rfl⟩
    rw [hbot (k : ℤ) (by exact_mod_cast hDk)] at hq_mem
    exact Ideal.Quotient.eq_zero_iff_mem.mp hq_mem

private theorem quotientObj_piece_eq_bot_of_idealOfVars_pow_le {n D : ℕ}
    {L : Ideal (MvPolynomial (Fin n) K)}
    (hL : L.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n))
    (hle : MvPolynomial.idealOfVars (Fin n) K ^ D ≤ L) :
    ∀ p : ℤ, (D : ℤ) ≤ p → (Ideal.quotientObj L hL).grading.piece p = ⊥ := by
  intro p hp
  rw [Submodule.eq_bot_iff]; intro y hy
  obtain ⟨a, ha, rfl⟩ := (Ideal.mem_quotientObj_piece_iff L hL).mp hy
  obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ p)
  have ha_hom : a.IsHomogeneous d := by
    rwa [TauCeti.mvPolynomialIntegerGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at ha
  have ha_mD : a ∈ MvPolynomial.idealOfVars (Fin n) K ^ D :=
    (MvPolynomial.mem_pow_idealOfVars_iff D a).mpr fun α hα ↦ by
      have hdeg : α.degree = d := by
        rw [Finsupp.degree_eq_weight_one]; exact ha_hom (MvPolynomial.mem_support_iff.mp hα)
      omega
  exact (Submodule.mem_bot K).mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha_mD))

private noncomputable def quotByElemIsoQuotientSup {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K))
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n))
    (ℓ : MvPolynomial (Fin n) K) (hℓ : ℓ ∈ TauCeti.mvPolynomialIntegerGrade K n 1) :
    let hJ := isHomogeneous_sup_integerGrade hI (isHomogeneous_span_singleton_integerGrade hℓ)
    TauCeti.quotByElemObj (Ideal.quotientObj I hI) ℓ hℓ ≅
      Ideal.quotientObj (I ⊔ Ideal.span {ℓ}) hJ := by
  intro hJ
  let R := MvPolynomial (Fin n) K
  let M := Ideal.quotientObj I hI
  let U : Submodule R M := LinearMap.range (LinearMap.lsmul R M ℓ)
  have hker_to : U ≤ LinearMap.ker (Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.span {ℓ})) := by
    rintro _ ⟨q, rfl⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    change Ideal.Quotient.mk (I ⊔ Ideal.span {ℓ}) (ℓ * a) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.mem_sup_right (Ideal.mul_mem_right a _ (Ideal.subset_span rfl)))
  let toLin := U.liftQ (Submodule.factor (le_sup_left : I ≤ I ⊔ Ideal.span {ℓ})) hker_to
  have hker_inv : I ⊔ Ideal.span {ℓ} ≤
      LinearMap.ker ((U.mkQ).comp (Ideal.Quotient.mkₐ R I).toLinearMap) := by
    refine sup_le (fun a ha ↦ ?_) (Ideal.span_le.mpr fun a ha ↦ ?_)
    · rw [LinearMap.mem_ker, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    · rw [Set.mem_singleton_iff.mp ha, SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨Ideal.Quotient.mk I 1, by
        change Ideal.Quotient.mk I (ℓ * 1) = Ideal.Quotient.mk I ℓ; rw [mul_one]⟩
  let invLin := (I ⊔ Ideal.span {ℓ}).liftQ
    ((U.mkQ).comp (Ideal.Quotient.mkₐ R I).toLinearMap) hker_inv
  refine GradedModuleCat.isoMk
    (LinearEquiv.ofLinearMap toLin invLin
      (LinearMap.ext fun q ↦ by obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q; rfl)
      (LinearMap.ext fun q ↦ by
        obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective U q
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y; rfl))
    (fun p q ↦ by
      rw [TauCeti.mem_quotByElemObj_piece_iff, Ideal.mem_quotientObj_piece_iff]
      refine ⟨fun ⟨x, hx, hx_eq⟩ ↦ ?_, fun ⟨a, ha, haq⟩ ↦ ?_⟩
      · obtain ⟨a, ha, rfl⟩ := (Ideal.mem_quotientObj_piece_iff I hI).mp hx
        exact ⟨a, ha, hx_eq ▸ rfl⟩
      · exact ⟨Ideal.Quotient.mk I a, (Ideal.mem_quotientObj_piece_iff I hI).mpr ⟨a, ha, rfl⟩,
          (congrArg invLin haq).trans (by
            obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective U q
            obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y; rfl)⟩)

private noncomputable def idealSat {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) :
    Ideal (MvPolynomial (Fin n) K) where
  carrier := {f | ∃ s : ℕ, ∀ m ∈ MvPolynomial.idealOfVars (Fin n) K ^ s, m * f ∈ I}
  add_mem' := by
    rintro a b ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
    refine ⟨s₁ + s₂, fun m hm ↦ ?_⟩
    rw [mul_add]
    exact I.add_mem (hs₁ m (Ideal.pow_le_pow_right (Nat.le_add_right s₁ s₂) hm))
      (hs₂ m (Ideal.pow_le_pow_right (Nat.le_add_left s₂ s₁) hm))
  zero_mem' := ⟨0, fun _ _ ↦ by simp⟩
  smul_mem' := by
    rintro c a ⟨s, hs⟩
    refine ⟨s, fun m hm ↦ ?_⟩
    rw [smul_eq_mul, ← mul_assoc, mul_comm m c, mul_assoc]
    exact I.mul_mem_left c (hs m hm)

private theorem le_idealSat {n : ℕ} (I : Ideal (MvPolynomial (Fin n) K)) : I ≤ idealSat I :=
  fun _ hf ↦ ⟨0, fun m _ ↦ I.mul_mem_left m hf⟩

private theorem homogeneousComponent_mul_of_isHomogeneous {n d q : ℕ}
    (a g : MvPolynomial (Fin n) K) (hg : g.IsHomogeneous q) (hqd : q ≤ d) :
    MvPolynomial.homogeneousComponent d (a * g) =
      MvPolynomial.homogeneousComponent (d - q) a * g := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin n) (R := K)
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent a]
  rw [Finset.sum_mul, map_sum]
  by_cases hdq : d - q ∈ Finset.range (a.totalDegree + 1)
  · rw [Finset.sum_eq_single (d - q)]
    · exact MvPolynomial.homogeneousComponent_eq_self (by
        simpa [Nat.sub_add_cancel hqd] using
          (MvPolynomial.homogeneousComponent_isHomogeneous (d - q) a).mul hg)
    · intro k _ hkdq
      rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.mem_homogeneousSubmodule (k + q) _).mpr
          ((MvPolynomial.homogeneousComponent_isHomogeneous k a).mul hg)),
        ite_eq_right (by omega)]
    · exact fun h ↦ absurd hdq h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.homogeneousComponent_eq_zero (d - q) a
        (by rw [Finset.mem_range] at hdq; omega), zero_mul]
    · intro k hk
      rw [MvPolynomial.homogeneousComponent_of_mem
        ((MvPolynomial.mem_homogeneousSubmodule (k + q) _).mpr
          ((MvPolynomial.homogeneousComponent_isHomogeneous k a).mul hg)),
        ite_eq_right (by rw [Finset.mem_range] at hk hdq; omega)]

private theorem isHomogeneous_idealSat {n : ℕ} {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n)) :
    (idealSat I).IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n) := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin n) (R := K)
  have hI_nat := isHomogeneous_mvPolynomialIntegerGrade_iff.mp hI
  refine isHomogeneous_mvPolynomialIntegerGrade_iff.mpr fun d f ⟨s, hs⟩ ↦ ?_
  change (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin n) K) f d :
    MvPolynomial (Fin n) K) ∈ idealSat I
  rw [decompose_homogeneousSubmodule_eq']
  refine ⟨s, fun m hm ↦ ?_⟩
  rw [← MvPolynomial.sum_homogeneousComponent m, Finset.sum_mul]
  refine Ideal.sum_mem I fun q _ ↦ ?_
  have hmq_mem :
      MvPolynomial.homogeneousComponent q m ∈ MvPolynomial.idealOfVars (Fin n) K ^ s := by
    rw [MvPolynomial.mem_pow_idealOfVars_iff] at hm ⊢
    intro α hα
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hα
    split_ifs at hα
    · exact hm α (MvPolynomial.mem_support_iff.mpr hα)
    · exact absurd rfl hα
  have hcomp_in : MvPolynomial.homogeneousComponent (q + d)
      (MvPolynomial.homogeneousComponent q m * f) ∈ I :=
    MvPolynomial.homogeneousComponent_mem_of_mem hI_nat (hs _ hmq_mem) (q + d)
  have hcomp_eq := homogeneousComponent_mul_of_isHomogeneous f
    (MvPolynomial.homogeneousComponent q m)
    (MvPolynomial.homogeneousComponent_isHomogeneous q m) (Nat.le_add_right q d)
  rw [mul_comm f _, Nat.add_sub_cancel_left,
    mul_comm _ (MvPolynomial.homogeneousComponent q m)] at hcomp_eq
  rwa [hcomp_eq] at hcomp_in

private theorem exists_pow_idealOfVars_mul_idealSat_le {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) :
    ∃ S : ℕ, MvPolynomial.idealOfVars (Fin n) K ^ S * idealSat I ≤ I := by
  classical
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian (idealSat I)
  have hg_mem : ∀ g : G, ∃ s : ℕ, ∀ m ∈ MvPolynomial.idealOfVars (Fin n) K ^ s, m * g.1 ∈ I :=
    fun g ↦ by change g.1 ∈ idealSat I; rw [← hG]; exact Submodule.subset_span g.2
  choose s hs using hg_mem
  refine ⟨Finset.univ.sup s, Ideal.mul_le.mpr fun m hm f hf ↦ ?_⟩
  rw [← hG] at hf
  refine Submodule.span_induction (p := fun f _ ↦ m * f ∈ I)
    (fun g hg ↦ hs ⟨g, hg⟩ m (Ideal.pow_le_pow_right
      (Finset.le_sup (f := s) (Finset.mem_univ ⟨g, hg⟩)) hm)) (by simp)
    (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact I.add_mem hx hy)
    (fun c _ _ hx ↦ by
      rw [smul_eq_mul, ← mul_assoc, mul_comm m c, mul_assoc]; exact I.mul_mem_left c hx) hf

private theorem idealSat_eq_of_castelnuovoMumfordReg_le {n v : ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n))
    (hIbot : I ≠ ⊥) (hItop : I ≠ ⊤)
    (hreg : Ideal.castelnuovoMumfordReg I hI ≤ (((v : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)))
    {p : ℕ} (hp : v ≤ p) {f : MvPolynomial (Fin n) K} (hfI' : f ∈ idealSat I)
    (hfhom : f.IsHomogeneous p) : f ∈ I := by
  classical
  let R := MvPolynomial (Fin n) K
  let I' := idealSat I
  have hI' := isHomogeneous_idealSat hI
  have hregQ : TauCeti.castelnuovoMumfordReg (Ideal.quotientObj I hI) ≤
      (((v - 1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
    rw [Ideal.castelnuovoMumfordReg_eq_quotient_add_one I hI hIbot hItop] at hreg
    cases hQ : TauCeti.castelnuovoMumfordReg (Ideal.quotientObj I hI) with
    | top => rw [hQ] at hreg; simp at hreg
    | coe rQ =>
      cases rQ with
      | bot => exact bot_le
      | coe zQ =>
        rw [hQ] at hreg
        have hz : zQ + 1 ≤ (v : ℤ) := WithBot.coe_le_coe.mp (WithTop.coe_le_coe.mp hreg)
        exact WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr (by omega))
  let π : Ideal.quotientObj I hI →ₗ[R] Ideal.quotientObj I' hI' := Submodule.factor (le_idealSat I)
  let U : Submodule R (Ideal.quotientObj I hI) := LinearMap.ker π
  have hU_hom : DirectSum.SetLike.IsHomogeneous (Ideal.quotientObj I hI).grading.piece U := by
    have hπ_hom : TauCeti.LinearMap.IsHomogeneous (π.restrictScalars K)
        (Ideal.quotientObj I hI).grading.piece (Ideal.quotientObj I' hI').grading.piece 0 :=
      TauCeti.LinearMap.isHomogeneous_def.mpr fun q y hy ↦ by
        rw [Ideal.mem_quotientObj_piece_iff] at hy
        rw [add_zero, Ideal.mem_quotientObj_piece_iff]
        obtain ⟨a, ha, rfl⟩ := hy; exact ⟨a, ha, rfl⟩
    intro q y hy
    have hdec := hπ_hom.map_decompose q y
    change (π (DirectSum.decompose (Ideal.quotientObj I hI).grading.piece y q : _)) =
      (DirectSum.decompose (Ideal.quotientObj I' hI').grading.piece (π y) (q + 0) : _) at hdec
    rw [add_zero, (show π y = 0 from hy), DirectSum.decompose_zero, DirectSum.zero_apply,
      ZeroMemClass.coe_zero] at hdec
    exact hdec
  let U_obj : GradedModuleCat.{u} (TauCeti.mvPolynomialIntegerGrade K n) :=
    { carrier := U
      grading := (Ideal.quotientObj I hI).grading.submodule U hU_hom
      gradedSMul := ⟨fun {_ _} _ _ ha hx ↦ (InternalGrading.mem_submodule_piece ..).mpr
        ((Ideal.quotientObj I hI).gradedSMul.smul_mem ha
          ((InternalGrading.mem_submodule_piece ..).mp hx))⟩ }
  have : Module.Finite R (Ideal.quotientObj I hI) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R I).toLinearMap Ideal.Quotient.mk_surjective
  have : Module.Finite R U_obj := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian U)
  obtain ⟨S, hS_sat⟩ := exists_pow_idealOfVars_mul_idealSat_le I
  have hU_fin : Module.Finite K U_obj := by
    refine finite_of_ann_pow_idealOfVars U_obj (S := S) fun m hm x ↦ Subtype.ext ?_
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective x.1
    have haI' : a ∈ I' := Ideal.Quotient.eq_zero_iff_mem.mp (by
      have hx0 : π x.1 = 0 := x.2; rwa [← ha] at hx0)
    change m • x.1 = 0; rw [← ha]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hS_sat (Ideal.mul_mem_mul hm haI'))
  have hregU_le := (castelnuovoMumfordReg_submodule_le_of_finite
    (Ideal.quotientObj I hI) U hU_hom hU_fin).trans hregQ
  rw [TauCeti.castelnuovoMumfordReg_eq_maxDeg_of_finite U_obj, WithTop.coe_le_coe] at hregU_le
  let u : U_obj := ⟨Ideal.Quotient.mk I f, Ideal.Quotient.eq_zero_iff_mem.mpr hfI'⟩
  have hu_piece : u ∈ U_obj.grading.piece (p : ℤ) := by
    rw [InternalGrading.mem_submodule_piece, Ideal.mem_quotientObj_piece_iff]
    refine ⟨f, ?_, rfl⟩
    rw [TauCeti.mvPolynomialIntegerGrade_natCast, MvPolynomial.mem_homogeneousSubmodule]
    exact hfhom
  have hbot : U_obj.grading.piece (p : ℤ) = ⊥ := by
    by_contra hne
    have hle := (Finset.le_sup (f := fun d : ℤ ↦ (d : WithBot ℤ))
      (U_obj.grading.finite_piece_ne_bot.mem_toFinset.mpr hne)).trans hregU_le
    rw [WithBot.coe_le_coe] at hle; omega
  rw [hbot] at hu_piece
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hu_piece)

/-- For a proper nonzero homogeneous ideal `I` of `MvPolynomial (Fin n) K` with `reg I ≤ v`
(`v : ℕ`), the irrelevant-ideal saturation `I.idealSaturation (MvPolynomial.idealOfVars (Fin n) K)`
agrees with `I` in all degrees `p ≥ v`: every homogeneous polynomial `f` of degree `p ≥ v` in the
saturation belongs to `I`. -/
theorem mem_of_mem_idealSaturation_of_castelnuovoMumfordReg_le {n v : ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n))
    (hIbot : I ≠ ⊥) (hItop : I ≠ ⊤)
    (hreg : Ideal.castelnuovoMumfordReg I hI ≤ (((v : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)))
    {p : ℕ} (hp : v ≤ p) {f : MvPolynomial (Fin n) K}
    (hf_sat : f ∈ I.idealSaturation (MvPolynomial.idealOfVars (Fin n) K))
    (hfhom : f.IsHomogeneous p) : f ∈ I := by
  obtain ⟨s, hs⟩ := Ideal.mem_idealSaturation_iff.mp hf_sat
  exact idealSat_eq_of_castelnuovoMumfordReg_le hI hIbot hItop hreg hp
    ⟨s, fun m hm ↦ mul_comm f m ▸ Ideal.mem_colon_set_iff.mp hs m hm⟩ hfhom

private theorem ofIdeal_decompose_coe {n : ℕ}
    {J : Ideal (MvPolynomial (Fin n) K)}
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n))
    (p : ℤ) (x : GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) J hJ) :
    ((DirectSum.decompose
      (GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) J hJ).grading.piece
      x p : GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) J hJ) :
        MvPolynomial (Fin n) K) =
      (DirectSum.decompose (TauCeti.mvPolynomialIntegerGrade K n) x.1 p :
        MvPolynomial (Fin n) K) := by
  classical
  let M := GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) J hJ
  have hsum : x.1 = ∑ q ∈ (DirectSum.decompose M.grading.piece x).support,
      ((DirectSum.decompose M.grading.piece x q : M) : MvPolynomial (Fin n) K) := by
    have h1 := congrArg (fun z : M ↦ (z : MvPolynomial (Fin n) K))
      (DirectSum.sum_support_decompose M.grading.piece x)
    simpa [Submodule.coe_sum] using h1.symm
  have hdec : DirectSum.decompose (TauCeti.mvPolynomialIntegerGrade K n) x.1 =
      ∑ q ∈ (DirectSum.decompose M.grading.piece x).support,
        DirectSum.decompose (TauCeti.mvPolynomialIntegerGrade K n)
          ((DirectSum.decompose M.grading.piece x q : M) : MvPolynomial (Fin n) K) := by
    conv_lhs => rw [hsum]
    exact map_sum (DirectSum.decomposeAddEquiv (TauCeti.mvPolynomialIntegerGrade K n)) _ _
  conv_rhs => rw [hdec, DirectSum.sum_apply, Submodule.coe_sum]
  by_cases hmem : p ∈ (DirectSum.decompose M.grading.piece x).support
  · rw [Finset.sum_eq_single p]
    · exact (DirectSum.decompose_of_mem_same (TauCeti.mvPolynomialIntegerGrade K n)
        ((GradedModuleCat.mem_ofIdeal_piece_iff hJ).mp
          (DirectSum.decompose M.grading.piece x p).2)).symm
    · intro q _ hqp
      have hqm := (GradedModuleCat.mem_ofIdeal_piece_iff hJ).mp
        (DirectSum.decompose M.grading.piece x q).2
      exact DirectSum.decompose_of_mem_ne (TauCeti.mvPolynomialIntegerGrade K n) hqm hqp
    · exact fun h ↦ absurd hmem h
  · rw [Finset.sum_eq_zero]
    · have hp0 : ((DirectSum.decompose M.grading.piece x p : M) : MvPolynomial (Fin n) K) = 0 := by
        rw [DFinsupp.notMem_support_iff.mp hmem]; rfl
      rw [hp0]
    · intro q hq
      have hqp : q ≠ p := fun h ↦ hmem (h ▸ hq)
      have hqm := (GradedModuleCat.mem_ofIdeal_piece_iff hJ).mp
        (DirectSum.decompose M.grading.piece x q).2
      exact DirectSum.decompose_of_mem_ne (TauCeti.mvPolynomialIntegerGrade K n) hqm hqp

private theorem exists_finite_hom_gens_of_reg_le {n u : ℕ}
    {M : Ideal (MvPolynomial (Fin n) K)}
    (hM : M.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n))
    (hregM : Ideal.castelnuovoMumfordReg M hM ≤ (((u : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ))) :
    ∃ (t : ℕ) (h : Fin t → MvPolynomial (Fin n) K) (d : Fin t → ℕ),
      (∀ j, h j ∈ M) ∧ (∀ j, d j ≤ u) ∧ (∀ j, (h j).IsHomogeneous (d j)) ∧
      M = Ideal.span (Set.range h) := by
  classical
  let R := MvPolynomial (Fin n) K
  let G_hom : Set R := {g ∈ M | ∃ p ≤ u, g.IsHomogeneous p}
  have hM_span := eq_span_le_deg_of_castelnuovoMumfordReg_le hM hregM
  obtain ⟨T, hT_span⟩ := (IsNoetherian.noetherian M : M.FG)
  have hmem_G : ∀ x ∈ T, ∃ F : Finset R, (F : Set R) ⊆ G_hom ∧ x ∈ Ideal.span (F : Set R) := by
    intro x hx
    have hxM : x ∈ M := hT_span ▸ Submodule.subset_span hx
    have hxG : x ∈ Ideal.span G_hom := by rw [← hM_span]; exact hxM
    exact Submodule.mem_span_finite_of_mem_span hxG
  choose F hF_sub hF_mem using hmem_G
  let s : Finset R := T.attach.biUnion fun x ↦ F x.1 x.2
  have hs_sub : (s : Set R) ⊆ G_hom := fun y hy ↦ by
    simp only [s, Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion] at hy
    obtain ⟨x, _, hyF⟩ := hy; exact hF_sub x.1 x.2 hyF
  have hM_le_s : M ≤ Ideal.span (s : Set R) := by
    rw [← hT_span, Ideal.span_le]
    intro x hx
    exact Submodule.span_mono (Finset.subset_biUnion_of_mem
      (fun y : {y // y ∈ T} ↦ F y.1 y.2) (Finset.mem_attach T ⟨x, hx⟩)) (hF_mem x hx)
  have hs_eq : M = Ideal.span (s : Set R) :=
    le_antisymm hM_le_s (hM_span ▸ Ideal.span_mono hs_sub)
  let e := s.equivFin
  let h : Fin s.card → R := fun j ↦ (e.symm j).1
  choose d hd_le hd_hom using fun j ↦ (hs_sub (e.symm j).2).2
  refine ⟨s.card, h, d, fun j ↦ (hs_sub (e.symm j).2).1, hd_le, hd_hom, ?_⟩
  rw [hs_eq]; congr 1; ext x; simp only [Set.mem_range, Finset.mem_coe]
  exact ⟨fun hx ↦ ⟨e ⟨x, hx⟩, by simp [h]⟩, fun ⟨j, hj⟩ ↦ hj ▸ (e.symm j).2⟩

private noncomputable abbrev quotGradedObj {n : ℕ}
    (M : GradedModuleCat.{u} (TauCeti.mvPolynomialIntegerGrade K n))
    (U : Submodule (MvPolynomial (Fin n) K) M)
    (hU : DirectSum.SetLike.IsHomogeneous M.grading.piece U) :
    GradedModuleCat.{u} (TauCeti.mvPolynomialIntegerGrade K n) where
  carrier := M ⧸ U
  grading := M.grading.quotient U hU
  gradedSMul := ⟨fun {_ _} a y ha hy ↦ by
    rw [InternalGrading.mem_quotient_piece_iff] at hy ⊢
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨a • x, M.gradedSMul.smul_mem ha hx, rfl⟩⟩

private theorem castelnuovoMumfordReg_add_one_le {n : ℕ}
    (M : GradedModuleCat.{u} (TauCeti.mvPolynomialIntegerGrade K n)) {B : ℤ}
    (hreg : TauCeti.castelnuovoMumfordReg M ≤
      (((B : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ))) :
    TauCeti.castelnuovoMumfordReg M + 1 ≤
      (((B + 1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
  cases hM : TauCeti.castelnuovoMumfordReg M with
  | top => rw [hM] at hreg; simp at hreg
  | coe rM =>
    cases rM with
    | bot => exact bot_le
    | coe zM =>
      rw [hM] at hreg
      have hz : zM ≤ B := WithBot.coe_le_coe.mp (WithTop.coe_le_coe.mp hreg)
      have hz1 : ((zM : WithBot ℤ) : WithTop (WithBot ℤ)) + 1 =
          (((zM + 1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by norm_cast
      rw [hz1]
      exact WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr (by omega))

private theorem exists_free_surj_hom {n t : ℕ}
    {M : Ideal (MvPolynomial (Fin n) K)}
    (hM : M.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n))
    {h : Fin t → MvPolynomial (Fin n) K} {d : Fin t → ℕ}
    (hh_M : ∀ j, h j ∈ M) (hh_hom : ∀ j, (h j).IsHomogeneous (d j))
    (hM_eq_span : M = Ideal.span (Set.range h)) :
    let M_obj := GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) M hM
    let F₀ := GradedModuleCat.free (TauCeti.mvPolynomialIntegerGrade K n)
      (fun j : Fin t ↦ (d j : ℤ))
    ∃ φ : F₀ ⟶ M_obj, Function.Surjective φ.hom ∧
      ∀ j (p : MvPolynomial (Fin n) K),
        φ.hom (DirectSum.of (fun _ : Fin t ↦ MvPolynomial (Fin n) K) j p) =
          p • (⟨h j, hh_M j⟩ : M_obj) := by
  classical
  intro M_obj F₀
  let R := MvPolynomial (Fin n) K
  let φ_lin : F₀ →ₗ[R] M_obj :=
    DirectSum.toModule R (Fin t) M_obj fun j ↦
      LinearMap.toSpanSingleton R M_obj (⟨h j, hh_M j⟩ : M_obj)
  have hval : ∀ j (p : R),
      φ_lin (DirectSum.of (fun _ : Fin t ↦ R) j p) = p • (⟨h j, hh_M j⟩ : M_obj) := by
    intro j p
    rw [← DirectSum.lof_eq_of R, DirectSum.toModule_lof, LinearMap.toSpanSingleton_apply]
  let φ : F₀ ⟶ M_obj := GradedModuleCat.ofHom φ_lin
    (TauCeti.LinearMap.isHomogeneous_def.mpr fun p x hx ↦ by
      rw [add_zero, ← DirectSum.sum_support_of x, map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      have hxj := (GradedModuleCat.mem_free_piece_iff _ _ p x).mp hx j
      have hhj : (⟨h j, hh_M j⟩ : M_obj) ∈ M_obj.grading.piece (d j : ℤ) := by
        rw [GradedModuleCat.mem_ofIdeal_piece_iff, TauCeti.mvPolynomialIntegerGrade_natCast,
          MvPolynomial.mem_homogeneousSubmodule]; exact hh_hom j
      rw [hval j (x j)]
      have hsm := M_obj.gradedSMul.smul_mem hxj hhj
      rwa [vadd_eq_add, sub_add_cancel] at hsm)
  have hφ_surj : Function.Surjective φ.hom := fun ⟨f, hf⟩ ↦ by
    rw [hM_eq_span] at hf
    refine Submodule.span_induction
      (p := fun f hf ↦ ∃ x : F₀, φ.hom x = ⟨f, hM_eq_span.symm ▸ hf⟩)
      (fun y hy ↦ by
        rcases hy with ⟨j, rfl⟩
        exact ⟨DirectSum.of (fun _ : Fin t ↦ R) j 1, Subtype.ext (by
          change (φ_lin (DirectSum.of (fun _ : Fin t ↦ R) j 1)).1 = h j
          rw [hval j 1, one_smul])⟩)
      ⟨0, Subtype.ext (by simp)⟩
      (fun _ _ _ _ ⟨xa, hxa⟩ ⟨xb, hxb⟩ ↦ ⟨xa + xb, Subtype.ext (by
        rw [map_add, Submodule.coe_add, hxa, hxb])⟩)
      (fun r _ _ ⟨xa, hxa⟩ ↦ ⟨r • xa, Subtype.ext (by
        rw [map_smul, hxa]; rfl)⟩) hf
  exact ⟨φ, hφ_surj, fun j p ↦ hval j p⟩

private lemma quotByElem_N_piece_eq_bot {n v u t : ℕ}
    {I' M : Ideal (MvPolynomial (Fin n) K)}
    (hM : M.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n))
    (U : Submodule (MvPolynomial (Fin n) K)
      (GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) M hM))
    (hU_hom : DirectSum.SetLike.IsHomogeneous
      (GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) M hM).grading.piece U)
    {h : Fin t → MvPolynomial (Fin n) K} {d : Fin t → ℕ}
    (hh_M : ∀ j, h j ∈ M) (hd_le : ∀ j, d j ≤ u) (hh_hom : ∀ j, (h j).IsHomogeneous (d j))
    (hM_eq_span : M = Ideal.span (Set.range h))
    {ℓ : MvPolynomial (Fin n) K} (hℓ : ℓ ∈ TauCeti.mvPolynomialIntegerGrade K n 1)
    (hmv : MvPolynomial.idealOfVars (Fin n) K ^ v ≤ I' ⊔ Ideal.span {ℓ})
    (hU_mul : ∀ a ∈ I', ∀ j : Fin t, (⟨a * h j, M.mul_mem_left a (hh_M j)⟩ :
      GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) M hM) ∈ U)
    (p : ℤ) (hp : ((v + u : ℕ) : ℤ) ≤ p) :
    (TauCeti.quotByElemObj
      (quotGradedObj (GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) M hM)
        U hU_hom)
      ℓ hℓ).grading.piece p = ⊥ := by
  classical
  let R := MvPolynomial (Fin n) K
  let M_obj := GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) M hM
  let N_obj := quotGradedObj M_obj U hU_hom
  let F₀ := GradedModuleCat.free (TauCeti.mvPolynomialIntegerGrade K n) (fun j : Fin t ↦ (d j : ℤ))
  obtain ⟨φ, hφ_surj, hφj⟩ := exists_free_surj_hom hM hh_M hh_hom hM_eq_span
  rw [Submodule.eq_bot_iff]; intro z hz
  obtain ⟨y, hy, rfl⟩ := (TauCeti.mem_quotByElemObj_piece_iff N_obj ℓ hℓ).mp hz
  obtain ⟨x, hx, rfl⟩ := (InternalGrading.mem_quotient_piece_iff ..).mp hy
  obtain ⟨w_f, hw_eq⟩ := hφ_surj x
  have hdec := φ.isHomogeneous.map_decompose p w_f
  rw [add_zero, hw_eq, DirectSum.decompose_of_mem_same M_obj.grading.piece hx] at hdec
  let wp : F₀ := (DirectSum.decompose F₀.grading.piece w_f p : F₀)
  have hwp_mem : wp ∈ F₀.grading.piece p := (DirectSum.decompose F₀.grading.piece w_f p).2
  rw [← hdec]
  change (Submodule.mkQ (LinearMap.lsmul R N_obj ℓ).range) ((Submodule.mkQ U) (φ.hom wp)) = 0
  rw [← DirectSum.sum_support_of wp, map_sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hwj := (GradedModuleCat.mem_free_piece_iff _ _ p wp).mp hwp_mem j
  have hv_le : (v : ℤ) ≤ p - (d j : ℤ) := by have := hd_le j; omega
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ p - (d j : ℤ))
  have hwj_hom : (wp j).IsHomogeneous q := by
    rwa [hq, TauCeti.mvPolynomialIntegerGrade_natCast, MvPolynomial.mem_homogeneousSubmodule]
      at hwj
  have hwj_mv : wp j ∈ MvPolynomial.idealOfVars (Fin n) K ^ v :=
    (MvPolynomial.mem_pow_idealOfVars_iff v (wp j)).mpr fun α hα ↦ by
      have hdeg : α.degree = q := by
        rw [Finsupp.degree_eq_weight_one]; exact hwj_hom (MvPolynomial.mem_support_iff.mp hα)
      omega
  obtain ⟨a, haI', b, hbℓ, hab⟩ := Submodule.mem_sup.mp (hmv hwj_mv)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hbℓ
  rw [hφj j (wp j), ← hab, add_smul, map_add, map_add]
  simp only [Submodule.mkQ_apply]
  have haU : a • (⟨h j, hh_M j⟩ : M_obj) ∈ U :=
    (show a • (⟨h j, hh_M j⟩ : M_obj) = ⟨a * h j, M.mul_mem_left a (hh_M j)⟩ from
      Subtype.ext (smul_eq_mul a (h j))) ▸ hU_mul a haI' j
  rw [(Submodule.Quotient.mk_eq_zero U).mpr haU,
    Submodule.Quotient.mk_zero, zero_add, Submodule.Quotient.mk_eq_zero]
  exact ⟨Submodule.mkQ U (c • (⟨h j, hh_M j⟩ : M_obj)), by
    change ℓ • U.mkQ (c • _) = _
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, smul_smul, mul_comm ℓ c,
      Submodule.Quotient.mk_smul]⟩

private lemma annElem_N_piece_eq_bot {n v u t : ℕ}
    {I' M : Ideal (MvPolynomial (Fin n) K)}
    (hI' : I'.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n))
    (hM : M.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n))
    (hregM : Ideal.castelnuovoMumfordReg M hM ≤ (((u : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)))
    {h : Fin t → MvPolynomial (Fin n) K} {d : Fin t → ℕ}
    (hh_M : ∀ j, h j ∈ M) (hd_le : ∀ j, d j ≤ u) (hh_hom : ∀ j, (h j).IsHomogeneous (d j))
    (hM_eq_span : M = Ideal.span (Set.range h))
    {ℓ : MvPolynomial (Fin n) K} (hℓ : ℓ ∈ TauCeti.mvPolynomialIntegerGrade K n 1)
    (hmv : MvPolynomial.idealOfVars (Fin n) K ^ v ≤ I' ⊔ Ideal.span {ℓ})
    (hnzd : ∀ g : MvPolynomial (Fin n) K, ℓ * g ∈ I' → g ∈ I')
    (p : ℤ) (hp : ((v + u : ℕ) : ℤ) ≤ p) :
    let M_obj := GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) M hM
    let U : Submodule (MvPolynomial (Fin n) K) M_obj :=
      Submodule.comap (M : Submodule (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K)).subtype
        (I' * M : Submodule (MvPolynomial (Fin n) K) (MvPolynomial (Fin n) K))
    have hU_hom : DirectSum.SetLike.IsHomogeneous M_obj.grading.piece U := fun q x hx ↦ by
      change ((DirectSum.decompose M_obj.grading.piece x q : M_obj) : MvPolynomial (Fin n) K) ∈
        I' * M
      rw [ofIdeal_decompose_coe hM q x]
      exact (isHomogeneous_mul_integerGrade hI' hM) q hx
    (TauCeti.annElemObj (quotGradedObj M_obj U hU_hom) ℓ hℓ).grading.piece p = ⊥ := by
  classical
  intro M_obj U hU_hom
  let R := MvPolynomial (Fin n) K
  let N_obj := quotGradedObj M_obj U hU_hom
  let F₀ := GradedModuleCat.free (TauCeti.mvPolynomialIntegerGrade K n) (fun j : Fin t ↦ (d j : ℤ))
  obtain ⟨φ, hφ_surj, hφj⟩ := exists_free_surj_hom hM hh_M hh_hom hM_eq_span
  have hregF₀ : TauCeti.castelnuovoMumfordReg F₀ ≤
      (((u : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
    have : Projective F₀ := GradedModuleCat.projective_of_module_projective F₀
    rw [TauCeti.castelnuovoMumfordReg_le_coe_iff]
    intro i j hlt
    cases i with
    | succ k => exact Ext.subsingleton_of_projective F₀ _ k
    | zero =>
      have hj : (u : ℤ) < j := by
        rw [Nat.cast_zero, sub_zero, WithBot.coe_lt_coe] at hlt; exact hlt
      have hEq := (Ext.linearEquiv₀ (R := K)).trans
        ((GradedModuleCat.homShiftPowEquiv (TauCeti.mvPolynomialIntegerGrade K n) F₀
          (TauCeti.mvPolynomialResidueObj K n) j).trans
          (GradedModuleCat.freeHomEquiv ((TauCeti.mvPolynomialResidueObj K n).shiftObj j)))
      refine hEq.toEquiv.subsingleton_congr.mpr (subsingleton_of_forall_eq 0 fun g ↦
        funext fun r ↦ Subtype.ext ?_)
      have hr := (GradedModuleCat.mem_shiftObj_piece_iff ..).mp (g r).2
      have hne : (d r : ℤ) - j ≠ 0 := by have := hd_le r; omega
      rw [TauCeti.mvPolynomialResidueObj_piece_eq_bot K n hne] at hr; exact hr
  have hK₁_hom : DirectSum.SetLike.IsHomogeneous F₀.grading.piece (LinearMap.ker φ.hom) :=
    fun q x hx ↦ by
      have hdec := φ.isHomogeneous.map_decompose q x
      rw [add_zero, (show φ.hom x = 0 from hx), DirectSum.decompose_zero, DirectSum.zero_apply,
        ZeroMemClass.coe_zero] at hdec; exact hdec
  let K₁ : GradedModuleCat.{u} (TauCeti.mvPolynomialIntegerGrade K n) :=
    { carrier := LinearMap.ker φ.hom
      grading := F₀.grading.submodule (LinearMap.ker φ.hom) hK₁_hom
      gradedSMul := ⟨fun {_ _} _ _ ha hx ↦ (InternalGrading.mem_submodule_piece ..).mpr
        (F₀.gradedSMul.smul_mem ha ((InternalGrading.mem_submodule_piece ..).mp hx))⟩ }
  let S_pres : ShortComplex (GradedModuleCat.{u} (TauCeti.mvPolynomialIntegerGrade K n)) :=
    ShortComplex.mk
      (GradedModuleCat.ofHom (M := K₁) (N := F₀) (LinearMap.ker φ.hom).subtype
        (TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
          rw [add_zero]; exact (InternalGrading.mem_submodule_piece ..).mp hx))
      φ (GradedModuleCat.hom_ext (LinearMap.ext fun x ↦ x.2))
  have hS_pres : S_pres.ShortExact := by
    refine
      { exact := GradedModuleCat.exact_iff.mpr fun x ↦ ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, ?_⟩
        mono_f := (GradedModuleCat.mono_iff_injective _).mpr Subtype.val_injective
        epi_g := (GradedModuleCat.epi_iff_surjective _).mpr hφ_surj }
    rintro ⟨y, rfl⟩
    exact y.2
  have hregK₁ : TauCeti.castelnuovoMumfordReg K₁ ≤
      ((((u + 1 : ℕ) : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
    have h1 := TauCeti.castelnuovoMumfordReg_le_max_of_shortExact₁ hS_pres
    dsimp [S_pres] at h1
    refine h1.trans (max_le (hregF₀.trans (WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr
      (by omega)))) ?_)
    have hregM' : TauCeti.castelnuovoMumfordReg M_obj ≤
        (((u : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
      rw [← Ideal.castelnuovoMumfordReg_def]; exact hregM
    have h2 := castelnuovoMumfordReg_add_one_le M_obj hregM'
    rw [Nat.cast_add, Nat.cast_one]; exact h2
  rw [Submodule.eq_bot_iff]; intro z hz
  rw [TauCeti.mem_annElemObj_piece_iff, InternalGrading.mem_quotient_piece_iff] at hz
  obtain ⟨x, hx, hx_eq⟩ := hz
  have hℓx_IM : ℓ * x.1 ∈ I' * M := by
    have hz0 : ℓ • z.1 = 0 := z.2
    rw [← hx_eq, ← Submodule.Quotient.mk_smul] at hz0
    exact (Submodule.Quotient.mk_eq_zero U).mp hz0
  obtain ⟨b₀, hb₀⟩ := hφ_surj x
  let b : F₀ := (DirectSum.decompose F₀.grading.piece b₀ p : F₀)
  have hb_mem : b ∈ F₀.grading.piece p := (DirectSum.decompose F₀.grading.piece b₀ p).2
  have hφb : φ.hom b = x := by
    have hdec := φ.isHomogeneous.map_decompose p b₀
    rwa [add_zero, hb₀, DirectSum.decompose_of_mem_same M_obj.grading.piece hx] at hdec
  have hex_a : ∃ a : F₀, a ∈ F₀.grading.piece (p + 1) ∧ (∀ j, a j ∈ I') ∧
      φ.hom a = ℓ • x := by
    have hI'M : ∀ y ∈ I' * M, ∃ a₀ : F₀, (∀ j, a₀ j ∈ I') ∧ (φ.hom a₀).1 = y := fun y hy ↦
      Submodule.mul_induction_on hy
        (fun r hr m hm ↦ by
          obtain ⟨w₀, hw₀⟩ := hφ_surj ⟨m, hm⟩
          exact ⟨r • w₀, fun j ↦ by
              rw [DirectSum.smul_apply, smul_eq_mul]; exact I'.mul_mem_right _ hr,
            by rw [φ.hom.map_smul, hw₀]; rfl⟩)
        (fun _ _ ⟨a₁, ha₁, h₁⟩ ⟨a₂, ha₂, h₂⟩ ↦
          ⟨a₁ + a₂, fun j ↦ by rw [DirectSum.add_apply]; exact I'.add_mem (ha₁ j) (ha₂ j),
            by rw [map_add, Submodule.coe_add, h₁, h₂]⟩)
    obtain ⟨a₀, ha₀_I', ha₀_eq⟩ := hI'M (ℓ * x.1) hℓx_IM
    let a : F₀ := (DirectSum.decompose F₀.grading.piece a₀ (p + 1) : F₀)
    have ha_mem : a ∈ F₀.grading.piece (p + 1) :=
      (DirectSum.decompose F₀.grading.piece a₀ (p + 1)).2
    have hℓx_piece : ℓ • x ∈ M_obj.grading.piece (p + 1) := by
      simpa [add_comm] using M_obj.gradedSMul.smul_mem hℓ hx
    have hφa : φ.hom a = ℓ • x := by
      have hdec := φ.isHomogeneous.map_decompose (p + 1) a₀
      have ha₀_hom : φ.hom a₀ = ℓ • x := Subtype.ext ha₀_eq
      rwa [add_zero, ha₀_hom, DirectSum.decompose_of_mem_same M_obj.grading.piece hℓx_piece]
        at hdec
    refine ⟨a, ha_mem, fun j ↦ ?_, hφa⟩
    have ha₀_j : a₀ j = ∑ q ∈ (DirectSum.decompose F₀.grading.piece a₀).support,
        (DirectSum.decompose F₀.grading.piece a₀ q : F₀) j := by
      have h1 := congrArg (fun u : F₀ ↦ u j)
        (DirectSum.sum_support_decompose F₀.grading.piece a₀).symm
      rwa [DirectSum.sum_apply] at h1
    have hj_eq : (DirectSum.decompose (TauCeti.mvPolynomialIntegerGrade K n) (a₀ j)
        (p + 1 - (d j : ℤ)) : R) = a j := by
      have hdec_j : DirectSum.decompose (TauCeti.mvPolynomialIntegerGrade K n) (a₀ j) =
          ∑ q ∈ (DirectSum.decompose F₀.grading.piece a₀).support,
            DirectSum.decompose (TauCeti.mvPolynomialIntegerGrade K n)
              ((DirectSum.decompose F₀.grading.piece a₀ q : F₀) j) := by
        conv_lhs => rw [ha₀_j]
        exact map_sum (DirectSum.decomposeAddEquiv (TauCeti.mvPolynomialIntegerGrade K n)) _ _
      rw [hdec_j, DirectSum.sum_apply, Submodule.coe_sum]
      by_cases hmem_p1 : p + 1 ∈ (DirectSum.decompose F₀.grading.piece a₀).support
      · rw [Finset.sum_eq_single (p + 1)]
        · exact DirectSum.decompose_of_mem_same (TauCeti.mvPolynomialIntegerGrade K n)
            ((GradedModuleCat.mem_free_piece_iff _ _ (p + 1) a).mp ha_mem j)
        · intro q _ hqp
          have hqj := (GradedModuleCat.mem_free_piece_iff _ _ q _).mp
            (DirectSum.decompose F₀.grading.piece a₀ q).2 j
          exact DirectSum.decompose_of_mem_ne (TauCeti.mvPolynomialIntegerGrade K n) hqj (by omega)
        · exact fun h ↦ absurd hmem_p1 h
      · rw [Finset.sum_eq_zero]
        · have ha0 : a = 0 := by dsimp [a]; rw [DFinsupp.notMem_support_iff.mp hmem_p1]; rfl
          simp [ha0]
        · intro q hq
          have hqp : q ≠ p + 1 := fun h ↦ hmem_p1 (h ▸ hq)
          have hqj := (GradedModuleCat.mem_free_piece_iff _ _ q _).mp
            (DirectSum.decompose F₀.grading.piece a₀ q).2 j
          exact DirectSum.decompose_of_mem_ne (TauCeti.mvPolynomialIntegerGrade K n) hqj (by omega)
    rw [← hj_eq]; exact hI' (p + 1 - (d j : ℤ)) (ha₀_I' j)
  obtain ⟨a, ha_mem, ha_I', hφa⟩ := hex_a
  let k_elem : K₁ := ⟨a - ℓ • b, by
    rw [LinearMap.mem_ker, map_sub, φ.hom.map_smul, hφa, hφb, sub_self]⟩
  have hk_piece : k_elem ∈ K₁.grading.piece (p + 1) :=
    (InternalGrading.mem_submodule_piece ..).mpr
    (Submodule.sub_mem _ ha_mem (by simpa [add_comm] using F₀.gradedSMul.smul_mem hℓ hb_mem))
  let δ : ℕ := (p + 1 - ((u + 1 : ℕ) : ℤ)).toNat
  have hk_sup : k_elem ∈ (I' ⊔ Ideal.span {ℓ}) • (⊤ : Submodule R K₁) :=
    Submodule.smul_mono_left hmv (Submodule.smul_mono_left
      (Ideal.pow_le_pow_right (m := v) (n := δ) (by omega))
      (mem_idealOfVars_pow_smul_of_castelnuovoMumfordReg_le hregK₁
        (by rwa [show ((u + 1 : ℕ) : ℤ) + (δ : ℤ) = p + 1 by omega])))
  have hsplit : ∃ w₁ w₂ : K₁, (∀ j, w₁.1 j ∈ I') ∧ k_elem = w₁ + ℓ • w₂ := by
    refine Submodule.smul_induction_on hk_sup (fun r hr s _ ↦ ?_)
      (fun _ _ ⟨w₁, w₂, hw₁, hk₁⟩ ⟨w₁', w₂', hw₁', hk₂⟩ ↦
        ⟨w₁ + w₁', w₂ + w₂', fun j ↦ by
            change (w₁.1 + w₁'.1) j ∈ I'; rw [DirectSum.add_apply]
            exact I'.add_mem (hw₁ j) (hw₁' j),
          by rw [hk₁, hk₂, smul_add]; abel⟩)
    obtain ⟨q, hqI', c, hcℓ, hqc⟩ := Submodule.mem_sup.mp hr
    obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton.mp hcℓ
    exact ⟨q • s, c' • s, fun j ↦ by
        change (q • s.1) j ∈ I'; rw [DirectSum.smul_apply, smul_eq_mul]
        exact I'.mul_mem_right _ hqI',
      by rw [← hqc, add_smul, smul_smul, mul_comm ℓ c']⟩
  obtain ⟨w₁, w₂, hw₁_I', hk_eq⟩ := hsplit
  have hbw₂_I' : ∀ j : Fin t, (b + w₂.1) j ∈ I' := fun j ↦ hnzd _ <| by
    have hcoord : a j - ℓ * b j = w₁.1 j + ℓ * w₂.1 j := by
      have h1 := congrArg (fun s : K₁ ↦ s.1 j) hk_eq
      change (a - ℓ • b) j = (w₁.1 + ℓ • w₂.1) j at h1
      rwa [DFinsupp.coe_sub, Pi.sub_apply, DFinsupp.coe_add, Pi.add_apply,
        DFinsupp.coe_smul, Pi.smul_apply, DFinsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul] at h1
    rw [DirectSum.add_apply, mul_add, show ℓ * b j + ℓ * w₂.1 j = a j - w₁.1 j by
      linear_combination -hcoord]
    exact I'.sub_mem (ha_I' j) (hw₁_I' j)
  have hx_in_IM : x.1 ∈ I' * M := by
    have hφ_eq : φ.hom (b + w₂.1) = x := by rw [map_add, hφb, w₂.2, add_zero]
    rw [← hφ_eq, ← DirectSum.sum_support_of (b + w₂.1), map_sum, Submodule.coe_sum]
    refine Ideal.sum_mem (I' * M) fun j _ ↦ ?_
    have hφj_mul : (φ.hom (DirectSum.of (fun _ : Fin t ↦ R) j ((b + w₂.1) j))).1 =
        (b + w₂.1) j * h j := by
      rw [hφj j ((b + w₂.1) j)]; rfl
    rw [hφj_mul]
    exact Ideal.mul_mem_mul (hbw₂_I' j) (hh_M j)
  exact (Submodule.mem_bot K).mpr (Subtype.ext (hx_eq.symm.trans
    ((Submodule.Quotient.mk_eq_zero U).mpr hx_in_IM)))

private theorem castelnuovoMumfordReg_le_max_of_le {n : ℕ}
    {J₁ J₂ : Ideal (MvPolynomial (Fin n) K)}
    (hJ₁ : J₁.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n))
    (hJ₂ : J₂.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n)) (hle : J₁ ≤ J₂) :
    let R := MvPolynomial (Fin n) K
    let M₂ := GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) J₂ hJ₂
    let U : Submodule R M₂ := Submodule.comap (J₂ : Submodule R R).subtype (J₁ : Submodule R R)
    have hU : DirectSum.SetLike.IsHomogeneous M₂.grading.piece U := fun p x hx ↦ by
      change ((DirectSum.decompose M₂.grading.piece x p : M₂) : R) ∈ J₁
      rw [ofIdeal_decompose_coe hJ₂ p x]; exact hJ₁ p hx
    Ideal.castelnuovoMumfordReg J₁ hJ₁ ≤
      max (Ideal.castelnuovoMumfordReg J₂ hJ₂)
        (TauCeti.castelnuovoMumfordReg (quotGradedObj M₂ U hU) + 1) := by
  intro R M₂ U hU
  let M₁ := GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) J₁ hJ₁
  let Q := quotGradedObj M₂ U hU
  let ι : M₁ ⟶ M₂ := GradedModuleCat.ofHom (M := M₁) (N := M₂)
    { toFun := fun x ↦ ⟨x.1, hle x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ by
      rw [GradedModuleCat.mem_ofIdeal_piece_iff] at hx
      rw [add_zero, GradedModuleCat.mem_ofIdeal_piece_iff]; exact hx)
  let S : ShortComplex (GradedModuleCat.{u} (TauCeti.mvPolynomialIntegerGrade K n)) :=
    ShortComplex.mk ι
      (GradedModuleCat.ofHom (M := M₂) (N := Q) (Submodule.mkQ U)
        (TauCeti.LinearMap.isHomogeneous_def.mpr fun _ x hx ↦ by
          rw [add_zero, InternalGrading.mem_quotient_piece_iff]; exact ⟨x, hx, rfl⟩))
      (GradedModuleCat.hom_ext (LinearMap.ext fun x ↦
        (Submodule.Quotient.mk_eq_zero U).mpr (show (ι.hom x).1 ∈ J₁ from x.2)))
  have hS : S.ShortExact := by
    refine
      { exact := GradedModuleCat.exact_iff.mpr fun x ↦
          ⟨fun hx ↦ ⟨⟨x.1, (Submodule.Quotient.mk_eq_zero U).mp hx⟩, rfl⟩, ?_⟩
        mono_f := (GradedModuleCat.mono_iff_injective _).mpr fun x₁ x₂ hxy ↦
          Subtype.ext (congrArg (fun z : M₂ ↦ z.1) hxy)
        epi_g := (GradedModuleCat.epi_iff_surjective _).mpr (Submodule.mkQ_surjective U) }
    rintro ⟨y, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero U).mpr y.2
  have h1 := TauCeti.castelnuovoMumfordReg_le_max_of_shortExact₁ hS
  dsimp [S] at h1
  rwa [← Ideal.castelnuovoMumfordReg_def, ← Ideal.castelnuovoMumfordReg_def] at h1

private theorem reg_mul_le_of_saturated_nzd {n v u : ℕ}
    {I' M : Ideal (MvPolynomial (Fin n) K)}
    (hI' : I'.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n))
    (hM : M.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n))
    (hregM : Ideal.castelnuovoMumfordReg M hM ≤ (((u : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)))
    {ℓ : MvPolynomial (Fin n) K} (hℓ : ℓ ∈ TauCeti.mvPolynomialIntegerGrade K n 1)
    (hmv : MvPolynomial.idealOfVars (Fin n) K ^ v ≤ I' ⊔ Ideal.span {ℓ})
    (hnzd : ∀ g : MvPolynomial (Fin n) K, ℓ * g ∈ I' → g ∈ I') :
    Ideal.castelnuovoMumfordReg (I' * M) (isHomogeneous_mul_integerGrade hI' hM) ≤
      ((((v + u : ℕ) : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
  classical
  let R := MvPolynomial (Fin n) K
  let M_obj := GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) M hM
  let U : Submodule R M_obj := Submodule.comap (M : Submodule R R).subtype (I' * M : Submodule R R)
  have hU_hom : DirectSum.SetLike.IsHomogeneous M_obj.grading.piece U := fun p x hx ↦ by
    change ((DirectSum.decompose M_obj.grading.piece x p : M_obj) : R) ∈ I' * M
    rw [ofIdeal_decompose_coe hM p x]
    exact (isHomogeneous_mul_integerGrade hI' hM) p hx
  let N_obj := quotGradedObj M_obj U hU_hom
  obtain ⟨t, h, d, hh_M, hd_le, hh_hom, hM_eq_span⟩ :=
    exists_finite_hom_gens_of_reg_le hM hregM
  have hQ_vanish : ∀ p : ℤ, ((v + u : ℕ) : ℤ) ≤ p →
      (TauCeti.quotByElemObj N_obj ℓ hℓ).grading.piece p = ⊥ := fun p hp ↦
    quotByElem_N_piece_eq_bot hM U hU_hom hh_M hd_le hh_hom hM_eq_span hℓ hmv
      (fun a haI' j ↦ Ideal.mul_mem_mul haI' (hh_M j)) p hp
  have hN_finR : Module.Finite R N_obj :=
    Module.Finite.of_surjective (Submodule.mkQ U) (Submodule.mkQ_surjective U)
  have hQ_finR : Module.Finite R (TauCeti.quotByElemObj N_obj ℓ hℓ) :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have hQ_finK : Module.Finite K (TauCeti.quotByElemObj N_obj ℓ hℓ) :=
    finite_of_piece_eq_bot_ge _ hQ_vanish
  have hregQ_N := castelnuovoMumfordReg_le_sub_one_of_piece_eq_bot _ hQ_vanish
  have hA_vanish : ∀ p : ℤ, ((v + u : ℕ) : ℤ) ≤ p →
      (TauCeti.annElemObj N_obj ℓ hℓ).grading.piece p = ⊥ := fun p hp ↦
    annElem_N_piece_eq_bot hI' hM hregM hh_M hd_le hh_hom hM_eq_span hℓ hmv hnzd p hp
  have hA_finR : Module.Finite R (TauCeti.annElemObj N_obj ℓ hℓ) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have hA_finK : Module.Finite K (TauCeti.annElemObj N_obj ℓ hℓ) :=
    finite_of_piece_eq_bot_ge _ hA_vanish
  have hregN : TauCeti.castelnuovoMumfordReg N_obj ≤
      (((((v + u : ℕ) : ℤ) - 1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
    rw [TauCeti.castelnuovoMumfordReg_eq_max_quot_ann_of_isQuasiRegularElem N_obj ℓ hℓ hA_finK]
    exact max_le hregQ_N (castelnuovoMumfordReg_le_sub_one_of_piece_eq_bot _ hA_vanish)
  refine (castelnuovoMumfordReg_le_max_of_le (isHomogeneous_mul_integerGrade hI' hM) hM
    Ideal.mul_le_right).trans (max_le (hregM.trans (WithTop.coe_le_coe.mpr
      (WithBot.coe_le_coe.mpr (by omega)))) ?_)
  simpa [sub_add_cancel] using castelnuovoMumfordReg_add_one_le N_obj hregN

/-- **Chandler and Conca–Herzog product regularity bound**: if `I` and `M` are homogeneous ideals
of `MvPolynomial (Fin n) K` with `reg I ≤ v` and `reg M ≤ u`, and there exists a linear form `ℓ`
such that `R ⧸ (I + ⟨ℓ⟩)` (`TauCeti.quotByElemObj (Ideal.quotientObj I hI) ℓ hℓ`) is
finite-dimensional over `K`, then `Ideal.castelnuovoMumfordReg (I * M) ≤ v + u`. -/
theorem castelnuovoMumfordReg_mul_le_of_exists_quotByElem_finite {n v u : ℕ}
    {I M : Ideal (MvPolynomial (Fin n) K)}
    (hI : I.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n))
    (hM : M.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n))
    (hregI : Ideal.castelnuovoMumfordReg I hI ≤ (((v : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)))
    (hregM : Ideal.castelnuovoMumfordReg M hM ≤ (((u : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)))
    (hfin : ∃ ℓ : MvPolynomial (Fin n) K, ∃ hℓ : ℓ ∈ TauCeti.mvPolynomialIntegerGrade K n 1,
      Module.Finite K (TauCeti.quotByElemObj (Ideal.quotientObj I hI) ℓ hℓ))
    (hIM : (I * M).IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n)) :
    Ideal.castelnuovoMumfordReg (I * M) hIM ≤
      ((((v + u : ℕ) : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
  classical
  let R := MvPolynomial (Fin n) K
  by_cases hIbot : I = ⊥
  · subst hIbot
    have hbot_eq : (⊥ : Ideal R) * M = ⊥ := by simp
    have hbot_hom : (⊥ : Ideal R).IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n) := hI
    let e : GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) ((⊥ : Ideal R) * M) hIM
        ≅ GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) ⊥ hbot_hom :=
      GradedModuleCat.isoMk (LinearEquiv.ofEq _ _ hbot_eq) fun _ _ ↦ by
        rw [GradedModuleCat.mem_ofIdeal_piece_iff, GradedModuleCat.mem_ofIdeal_piece_iff]; rfl
    rw [Ideal.castelnuovoMumfordReg_def, TauCeti.castelnuovoMumfordReg_eq_of_iso e,
      ← Ideal.castelnuovoMumfordReg_def, Ideal.castelnuovoMumfordReg_bot]
    exact bot_le
  by_cases hItop : I = ⊤
  · subst hItop
    have htop_eq : (⊤ : Ideal R) * M = M := by simp
    let e : GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) ((⊤ : Ideal R) * M) hIM
        ≅ GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) M hM :=
      GradedModuleCat.isoMk (LinearEquiv.ofEq _ _ htop_eq) fun _ _ ↦ by
        rw [GradedModuleCat.mem_ofIdeal_piece_iff, GradedModuleCat.mem_ofIdeal_piece_iff]; rfl
    rw [Ideal.castelnuovoMumfordReg_def, TauCeti.castelnuovoMumfordReg_eq_of_iso e,
      ← Ideal.castelnuovoMumfordReg_def]
    exact hregM.trans (WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr (by omega)))
  obtain ⟨ℓ, hℓ, hQ_fin⟩ := hfin
  have hIℓ_hom := isHomogeneous_sup_integerGrade hI (isHomogeneous_span_singleton_integerGrade hℓ)
  let eQ := quotByElemIsoQuotientSup I hI ℓ hℓ
  have hQsup_fin : Module.Finite K (Ideal.quotientObj (I ⊔ Ideal.span {ℓ}) hIℓ_hom) :=
    Module.Finite.of_surjective (eQ.hom.hom.restrictScalars K)
      ((GradedModuleCat.epi_iff_surjective eQ.hom).mp inferInstance)
  let D : ℕ :=
    ((Ideal.quotientObj (I ⊔ Ideal.span {ℓ}) hIℓ_hom).grading.finite_piece_ne_bot.toFinset.sup
      fun p : ℤ ↦ (max p 0).toNat) + 1
  have hmD : MvPolynomial.idealOfVars (Fin n) K ^ D ≤ I ⊔ Ideal.span {ℓ} :=
    idealOfVars_pow_le_of_quotient_piece_eq_bot hIℓ_hom fun p hp ↦ by_contra fun hne ↦ by
      have hle := Finset.le_sup (f := fun q : ℤ ↦ (max q 0).toNat)
        ((Ideal.quotientObj (I ⊔ Ideal.span {ℓ})
          hIℓ_hom).grading.finite_piece_ne_bot.mem_toFinset.mpr
          hne)
      omega
  have : Module.Finite R (Ideal.quotientObj I hI) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R I).toLinearMap Ideal.Quotient.mk_surjective
  have hqr_I : TauCeti.IsQuasiRegularElem (Ideal.quotientObj I hI) ℓ hℓ := by
    have : Module.Finite R (TauCeti.annElemObj (Ideal.quotientObj I hI) ℓ hℓ) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    refine finite_of_ann_pow_idealOfVars _ (S := D) fun m hm x ↦ Subtype.ext ?_
    obtain ⟨a, haI, b, hbℓ, hab⟩ := Submodule.mem_sup.mp (hmD hm)
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hbℓ
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective x.1
    have hℓg : ℓ * g ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
      have hx0 : ℓ • x.1 = 0 := x.2; rwa [← hg] at hx0)
    change m • x.1 = 0; rw [← hg, ← hab]
    change Ideal.Quotient.mk I ((a + ℓ * c) * g) = 0
    rw [show (a + ℓ * c) * g = a * g + c * (ℓ * g) by ring]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (I.add_mem (I.mul_mem_right g haI)
      (I.mul_mem_left c hℓg))
  have hregQ : TauCeti.castelnuovoMumfordReg (Ideal.quotientObj I hI) ≤
      (((v - 1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
    rw [Ideal.castelnuovoMumfordReg_eq_quotient_add_one I hI hIbot hItop] at hregI
    cases hQ : TauCeti.castelnuovoMumfordReg (Ideal.quotientObj I hI) with
    | top => rw [hQ] at hregI; simp at hregI
    | coe rQ =>
      cases rQ with
      | bot => exact bot_le
      | coe zQ =>
        rw [hQ] at hregI
        have hz : zQ + 1 ≤ (v : ℤ) := WithBot.coe_le_coe.mp (WithTop.coe_le_coe.mp hregI)
        exact WithTop.coe_le_coe.mpr (WithBot.coe_le_coe.mpr (by omega))
  have hregQ_Iℓ : TauCeti.castelnuovoMumfordReg (Ideal.quotientObj (I ⊔ Ideal.span {ℓ}) hIℓ_hom) ≤
      (((v - 1 : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
    have hmax := TauCeti.castelnuovoMumfordReg_eq_max_quot_ann_of_isQuasiRegularElem
      (Ideal.quotientObj I hI) ℓ hℓ hqr_I
    rw [← TauCeti.castelnuovoMumfordReg_eq_of_iso eQ]
    exact (le_max_left _ _).trans (hmax ▸ hregQ)
  have hmv_I : MvPolynomial.idealOfVars (Fin n) K ^ v ≤ I ⊔ Ideal.span {ℓ} :=
    idealOfVars_pow_le_of_quotient_piece_eq_bot hIℓ_hom fun p hp ↦ by_contra fun hne ↦ by
      rw [TauCeti.castelnuovoMumfordReg_eq_maxDeg_of_finite _, WithTop.coe_le_coe] at hregQ_Iℓ
      have hle := (Finset.le_sup (f := fun d : ℤ ↦ (d : WithBot ℤ))
        ((Ideal.quotientObj (I ⊔ Ideal.span {ℓ})
          hIℓ_hom).grading.finite_piece_ne_bot.mem_toFinset.mpr
          hne)).trans hregQ_Iℓ
      rw [WithBot.coe_le_coe] at hle; omega
  let I' := idealSat I
  have hI' := isHomogeneous_idealSat hI
  have hnzd_I' : ∀ g : R, ℓ * g ∈ I' → g ∈ I' := by
    rintro g ⟨s, hs⟩
    refine ⟨v + s, fun m hm ↦ ?_⟩
    rw [pow_add] at hm
    refine Submodule.mul_induction_on hm (fun a ha b hb ↦ ?_)
      (fun _ _ ha hb ↦ by rw [add_mul]; exact I.add_mem ha hb)
    obtain ⟨q, hqI, c, hcℓ, hqc⟩ := Submodule.mem_sup.mp (hmv_I ha)
    obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton.mp hcℓ
    rw [← hqc, add_mul, add_mul]
    refine I.add_mem (I.mul_mem_right g (I.mul_mem_right b hqI)) ?_
    rw [show ℓ * c' * b * g = c' * (b * (ℓ * g)) by ring]
    exact I.mul_mem_left c' (hs b hb)
  have hreg_I'M := reg_mul_le_of_saturated_nzd hI' hM hregM hℓ
    (hmv_I.trans (sup_le_sup_right (le_idealSat I) _)) hnzd_I'
  let I'M_obj := GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) (I' * M)
    (isHomogeneous_mul_integerGrade hI' hM)
  let W : Submodule R I'M_obj :=
    Submodule.comap ((I' * M : Ideal R) : Submodule R R).subtype (I * M : Submodule R R)
  have hW_hom : DirectSum.SetLike.IsHomogeneous I'M_obj.grading.piece W := fun p x hx ↦ by
    change ((DirectSum.decompose I'M_obj.grading.piece x p : I'M_obj) : R) ∈ I * M
    rw [ofIdeal_decompose_coe (isHomogeneous_mul_integerGrade hI' hM) p x]
    exact hIM p hx
  let Q_obj := quotGradedObj I'M_obj W hW_hom
  have hQ_vanish : ∀ p : ℤ, ((v + u : ℕ) : ℤ) ≤ p → Q_obj.grading.piece p = ⊥ := by
    intro p hp; rw [Submodule.eq_bot_iff]; intro y hy
    obtain ⟨x, hx, rfl⟩ := (InternalGrading.mem_quotient_piece_iff ..).mp hy
    obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ p)
    have hx_hom : x.1.IsHomogeneous d := by
      rwa [GradedModuleCat.mem_ofIdeal_piece_iff, TauCeti.mvPolynomialIntegerGrade_natCast,
        MvPolynomial.mem_homogeneousSubmodule] at hx
    have hcomp_in : ∀ z ∈ I' * M, MvPolynomial.homogeneousComponent d z ∈ I * M := fun z hz ↦
      Submodule.mul_induction_on hz
        (fun a haI' b hbM ↦ by
          rw [eq_span_le_deg_of_castelnuovoMumfordReg_le hM hregM] at hbM
          revert a
          refine Submodule.span_induction
            (p := fun b _ ↦ ∀ a ∈ I', MvPolynomial.homogeneousComponent d (a * b) ∈ I * M)
            ?_ (fun _ _ ↦ by simp)
            (fun _ _ _ _ hb₁ hb₂ a haI' ↦ by
              rw [mul_add, map_add]; exact (I * M).add_mem (hb₁ a haI') (hb₂ a haI'))
            (fun r _ _ hb_ind a haI' ↦ by
              rw [smul_eq_mul, ← mul_assoc]; exact hb_ind (a * r) (I'.mul_mem_right r haI')) hbM
          rintro g ⟨hgM, q, hqu, hghom⟩ a haI'
          rw [homogeneousComponent_mul_of_isHomogeneous a g hghom (by omega)]
          let _ := MvPolynomial.gradedAlgebra (σ := Fin n) (R := K)
          exact Ideal.mul_mem_mul (idealSat_eq_of_castelnuovoMumfordReg_le hI hIbot hItop hregI
            (by omega) (MvPolynomial.homogeneousComponent_mem_of_mem
              (isHomogeneous_mvPolynomialIntegerGrade_iff.mp hI') haI' (d - q))
            (MvPolynomial.homogeneousComponent_isHomogeneous (d - q) a)) hgM)
        (fun _ _ hz₁ hz₂ ↦ by rw [map_add]; exact (I * M).add_mem hz₁ hz₂)
    exact (Submodule.mem_bot K).mpr ((Submodule.Quotient.mk_eq_zero W).mpr (by
      change x.1 ∈ I * M
      rw [← MvPolynomial.homogeneousComponent_eq_self hx_hom]
      exact hcomp_in x.1 x.2))
  have hQ_finR : Module.Finite R Q_obj :=
    Module.Finite.of_surjective (Submodule.mkQ W) (Submodule.mkQ_surjective W)
  have hQ_finK : Module.Finite K Q_obj := finite_of_piece_eq_bot_ge Q_obj hQ_vanish
  have hregQ_obj := castelnuovoMumfordReg_le_sub_one_of_piece_eq_bot Q_obj hQ_vanish
  refine (castelnuovoMumfordReg_le_max_of_le hIM (isHomogeneous_mul_integerGrade hI' hM)
    (Ideal.mul_mono_left (le_idealSat I))).trans (max_le hreg_I'M ?_)
  simpa [sub_add_cancel] using castelnuovoMumfordReg_add_one_le Q_obj hregQ_obj

/-- **Conca–Herzog regularity bound for powers of ideals in dimension at most one**: if `J` is a
homogeneous ideal of `MvPolynomial (Fin n) K` with `reg J ≤ w` admitting a linear form `ℓ` such
that `R ⧸ (J + ⟨ℓ⟩)` is finite-dimensional over `K`, then `reg (J ^ r) ≤ r * w` for every
`r ≥ 1`. -/
theorem castelnuovoMumfordReg_pow_le_of_exists_quasiRegular {n w : ℕ}
    {J : Ideal (MvPolynomial (Fin n) K)}
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n))
    (hreg : Ideal.castelnuovoMumfordReg J hJ ≤ (((w : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)))
    (hfin : ∃ ℓ : MvPolynomial (Fin n) K, ∃ hℓ : ℓ ∈ TauCeti.mvPolynomialIntegerGrade K n 1,
      Module.Finite K (TauCeti.quotByElemObj (Ideal.quotientObj J hJ) ℓ hℓ))
    (r : ℕ) (hr : 1 ≤ r)
    (hJr : (J ^ r).IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K n)) :
    Ideal.castelnuovoMumfordReg (J ^ r) hJr ≤
      ((((r * w : ℕ) : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  induction k with
  | zero =>
    let e : GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) (J ^ (0 + 1)) hJr ≅
        GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) J hJ :=
      GradedModuleCat.isoMk (LinearEquiv.ofEq _ _ (by simp)) fun _ _ ↦ by
        rw [GradedModuleCat.mem_ofIdeal_piece_iff, GradedModuleCat.mem_ofIdeal_piece_iff]; rfl
    rw [Ideal.castelnuovoMumfordReg_def, TauCeti.castelnuovoMumfordReg_eq_of_iso e,
      ← Ideal.castelnuovoMumfordReg_def]
    simpa using hreg
  | succ k ih =>
    have hJk := isHomogeneous_pow_mvPolynomialIntegerGrade hJ (k + 1)
    have hmul_hom := isHomogeneous_mul_integerGrade hJ hJk
    let e : GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) (J ^ (k + 1 + 1)) hJr ≅
        GradedModuleCat.ofIdeal (TauCeti.mvPolynomialIntegerGrade K n) (J * J ^ (k + 1)) hmul_hom :=
      GradedModuleCat.isoMk (LinearEquiv.ofEq _ _ (pow_succ' J (k + 1))) fun _ _ ↦ by
        rw [GradedModuleCat.mem_ofIdeal_piece_iff, GradedModuleCat.mem_ofIdeal_piece_iff]; rfl
    rw [Ideal.castelnuovoMumfordReg_def, TauCeti.castelnuovoMumfordReg_eq_of_iso e,
      ← Ideal.castelnuovoMumfordReg_def]
    have hmul_le := castelnuovoMumfordReg_mul_le_of_exists_quotByElem_finite hJ hJk hreg
      (ih (by omega) hJk) hfin hmul_hom
    rwa [show w + (k + 1) * w = (k + 1 + 1) * w by ring] at hmul_le

section ProjectivePoints

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem exists_linearForm_not_vanishing_on_points [Infinite K] {N : ℕ}
    (X : Finset (Projectivization K (Fin (N + 1) → K))) :
    ∃ ℓ : MvPolynomial (Fin (N + 1)) K,
      ℓ ∈ TauCeti.mvPolynomialIntegerGrade K (N + 1) 1 ∧
      ∀ P ∈ X, MvPolynomial.eval P.rep ℓ ≠ 0 := by
  classical
  let poly : Projectivization K (Fin (N + 1) → K) → Polynomial K :=
    fun P ↦ ∑ i : Fin (N + 1), Polynomial.C (P.rep i) * Polynomial.X ^ (i : ℕ)
  have hpoly_ne (P : Projectivization K (Fin (N + 1) → K)) : poly P ≠ 0 := fun h0 ↦
    P.rep_ne_zero (funext fun i ↦ by
      have hc := congrArg (Polynomial.lcoeff K (i : ℕ)) h0
      simp only [poly, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, map_zero] at hc
      rw [Finset.sum_eq_single i] at hc
      · simpa using hc
      · intro j _ hji
        rw [ite_eq_right fun h ↦ absurd (Fin.ext h.symm) hji]
      · exact fun h ↦ absurd (Finset.mem_univ i) h)
  let prodPoly : Polynomial K := ∏ P ∈ X, poly P
  have hprod_ne : prodPoly ≠ 0 := Finset.prod_ne_zero_iff.mpr fun P _ ↦ hpoly_ne P
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset prodPoly.roots.toFinset
  have heval_prod : prodPoly.eval t ≠ 0 := fun h0 ↦
    ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hprod_ne).mpr h0))
  let ℓ : MvPolynomial (Fin (N + 1)) K :=
    ∑ i : Fin (N + 1), MvPolynomial.C (t ^ (i : ℕ)) * MvPolynomial.X i
  refine ⟨ℓ, Submodule.sum_mem _ fun i _ ↦ ?_, fun P hPX h0 ↦ heval_prod ?_⟩
  · rw [← MvPolynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (TauCeti.X_mem_mvPolynomialIntegerGrade_one K (N + 1) i)
  · have hev : MvPolynomial.eval P.rep ℓ = (poly P).eval t := by
      have heval_sum : (poly P).eval t = ∑ i : Fin (N + 1),
          (Polynomial.C (P.rep i) * Polynomial.X ^ (i : ℕ)).eval t :=
        map_sum (Polynomial.evalRingHom t) _ Finset.univ
      rw [heval_sum]
      simp only [ℓ, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [show prodPoly = ∏ Q ∈ X, poly Q from rfl, Polynomial.eval_prod]
    exact Finset.prod_eq_zero hPX (hev ▸ h0)

/-- If `ℓ` is a homogeneous linear form nonvanishing at a representative `P.rep` of a projective
point `P : Projectivization K (Fin (N + 1) → K)`, then `MvPolynomial.idealOfVars (Fin (N + 1)) K`
is contained in `(MvPolynomial.projPointIdeal P).toIdeal ⊔ Ideal.span {ℓ}`. -/
theorem idealOfVars_le_projPointIdeal_sup_span {N : ℕ}
    {P : Projectivization K (Fin (N + 1) → K)} {ℓ : MvPolynomial (Fin (N + 1)) K}
    (hℓ : ℓ.IsHomogeneous 1) (hP : MvPolynomial.eval P.rep ℓ ≠ 0) :
    MvPolynomial.idealOfVars (Fin (N + 1)) K ≤ (MvPolynomial.projPointIdeal P).toIdeal ⊔
      Ideal.span {ℓ} := by
  rw [MvPolynomial.idealOfVars, Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  let c : K := P.rep i / MvPolynomial.eval P.rep ℓ
  have hmem_P : MvPolynomial.X i - MvPolynomial.C c * ℓ ∈
      (MvPolynomial.projPointIdeal P).toIdeal := by
    rw [HomogeneousIdeal.mem_iff, MvPolynomial.mem_projPointIdeal_iff_of_isHomogeneous
      P.rep_ne_zero P.mk_rep ((MvPolynomial.isHomogeneous_X K i).sub (hℓ.C_mul c))]
    simp only [map_sub, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, c]
    rw [div_mul_cancel₀ _ hP, sub_self]
  rw [show (MvPolynomial.X i : MvPolynomial (Fin (N + 1)) K) =
    (MvPolynomial.X i - MvPolynomial.C c * ℓ) + MvPolynomial.C c * ℓ by ring]
  exact Ideal.add_mem _ (Ideal.mem_sup_left hmem_P)
    (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)))

private theorem pow_le_pow_sup_span {R : Type*} [CommRing R] {A B L : Ideal R}
    (h : A ≤ B ⊔ L) (c : ℕ) : A ^ c ≤ B ^ c ⊔ L := by
  induction c with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    refine (Ideal.mul_mono ih h).trans (Ideal.mul_le.mpr fun x hx y hy ↦ ?_)
    obtain ⟨b₁, hb₁, l₁, hl₁, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨b₂, hb₂, l₂, hl₂, rfl⟩ := Submodule.mem_sup.mp hy
    rw [show (b₁ + l₁) * (b₂ + l₂) = b₁ * b₂ + (b₁ * l₂ + l₁ * b₂ + l₁ * l₂) by ring]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_mul hb₁ hb₂))
      (Ideal.mem_sup_right (L.add_mem (L.add_mem (L.mul_mem_left b₁ hl₂) (L.mul_mem_right b₂ hl₁))
        (L.mul_mem_left l₁ hl₂)))

private theorem idealOfVars_pow_le_projPointsIdeal_symbolic_sup_span {N c : ℕ}
    (X : Finset (Projectivization K (Fin (N + 1) → K))) {ℓ : MvPolynomial (Fin (N + 1)) K}
    (hℓ : ℓ.IsHomogeneous 1) (hX : ∀ P ∈ X, MvPolynomial.eval P.rep ℓ ≠ 0) :
    MvPolynomial.idealOfVars (Fin (N + 1)) K ^ (X.card * c) ≤
      ((MvPolynomial.projPointsIdeal
        (X : Set (Projectivization K (Fin (N + 1) → K)))).toIdeal).minimalSymbolicPow c ⊔
        Ideal.span {ℓ} := by
  classical
  have hprod : MvPolynomial.idealOfVars (Fin (N + 1)) K ^ (X.card * c) ≤
      (∏ P ∈ X, (MvPolynomial.projPointIdeal P).toIdeal ^ c) ⊔ Ideal.span {ℓ} := by
    induction X using Finset.induction_on with
    | empty => simp
    | @insert P S hPS ih =>
      rw [Finset.card_insert_of_notMem hPS, Nat.add_mul, Nat.one_mul, pow_add,
        Finset.prod_insert hPS]
      have hP := pow_le_pow_sup_span (idealOfVars_le_projPointIdeal_sup_span hℓ
        (hX P (Finset.mem_insert_self P S))) c
      refine (Ideal.mul_mono (ih fun Q hQ ↦ hX Q (Finset.mem_insert_of_mem hQ)) hP).trans
        (Ideal.mul_le.mpr fun x hx y hy ↦ ?_)
      obtain ⟨b₁, hb₁, l₁, hl₁, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨b₂, hb₂, l₂, hl₂, rfl⟩ := Submodule.mem_sup.mp hy
      rw [show (b₁ + l₁) * (b₂ + l₂) = b₂ * b₁ + (b₁ * l₂ + l₁ * b₂ + l₁ * l₂) by ring]
      exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_mul hb₂ hb₁))
        (Ideal.mem_sup_right (Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ b₁ hl₂)
          (Ideal.mul_mem_right b₂ _ hl₁)) (Ideal.mul_mem_left _ l₁ hl₂)))
  have hmem_sym : (∏ P ∈ X, (MvPolynomial.projPointIdeal P).toIdeal ^ c) ≤
      ((MvPolynomial.projPointsIdeal
        (X : Set (Projectivization K (Fin (N + 1) → K)))).toIdeal).minimalSymbolicPow c := by
    rw [MvPolynomial.minimalSymbolicPow_projPointsIdeal]
    refine le_iInf fun P ↦ le_iInf fun hPX ↦ ?_
    have hmul := Finset.mul_prod_erase X (fun Q ↦ (MvPolynomial.projPointIdeal Q).toIdeal ^ c) hPX
    rw [← hmul]
    exact Ideal.mul_le.mpr fun _ ha _ _ ↦ Ideal.mul_mem_right _ _ ha
  exact hprod.trans (sup_le_sup_right hmem_sym _)

/-- **Conca–Herzog regularity bound for powers of ideals containing a point-set symbolic power**:
over an infinite field `K`, if `J` is a homogeneous ideal of `MvPolynomial (Fin (N + 1)) K` with
`reg J ≤ w` containing `((MvPolynomial.projPointsIdeal X).toIdeal).minimalSymbolicPow c` for some
`c ≥ 1`, then `reg (J ^ r) ≤ r * w` for every `r ≥ 1`. -/
theorem castelnuovoMumfordReg_pow_le_of_projPointsIdeal_le [Infinite K] {N w : ℕ}
    {X : Finset (Projectivization K (Fin (N + 1) → K))}
    {J : Ideal (MvPolynomial (Fin (N + 1)) K)}
    (hJ : J.IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K (N + 1)))
    (hreg : Ideal.castelnuovoMumfordReg J hJ ≤ (((w : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)))
    (hJ_rad : ∃ c : ℕ, 1 ≤ c ∧
      ((MvPolynomial.projPointsIdeal
        (X : Set (Projectivization K (Fin (N + 1) → K)))).toIdeal).minimalSymbolicPow c ≤ J)
    (r : ℕ) (hr : 1 ≤ r)
    (hJr : (J ^ r).IsHomogeneous (TauCeti.mvPolynomialIntegerGrade K (N + 1))) :
    Ideal.castelnuovoMumfordReg (J ^ r) hJr ≤
      ((((r * w : ℕ) : ℤ) : WithBot ℤ) : WithTop (WithBot ℤ)) := by
  obtain ⟨c, _, hc_le⟩ := hJ_rad
  obtain ⟨ℓ, hℓ, hℓ_ne⟩ := exists_linearForm_not_vanishing_on_points X
  have hℓ_hom : ℓ.IsHomogeneous 1 := by
    have h1 := hℓ
    rwa [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, TauCeti.mvPolynomialIntegerGrade_natCast,
      MvPolynomial.mem_homogeneousSubmodule] at h1
  have hm_le : MvPolynomial.idealOfVars (Fin (N + 1)) K ^ (X.card * c) ≤ J ⊔ Ideal.span {ℓ} :=
    (idealOfVars_pow_le_projPointsIdeal_symbolic_sup_span X hℓ_hom hℓ_ne).trans
      (sup_le_sup_right hc_le _)
  have hJℓ_hom := isHomogeneous_sup_integerGrade hJ (isHomogeneous_span_singleton_integerGrade hℓ)
  have hQsup_finR : Module.Finite (MvPolynomial (Fin (N + 1)) K)
      (Ideal.quotientObj (J ⊔ Ideal.span {ℓ}) hJℓ_hom) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ _ _).toLinearMap Ideal.Quotient.mk_surjective
  have hQsup_finK : Module.Finite K (Ideal.quotientObj (J ⊔ Ideal.span {ℓ}) hJℓ_hom) :=
    finite_of_piece_eq_bot_ge _
      (quotientObj_piece_eq_bot_of_idealOfVars_pow_le hJℓ_hom hm_le)
  let eQ := quotByElemIsoQuotientSup J hJ ℓ hℓ
  have hQ_finK : Module.Finite K (TauCeti.quotByElemObj (Ideal.quotientObj J hJ) ℓ hℓ) :=
    Module.Finite.of_surjective (eQ.inv.hom.restrictScalars K)
      ((GradedModuleCat.epi_iff_surjective eQ.inv).mp inferInstance)
  exact castelnuovoMumfordReg_pow_le_of_exists_quasiRegular hJ hreg ⟨ℓ, hℓ, hQ_finK⟩ r hr hJr

end ProjectivePoints

end ConcaHerzogPowers
end Ideal

end
