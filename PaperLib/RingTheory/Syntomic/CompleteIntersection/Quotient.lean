module

public import PaperLib.RingTheory.Syntomic.CompleteIntersection.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.RingTheory.Syntomic.StandardSyntomic

import PaperLib.RingTheory.Syntomic.CompleteIntersection.MiracleFlatness
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import TauCeti.Algebra.Regular.SMul

/-!
# Fibrewise Regular Quotients, Monic Quotients, and Dual Numbers

This module develops stability of standard syntomic algebras under cutting by fibrewise weakly
regular sequences, together with monic polynomial quotients and dual-number algebras:

1. **Single-element and finite-sequence fibrewise regular quotients**
   (`TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.quotient_span_singleton`,
   `TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.quotient_span_range`): cutting a standard
   syntomic `R`-algebra of relative dimension `n + c` by `c` elements whose images form a weakly
   regular sequence on every prime fibre `p.Fiber S` yields a standard syntomic algebra of relative
   dimension `n`.
2. **Monic polynomial quotients and `AdjoinRoot`**
   (`Polynomial.Monic.isStandardSyntomicOfRelativeDimension_quotient`,
   `Polynomial.Monic.isStandardSyntomicOfRelativeDimension_adjoinRoot`): for any commutative ring
   `R` and monic polynomial `g : Polynomial R`, both `Polynomial R ⧸ Ideal.span {g}` and
   `AdjoinRoot g` are standard syntomic of relative dimension `0` over `R`.
3. **Dual numbers** (`TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.dualNumber`,
   `Algebra.IsRelativeCompleteIntersection.dualNumber`): over any commutative ring `R`,
   `DualNumber R` is standard syntomic and a relative global complete intersection of relative
   dimension `0`.

## Main declarations

- `TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.quotient_span_singleton`
- `TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.quotient_span_range`
- `Polynomial.Monic.isStandardSyntomicOfRelativeDimension_quotient`
- `Polynomial.Monic.isStandardSyntomicOfRelativeDimension_adjoinRoot`
- `TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.dualNumber`
- `Algebra.IsRelativeCompleteIntersection.dualNumber`
-/

public section

open TensorProduct RingTheory.Sequence
open scoped Pointwise

namespace TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension

private lemma le_natCast_of_add_one_le_add_one {a : WithBot ℕ∞} {n : ℕ}
    (h : a + 1 ≤ (n : WithBot ℕ∞) + 1) : a ≤ n := by
  rcases a with _ | (_ | k)
  · exact bot_le
  · exfalso
    change ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ ((n + 1 : ℕ) : WithBot ℕ∞) at h
    exact ENat.natCast_ne_top (n + 1) (top_le_iff.mp (WithBot.coe_le_coe.mp h))
  · change ((k + 1 : ℕ) : WithBot ℕ∞) ≤ ((n + 1 : ℕ) : WithBot ℕ∞) at h
    exact WithBot.coe_le_coe.mpr
      (Nat.cast_le.mpr (Nat.succ_le_succ_iff.mp (Nat.cast_le.mp (WithBot.coe_le_coe.mp h))))

private noncomputable def tensorQuotientSpanSingletonAlgEquiv (R : Type*) {S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (A : Type*) [CommRing A] [Algebra R A] (f : S) :
    A ⊗[R] (S ⧸ Ideal.span {f}) ≃ₐ[A] (A ⊗[R] S) ⧸ Ideal.span {(1 : A) ⊗ₜ[R] f} :=
  (Algebra.TensorProduct.tensorQuotientEquiv (R := R) A S A (Ideal.span {f})).trans
    (Ideal.quotientEquivAlgOfEq A (by rw [Ideal.map_span, Set.image_singleton]; rfl))

private lemma tensorQuotientSpanSingletonAlgEquiv_one_tmul_mk (R : Type*) {S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (A : Type*) [CommRing A] [Algebra R A] (f s : S) :
    tensorQuotientSpanSingletonAlgEquiv R A f
        ((1 : A) ⊗ₜ[R] Ideal.Quotient.mk (Ideal.span {f}) s) =
      Ideal.Quotient.mk (Ideal.span {(1 : A) ⊗ₜ[R] f}) ((1 : A) ⊗ₜ[R] s) := by
  simp [tensorQuotientSpanSingletonAlgEquiv]

private noncomputable def presentationQuotientSpanSingleton {R S ι σ : Type*} [CommRing R]
    [CommRing S] [Algebra R S] (P : _root_.Algebra.Presentation R S ι σ) (f : S) :
    _root_.Algebra.Presentation R (S ⧸ Ideal.span {f}) ι (Option σ) where
  val i := Ideal.Quotient.mk (Ideal.span {f}) (P.val i)
  σ' q := P.σ (Function.surjInv Ideal.Quotient.mk_surjective q)
  aeval_val_σ' q := by
    have hcomp : MvPolynomial.aeval (fun i ↦ Ideal.Quotient.mk (Ideal.span {f}) (P.val i)) =
        (Ideal.Quotient.mkₐ R (Ideal.span {f})).comp (MvPolynomial.aeval P.val) := by ext i; simp
    rw [DFunLike.congr_fun hcomp, AlgHom.comp_apply, P.aeval_val_σ, Ideal.Quotient.mkₐ_eq_mk,
      Function.surjInv_eq Ideal.Quotient.mk_surjective q]
  relation o := o.elim (P.σ f) P.relation
  span_range_relation_eq_ker := by
    have hcomp (g : MvPolynomial ι R) :
        MvPolynomial.aeval (fun i ↦ Ideal.Quotient.mk (Ideal.span {f}) (P.val i)) g =
          Ideal.Quotient.mk (Ideal.span {f}) (MvPolynomial.aeval P.val g) := by
      have heq : MvPolynomial.aeval (fun i ↦ Ideal.Quotient.mk (Ideal.span {f}) (P.val i)) =
          (Ideal.Quotient.mkₐ R (Ideal.span {f})).comp (MvPolynomial.aeval P.val) := by ext i; simp
      exact DFunLike.congr_fun heq g
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro g ⟨o, rfl⟩
      change MvPolynomial.aeval (fun i ↦ Ideal.Quotient.mk (Ideal.span {f}) (P.val i)) _ = 0
      rw [hcomp, Ideal.Quotient.eq_zero_iff_mem]
      cases o with
      | none => simp
      | some j => simp
    · intro g hg
      change MvPolynomial.aeval (fun i ↦ Ideal.Quotient.mk (Ideal.span {f}) (P.val i)) g = 0 at hg
      rw [hcomp, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hg
      obtain ⟨c, hc⟩ := hg
      have hdiff : g - P.σ c * P.σ f ∈ P.ker := by
        rw [_root_.Algebra.Generators.ker_eq_ker_aeval_val, RingHom.mem_ker, map_sub, map_mul,
          P.aeval_val_σ, P.aeval_val_σ, hc, sub_self]
      rw [← P.span_range_relation_eq_ker] at hdiff
      have hsub_rel : Ideal.span (Set.range P.relation) ≤
          Ideal.span (Set.range fun o : Option σ ↦ o.elim (P.σ f) P.relation) :=
        Ideal.span_mono fun x ⟨j, hj⟩ ↦ ⟨some j, hj⟩
      have hnone : P.σ f ∈
          Ideal.span (Set.range fun o : Option σ ↦ o.elim (P.σ f) P.relation) :=
        Ideal.subset_span ⟨none, rfl⟩
      simpa only [sub_add_cancel] using
        Ideal.add_mem _ (hsub_rel hdiff) (Ideal.mul_mem_left _ (P.σ c) hnone)

/-- If `S` is standard syntomic of relative dimension `n + 1` over `R` and `f : S` becomes a
nonzerodivisor `(1 : p.ResidueField) ⊗ₜ[R] f` on every prime fibre `p.Fiber S`, then
`S ⧸ Ideal.span {f}` is standard syntomic of relative dimension `n` over `R`. -/
theorem quotient_span_singleton {n : ℕ} {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [hS : IsStandardSyntomicOfRelativeDimension (n + 1) R S] {f : S}
    (hf : ∀ (p : Ideal R) [p.IsPrime], IsSMulRegular (p.Fiber S) ((1 : p.ResidueField) ⊗ₜ[R] f)) :
    IsStandardSyntomicOfRelativeDimension n R (S ⧸ Ideal.span {f}) := by
  classical
  obtain ⟨ι, σ, _, _, P, hP⟩ := hS.exists_presentation
  let : Fintype σ := Fintype.ofFinite σ
  have hcard : Nat.card ι = n + Nat.card (Option σ) := by rw [Finite.card_option]; omega
  let Pq := presentationQuotientSpanSingleton P f
  refine Pq.isStandardSyntomicOfRelativeDimension_of_ringKrullDim_fiber_le hcard fun p _ ↦ ?_
  let F := p.Fiber S
  let fp : F := (1 : p.ResidueField) ⊗ₜ[R] f
  rw [ringKrullDim_eq_of_ringEquiv
    (tensorQuotientSpanSingletonAlgEquiv R p.ResidueField f).toRingEquiv]
  change ringKrullDim (F ⧸ Ideal.span {fp}) ≤ n
  cases subsingleton_or_nontrivial F with
  | inl _ =>
    have : Subsingleton (F ⧸ Ideal.span {fp}) := inferInstance
    simp [ringKrullDim_eq_bot_of_subsingleton]
  | inr _ =>
    have := hS.finitePresentation
    have : IsNoetherianRing F := _root_.Algebra.FiniteType.isNoetherianRing p.ResidueField F
    have hr : IsSMulRegular F fp := hf p
    have hdrop := Module.supportDim_quotSMulTop_succ_le_of_notMem_minimalPrimes (R := F) (M := F)
      (x := fp) (fun _ ↦ hr.notMem_of_mem_minimalPrimes)
    have hspan_smul : Ideal.span {fp} = (fp • ⊤ : Ideal F) := by
      simp [← Submodule.ideal_span_singleton_smul]
    rw [Module.supportDim_self_eq_ringKrullDim, hS.ringKrullDim_fiber p, Nat.cast_add,
      Nat.cast_one] at hdrop
    rw [← Module.supportDim_quotient_eq_ringKrullDim,
      Module.supportDim_eq_of_equiv (Submodule.quotEquivOfEq _ _ hspan_smul)]
    exact le_natCast_of_add_one_le_add_one hdrop

/-- If `S` is standard syntomic of relative dimension `n + c` over `R` and `f : Fin c → S` maps to
a weakly regular sequence on every prime fibre `p.Fiber S`, then `S ⧸ Ideal.span (Set.range f)` is
standard syntomic of relative dimension `n` over `R`. -/
theorem quotient_span_range {n c : ℕ} {R : Type*} [CommRing R] :
    ∀ {S : Type*} [CommRing S] [Algebra R S]
      [IsStandardSyntomicOfRelativeDimension (n + c) R S] {f : Fin c → S},
      (∀ (p : Ideal R) [p.IsPrime],
        IsWeaklyRegular (p.Fiber S) (List.ofFn fun i ↦ (1 : p.ResidueField) ⊗ₜ[R] f i)) →
      IsStandardSyntomicOfRelativeDimension n R (S ⧸ Ideal.span (Set.range f)) := by
  induction c with
  | zero =>
    intro S _ _ hS f _
    have hS' : IsStandardSyntomicOfRelativeDimension n R S := by simpa using hS
    have hbot : Ideal.span (Set.range f) = (⊥ : Ideal S) := by simp
    exact hS'.of_algEquiv
      ((AlgEquiv.quotientBot R S).symm.trans (Ideal.quotientEquivAlgOfEq R hbot.symm))
  | succ c' ih =>
    intro S _ _ hS f hf
    have hS_succ : IsStandardSyntomicOfRelativeDimension ((n + c') + 1) R S := by
      rwa [Nat.add_assoc]
    have hf0 : ∀ (p : Ideal R) [p.IsPrime],
        IsSMulRegular (p.Fiber S) ((1 : p.ResidueField) ⊗ₜ[R] f 0) := fun p _ ↦ by
      have hcons := hf p
      rw [List.ofFn_succ, isWeaklyRegular_cons_iff] at hcons
      exact hcons.1
    have hS1 : IsStandardSyntomicOfRelativeDimension (n + c') R (S ⧸ Ideal.span {f 0}) :=
      quotient_span_singleton hf0
    let f1 : Fin c' → S ⧸ Ideal.span {f 0} := fun i ↦
      Ideal.Quotient.mk (Ideal.span {f 0}) (f i.succ)
    have hf1 : ∀ (p : Ideal R) [p.IsPrime],
        IsWeaklyRegular (p.Fiber (S ⧸ Ideal.span {f 0}))
          (List.ofFn fun i ↦ (1 : p.ResidueField) ⊗ₜ[R] f1 i) := fun p _ ↦ by
      have hcons := hf p
      rw [List.ofFn_succ, isWeaklyRegular_cons_iff] at hcons
      let F := p.Fiber S
      let fp0 : F := (1 : p.ResidueField) ⊗ₜ[R] f 0
      have hspan_smul : (fp0 • ⊤ : Ideal F) = Ideal.span {fp0} := by
        simp [← Submodule.ideal_span_singleton_smul]
      have hweak_quot : IsWeaklyRegular (F ⧸ Ideal.span {fp0})
          (List.ofFn fun i : Fin c' ↦ (1 : p.ResidueField) ⊗ₜ[R] f i.succ) :=
        ((Submodule.quotEquivOfEq _ _ hspan_smul).isWeaklyRegular_congr _).mp hcons.2
      rw [← isWeaklyRegular_map_algebraMap_iff (F ⧸ Ideal.span {fp0}) (F ⧸ Ideal.span {fp0})]
        at hweak_quot
      let e_fib := (tensorQuotientSpanSingletonAlgEquiv R p.ResidueField (f 0)).toRingEquiv
      refine (e_fib.symm.toAddEquiv.isWeaklyRegular_congr ?_).mp hweak_quot
      rw [List.ofFn_eq_map, List.ofFn_eq_map, List.map_map]
      refine List.forall₂_map_right_iff.mpr (List.forall₂_map_left_iff.mpr ?_)
      refine List.forall₂_same.mpr fun i _ x ↦ ?_
      have hi : e_fib.symm (Ideal.Quotient.mk (Ideal.span {fp0})
            ((1 : p.ResidueField) ⊗ₜ[R] f i.succ)) =
          (1 : p.ResidueField) ⊗ₜ[R] f1 i := by
        rw [RingEquiv.symm_apply_eq]
        exact (tensorQuotientSpanSingletonAlgEquiv_one_tmul_mk R p.ResidueField (f 0)
          (f i.succ)).symm
      change e_fib.symm (Ideal.Quotient.mk (Ideal.span {fp0})
        ((1 : p.ResidueField) ⊗ₜ[R] f i.succ) * x) = _ * e_fib.symm x
      rw [map_mul, hi]
    have h_ih : IsStandardSyntomicOfRelativeDimension n R
        ((S ⧸ Ideal.span {f 0}) ⧸ Ideal.span (Set.range f1)) := ih hf1
    have hmap_span : Ideal.span (Set.range f1) =
        (Ideal.span (Set.range fun i : Fin c' ↦ f i.succ)).map
          (Ideal.Quotient.mk (Ideal.span {f 0})) := by
      rw [Ideal.map_span]; congr 1; ext x; simp [f1]
    have hsup : Ideal.span {f 0} ⊔ Ideal.span (Set.range fun i : Fin c' ↦ f i.succ) =
        Ideal.span (Set.range f) := by
      rw [← Ideal.span_union]; congr 1; ext x
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ, eq_comm]
    exact h_ih.of_algEquiv <|
      (Ideal.quotientEquivAlgOfEq R hmap_span).trans
        ((DoubleQuot.quotQuotEquivQuotSupₐ R (Ideal.span {f 0})
            (Ideal.span (Set.range fun i : Fin c' ↦ f i.succ))).trans
          (Ideal.quotientEquivAlgOfEq R hsup))

end TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension

namespace Polynomial

/-- For any commutative ring `R` and monic polynomial `g : Polynomial R`, the quotient
`Polynomial R ⧸ Ideal.span {g}` is standard syntomic of relative dimension `0` over `R`. -/
theorem Monic.isStandardSyntomicOfRelativeDimension_quotient {R : Type*} [CommRing R]
    {g : Polynomial R} (hg : g.Monic) :
    TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 0 R (Polynomial R ⧸ Ideal.span {g}) := by
  have hpoly : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 1 R (Polynomial R) := by
    have hmv := TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.mvPolynomial R PUnit.{1}
    rw [Nat.card_unique] at hmv
    exact hmv.of_algEquiv (MvPolynomial.uniqueAlgEquiv R PUnit.{1})
  refine TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension.quotient_span_singleton fun p _ ↦ ?_
  let e_poly : p.Fiber (Polynomial R) ≃ₐ[p.ResidueField] Polynomial p.ResidueField :=
    (Algebra.TensorProduct.congr .refl (MvPolynomial.uniqueAlgEquiv R PUnit.{1}).symm).trans
      ((MvPolynomial.algebraTensorAlgEquiv R p.ResidueField).trans
        (MvPolynomial.uniqueAlgEquiv p.ResidueField PUnit.{1}))
  have he_apply : e_poly ((1 : p.ResidueField) ⊗ₜ[R] g) = g.map (algebraMap R p.ResidueField) := by
    let φ₁ : Polynomial R →ₐ[R] Polynomial p.ResidueField :=
      (e_poly.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
    let φ₂ : Polynomial R →ₐ[R] Polynomial p.ResidueField :=
      Polynomial.mapAlgHom (Algebra.ofId R p.ResidueField)
    have hφ : φ₁ = φ₂ := Polynomial.algHom_ext (by simp [φ₁, φ₂, e_poly])
    exact DFunLike.congr_fun hφ g
  have hreg_map : IsSMulRegular (Polynomial p.ResidueField)
      (g.map (algebraMap R p.ResidueField)) :=
    IsSMulRegular.of_ne_zero (hg.map (algebraMap R p.ResidueField)).ne_zero
  rw [← he_apply] at hreg_map
  exact (TauCeti.isSMulRegular_map_iff e_poly.toRingEquiv _).mp hreg_map

/-- For any commutative ring `R` and monic polynomial `g : Polynomial R`, `AdjoinRoot g` is
standard syntomic of relative dimension `0` over `R`. -/
theorem Monic.isStandardSyntomicOfRelativeDimension_adjoinRoot {R : Type*} [CommRing R]
    {g : Polynomial R} (hg : g.Monic) :
    TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension 0 R (AdjoinRoot g) := by
  have hmem : ∀ a ∈ Ideal.span {g}, (AdjoinRoot.mkₐ g) a = 0 := fun _ ha ↦ by
    rw [AdjoinRoot.coe_mkₐ, AdjoinRoot.mk_eq_zero]
    exact Ideal.mem_span_singleton.mp ha
  have heval : g.eval₂ (Algebra.ofId R (Polynomial R ⧸ Ideal.span {g}))
      (Ideal.Quotient.mk (Ideal.span {g}) Polynomial.X) = 0 := by
    have hcomp : Polynomial.aeval (Ideal.Quotient.mk (Ideal.span {g}) Polynomial.X) =
        Ideal.Quotient.mkₐ R (Ideal.span {g}) :=
      Polynomial.algHom_ext (by rw [Polynomial.aeval_X, Ideal.Quotient.mkₐ_eq_mk])
    have h := DFunLike.congr_fun hcomp g
    rw [Polynomial.aeval_def, Ideal.Quotient.mkₐ_eq_mk] at h
    exact (Polynomial.eval₂_congr (RingHom.ext fun _ ↦ rfl) rfl rfl).trans
      (h.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self g)))
  have hliftX : Ideal.Quotient.liftₐ (Ideal.span {g}) (AdjoinRoot.mkₐ g) hmem
      (Ideal.Quotient.mk (Ideal.span {g}) Polynomial.X) = AdjoinRoot.root g := by
    have h := DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp (Ideal.span {g})
      (AdjoinRoot.mkₐ g) hmem) Polynomial.X
    rwa [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, AdjoinRoot.coe_mkₐ, AdjoinRoot.mk_X] at h
  let e : (Polynomial R ⧸ Ideal.span {g}) ≃ₐ[R] AdjoinRoot g :=
    AlgEquiv.ofAlgHom
      (Ideal.Quotient.liftₐ (Ideal.span {g}) (AdjoinRoot.mkₐ g) hmem)
      (AdjoinRoot.liftAlgHom g (Algebra.ofId R _)
        (Ideal.Quotient.mk (Ideal.span {g}) Polynomial.X) heval)
      (AdjoinRoot.algHom_ext (by
        rw [AlgHom.comp_apply, AlgHom.id_apply, AdjoinRoot.liftAlgHom_root, hliftX]))
      (Ideal.Quotient.algHom_ext _ (Polynomial.algHom_ext (by
        rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply,
          Ideal.Quotient.mkₐ_eq_mk, hliftX, AdjoinRoot.liftAlgHom_root])))
  exact hg.isStandardSyntomicOfRelativeDimension_quotient.of_algEquiv e

end Polynomial

namespace TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension

/-- Over every commutative ring `R`, the dual-number algebra `DualNumber R` is standard syntomic of
relative dimension `0`. -/
instance dualNumber (R : Type*) [CommRing R] :
    IsStandardSyntomicOfRelativeDimension 0 R (DualNumber R) := by
  let e : AdjoinRoot (Polynomial.X ^ 2 : Polynomial R) ≃ₐ[R] DualNumber R :=
    AlgEquiv.ofAlgHom
      (AdjoinRoot.liftAlgHom (Polynomial.X ^ 2 : Polynomial R) (Algebra.ofId R (DualNumber R))
        DualNumber.eps (by simp [sq]))
      (DualNumber.lift ⟨(Algebra.ofId R (AdjoinRoot (Polynomial.X ^ 2 : Polynomial R)),
          AdjoinRoot.root (Polynomial.X ^ 2 : Polynomial R)),
        by
          change AdjoinRoot.root (Polynomial.X ^ 2 : Polynomial R) *
            AdjoinRoot.root (Polynomial.X ^ 2 : Polynomial R) = 0
          rw [← sq, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self],
        fun _ ↦ Commute.all _ _⟩)
      (DualNumber.algHom_ext (by simp))
      (AdjoinRoot.algHom_ext (by simp))
  have hmonic : (Polynomial.X ^ 2 : Polynomial R).Monic := Polynomial.monic_X_pow 2
  exact hmonic.isStandardSyntomicOfRelativeDimension_adjoinRoot.of_algEquiv e

end TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension

namespace Algebra.IsRelativeCompleteIntersection

/-- Over every commutative ring `R`, `DualNumber R` is a relative global complete intersection of
relative dimension `0`. -/
instance dualNumber (R : Type*) [CommRing R] :
    IsRelativeCompleteIntersection 0 R (DualNumber R) :=
  (isRelativeCompleteIntersection_iff_isStandardSyntomicOfRelativeDimension 0 R
    (DualNumber R)).mpr inferInstance

end Algebra.IsRelativeCompleteIntersection
