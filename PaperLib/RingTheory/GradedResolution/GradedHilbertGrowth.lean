module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import TauCeti.LinearAlgebra.Graded.ExtendByZero

import PaperLib.Algebra.DirectSum.Homogeneous
import PaperLib.RingTheory.GradedAlgebra.HomogeneousIdeal
import PaperLib.RingTheory.KrullDimension.ModuleSupport
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Support
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Module.GradedModule.Nakayama
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# `ℤ`-Graded Modules, Prime Filtrations, and Hilbert Growth over Polynomial Rings

Foundational results for `ℤ`-graded modules, graded Nakayama splitting for finitely generated
projectives, homogeneous prime filtrations, and Hilbert growth vs. support-dimension bounds over
`MvPolynomial τ K` (`K` a field), proved under standard Lean axioms.

## Main definitions

* `PaperLib.MvPolynomial.gradedZPiece`: standard `ℤ`-grading on `MvPolynomial τ K` extending
  `MvPolynomial.homogeneousSubmodule` by `⊥` in negative degrees, with `SetLike.GradedMonoid`,
  `DirectSum.Decomposition`, and `GradedAlgebra` instances.

## Main results

* `PaperLib.MvPolynomial.exists_graded_surjection_fin_of_finite`,
  `PaperLib.MvPolynomial.exists_linearEquiv_free_of_graded_projective`: homogeneous surjection
  and graded Nakayama splitting for finitely generated projective `ℤ`-graded modules.
* `PaperLib.MvPolynomial.moduleFinite_gradedPiece`,
  `PaperLib.MvPolynomial.ringKrullDim_quotient_le_supportDim`,
  `PaperLib.MvPolynomial.exists_graded_module_prime_filtration`,
  `PaperLib.MvPolynomial.exists_finrank_sum_le_of_supportDim_le`,
  `PaperLib.MvPolynomial.supportDim_le_of_finrank_sum_le`: finite-dimensionality of graded
  pieces, graded prime filtrations, and Hilbert growth vs. support-dimension bounds.

## References

* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8,
  Cambridge University Press, 1986.
* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Cambridge Studies in Advanced Mathematics 39,
  Cambridge University Press, 1993.
-/

public section

open scoped DirectSum

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ## Section 1: `ℤ`-Grading and Graded Nakayama Splitting -/

section ZGrading

variable (K τ : Type*) [CommSemiring K]

/-- Standard `ℤ`-grading on `MvPolynomial τ K`, extending `homogeneousSubmodule` by `⊥`. -/
@[expose] noncomputable def gradedZPiece (d : ℤ) : Submodule K (MvPolynomial τ K) :=
  match d with | Int.ofNat n => MvPolynomial.homogeneousSubmodule τ K n | Int.negSucc _ => ⊥

/-- In nonnegative integer degrees, `gradedZPiece` agrees with `homogeneousSubmodule`. -/
@[simp] theorem gradedZPiece_natCast (n : ℕ) :
    gradedZPiece K τ (n : ℤ) = MvPolynomial.homogeneousSubmodule τ K n := rfl

/-- In negative degrees, `gradedZPiece` vanishes. -/
@[simp] theorem gradedZPiece_of_neg {d : ℤ} (hd : d < 0) : gradedZPiece K τ d = ⊥ := by
  cases d with | ofNat n => exact absurd hd (not_lt.mpr (Int.natCast_nonneg n)) | negSucc _ => rfl

/-- The degree-`0` piece of `MvPolynomial τ K` is the `K`-span of `1`. -/
theorem gradedZPiece_zero :
    gradedZPiece K τ 0 = Submodule.span K {(1 : MvPolynomial τ K)} := by
  change MvPolynomial.homogeneousSubmodule τ K 0 = Submodule.span K {(1 : MvPolynomial τ K)}
  rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.one_eq_span]

/-- An element of `MvPolynomial τ K` has degree `0` iff it is a constant polynomial. -/
theorem mem_gradedZPiece_zero_iff {p : MvPolynomial τ K} :
    p ∈ gradedZPiece K τ 0 ↔ p = C (p.coeff 0) := by
  change p ∈ MvPolynomial.homogeneousSubmodule τ K 0 ↔ p = C (p.coeff 0)
  rw [MvPolynomial.mem_homogeneousSubmodule, ← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
    MvPolynomial.totalDegree_eq_zero_iff_eq_C]

/-- `PaperLib.MvPolynomial.gradedZPiece` equals `TauCeti.Graded.extendByZero` of
`homogeneousSubmodule`. -/
theorem gradedZPiece_eq_extendByZero :
    gradedZPiece K τ = TauCeti.Graded.extendByZero (MvPolynomial.homogeneousSubmodule τ K) := by
  ext d p; rcases lt_or_ge d 0 with hd | hd
  · rw [gradedZPiece_of_neg K τ hd, TauCeti.Graded.extendByZero_of_neg _ hd]
  · lift d to ℕ using hd; rw [gradedZPiece_natCast, TauCeti.Graded.extendByZero_natCast]

/-- `PaperLib.MvPolynomial.gradedZPiece` forms a `ℤ`-graded monoid structure on
`MvPolynomial τ K`. -/
instance instGradedMonoidGradedZPiece : SetLike.GradedMonoid (gradedZPiece K τ) where
  one_mem := MvPolynomial.isHomogeneous_one τ K
  mul_mem {i j a b} ha hb := by
    rcases i with m | m <;> rcases j with n | n
    · change a ∈ gradedZPiece K τ (m : ℤ) at ha; change b ∈ gradedZPiece K τ (n : ℤ) at hb
      change a * b ∈ gradedZPiece K τ ((m + n : ℕ) : ℤ); rw [gradedZPiece_natCast] at ha hb ⊢
      exact MvPolynomial.homogeneousSubmodule_mul m n (Submodule.mul_mem_mul ha hb)
    · rw [gradedZPiece_of_neg K τ (Int.negSucc_lt_zero n), Submodule.mem_bot] at hb; simp [hb]
    · rw [gradedZPiece_of_neg K τ (Int.negSucc_lt_zero m), Submodule.mem_bot] at ha; simp [ha]
    · rw [gradedZPiece_of_neg K τ (Int.negSucc_lt_zero m), Submodule.mem_bot] at ha; simp [ha]

/-- `PaperLib.MvPolynomial.gradedZPiece` gives a `DirectSum.Decomposition` of
`MvPolynomial τ K`. -/
noncomputable instance instDecompositionGradedZPiece :
    DirectSum.Decomposition (gradedZPiece K τ) := by
  have hInt : DirectSum.IsInternal (gradedZPiece K τ) := by
    rw [gradedZPiece_eq_extendByZero]; let _ := MvPolynomial.decomposition (σ := τ) (R := K)
    exact (TauCeti.Graded.isInternal_extendByZero_iff).2
      (DirectSum.Decomposition.isInternal (MvPolynomial.homogeneousSubmodule τ K))
  exact hInt.chooseDecomposition

/-- `PaperLib.MvPolynomial.gradedZPiece` equips `MvPolynomial τ K` with a `ℤ`-graded algebra
structure. -/
noncomputable instance instGradedAlgebraGradedZPiece : GradedAlgebra (gradedZPiece K τ) where
  __ := instGradedMonoidGradedZPiece K τ
  __ := instDecompositionGradedZPiece K τ

/-- An element of `MvPolynomial τ K` lies in the positive-degree submodule iff `p.coeff 0 = 0`. -/
theorem mem_irrelevant_iff_coeff_zero {p : MvPolynomial τ K} :
    p ∈ (⨆ (i : ℤ) (_ : 0 < i), gradedZPiece K τ i) ↔ p.coeff 0 = 0 := by
  refine ⟨fun hp ↦ (iSup₂_le (f := fun i (_ : 0 < i) ↦ gradedZPiece K τ i)
      (a := LinearMap.ker (MvPolynomial.lcoeff K 0 : MvPolynomial τ K →ₗ[K] K))
      fun i hi q hq ↦ ?_) hp, fun hp ↦ ?_⟩
  · cases i with
    | negSucc n => exact absurd hi (not_lt.mpr (Int.negSucc_lt_zero n).le)
    | ofNat n =>
      have hn : n ≠ 0 := fun h0 ↦ by subst h0; exact lt_irrefl (0 : ℤ) hi
      change q ∈ gradedZPiece K τ (n : ℤ) at hq
      rw [gradedZPiece_natCast, mem_homogeneousSubmodule] at hq
      exact hq.coeff_eq_zero (by simpa using hn.symm)
  · rw [← MvPolynomial.sum_homogeneousComponent p]
    refine Submodule.sum_mem _ fun n _ ↦ ?_; by_cases hn : n = 0
    · subst hn; simp [MvPolynomial.homogeneousComponent_zero, hp]
    · exact Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem
        (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hn)) (MvPolynomial.homogeneousComponent_mem n p))

end ZGrading

/-- The positive-degree submodule equals `MvPolynomial.idealOfVars τ K` restricted to `K`. -/
theorem iSup_pos_gradedZPiece_eq_restrictScalars_idealOfVars {K : Type*} (τ : Type*) [CommRing K] :
    (⨆ (i : ℤ) (_ : 0 < i), gradedZPiece K τ i) =
      (MvPolynomial.idealOfVars τ K).restrictScalars K := by
  ext p; rw [mem_irrelevant_iff_coeff_zero, Submodule.restrictScalars_mem,
    ← MvPolynomial.ker_constantCoeff, RingHom.mem_ker, MvPolynomial.constantCoeff_eq]

/-- Over a commutative ring, `p - C (p.coeff 0)` lies in the positive-degree submodule. -/
theorem sub_C_coeff_zero_mem_irrelevant {K : Type*} (τ : Type*) [CommRing K]
    (p : MvPolynomial τ K) :
    p - C (p.coeff 0) ∈ (⨆ (i : ℤ) (_ : 0 < i), gradedZPiece K τ i) := by
  rw [mem_irrelevant_iff_coeff_zero, coeff_sub, coeff_zero_C, sub_self]

section GradedNakayama

private lemma decompose_gradedZPiece_zero {K τ : Type*} [CommRing K] (p : MvPolynomial τ K) :
    (DirectSum.decompose (gradedZPiece K τ) p 0 : MvPolynomial τ K) = C (p.coeff 0) := by
  have h0 : (DirectSum.decompose (gradedZPiece K τ) (p - C (p.coeff 0)) 0 : MvPolynomial τ K) = 0 :=
    Submodule.iSup_induction (p := fun i ↦ ⨆ (_ : 0 < i), gradedZPiece K τ i)
      (motive := fun x ↦ (DirectSum.decompose (gradedZPiece K τ) x 0 : MvPolynomial τ K) = 0)
      (sub_C_coeff_zero_mem_irrelevant τ p) (fun i _ hx ↦ Submodule.iSup_induction
        (p := fun _ : 0 < i ↦ gradedZPiece K τ i)
        (motive := fun x ↦ (DirectSum.decompose (gradedZPiece K τ) x 0 : MvPolynomial τ K) = 0)
        hx (fun hi _ hy ↦ DirectSum.decompose_of_mem_ne _ hy hi.ne') (by simp)
        fun _ _ ha hb ↦ by simp [ha, hb]) (by simp) fun _ _ ha hb ↦ by simp [ha, hb]
  conv_lhs => rw [show p = (p - C (p.coeff 0)) + C (p.coeff 0) by ring]
  rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, h0, zero_add,
    DirectSum.decompose_of_mem_same (gradedZPiece K τ)
      ((mem_gradedZPiece_zero_iff K τ).mpr (by simp))]

private lemma decompose_smul_right_mem (τ : Type*) {K M : Type*} [CommSemiring K] [AddCommMonoid M]
    [Module K M] [Module (MvPolynomial τ K) M]
    (ℳ : ℤ → Submodule K M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul (gradedZPiece K τ) ℳ]
    {a : MvPolynomial τ K} {x : M} {b c : ℤ} (hx : x ∈ ℳ b) :
    (DirectSum.decompose ℳ (a • x) c : M) =
      (DirectSum.decompose (gradedZPiece K τ) a (c - b) : MvPolynomial τ K) • x := by
  conv_lhs => rw [← sub_add_cancel c b]
  exact DirectSum.coe_decompose_smul_add_of_right_mem (𝒜 := gradedZPiece K τ) (ℳ := ℳ) hx

private theorem exists_fin_homogeneous_gen (τ : Type*) {K Q : Type*} [CommSemiring K]
    [AddCommGroup Q] [Module K Q] [Module (MvPolynomial τ K) Q]
    (𝒬 : ℤ → Submodule K Q) [DirectSum.Decomposition 𝒬]
    [Module.Finite (MvPolynomial τ K) Q] : ∃ (r : ℕ) (d : Fin r → ℤ) (q : Fin r → Q),
      (∀ i : Fin r, q i ∈ 𝒬 (d i)) ∧ Submodule.span (MvPolynomial τ K) (Set.range q) = ⊤ := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := MvPolynomial τ K) (M := Q)
  let t : Finset (Σ c : ℤ, ↥(𝒬 c)) := s.biUnion fun x ↦ (DirectSum.decompose 𝒬 x).support.map
    ⟨fun c ↦ ⟨c, DirectSum.decompose 𝒬 x c⟩, by intro _ _ h; cases h; rfl⟩
  let e := t.equivFin
  refine ⟨t.card, fun i ↦ (e.symm i).1.1, fun i ↦ ((e.symm i).1.2 : Q), fun i ↦ (e.symm i).1.2.2,
    top_unique fun x _ ↦ Submodule.span_le.mpr (fun y hy ↦ ?_) (hs ▸ Submodule.mem_top : x ∈ _)⟩
  rw [← DirectSum.sum_support_decompose 𝒬 y]
  exact Submodule.sum_mem _ fun c hc ↦ Submodule.subset_span ⟨e ⟨⟨c, DirectSum.decompose 𝒬 y c⟩,
    Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_map.mpr ⟨c, hc, rfl⟩⟩⟩,
    congrArg (fun z : ↥t ↦ (z.1.2 : Q)) (e.symm_apply_apply _)⟩

private theorem exists_minimal_graded_surjection (τ : Type*) {K Q : Type*} [Field K]
    [AddCommGroup Q] [Module K Q] [Module (MvPolynomial τ K) Q]
    (𝒬 : ℤ → Submodule K Q) [DirectSum.Decomposition 𝒬]
    [SetLike.GradedSMul (gradedZPiece K τ) 𝒬] [Module.Finite (MvPolynomial τ K) Q]
    (hneg : ∀ c < 0, 𝒬 c = ⊥) :
    ∃ (r : ℕ) (d : Fin r → ℕ) (π : (Fin r → MvPolynomial τ K) →ₗ[MvPolynomial τ K] Q),
      Function.Surjective π ∧ (∀ (c : ℤ) (v : Fin r → MvPolynomial τ K),
        (∀ i : Fin r, v i ∈ gradedZPiece K τ (c - (d i : ℤ))) → π v ∈ 𝒬 c) ∧
      (∀ v ∈ LinearMap.ker π, ∀ i : Fin r, (v i).coeff 0 = 0) := by classical
  let S := MvPolynomial τ K
  let P : ℕ → Prop := fun r ↦ ∃ (d : Fin r → ℕ) (q : Fin r → Q),
    (∀ i : Fin r, q i ∈ 𝒬 (d i : ℤ)) ∧ Submodule.span S (Set.range q) = ⊤
  have hP : ∃ r, P r := by
    obtain ⟨r, dZ, q, hq, hspan⟩ := exists_fin_homogeneous_gen τ 𝒬
    refine ⟨r, fun i ↦ (dZ i).toNat, q, fun i ↦ ?_, hspan⟩
    rcases lt_or_ge (dZ i) 0 with hlt | hge
    · rw [show q i = 0 by simpa [hneg (dZ i) hlt] using hq i]; exact (𝒬 _).zero_mem
    · rw [Int.toNat_of_nonneg hge]; exact hq i
  let r := Nat.find hP; obtain ⟨d, q, hq, hspan⟩ := Nat.find_spec hP
  let π : (Fin r → S) →ₗ[S] Q :=
    { toFun := fun v ↦ ∑ i : Fin r, v i • q i
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  refine ⟨r, d, π, fun y ↦ (Submodule.mem_span_range_iff_exists_fun S).mp
      (hspan ▸ Submodule.mem_top : y ∈ _), fun c v hv ↦ ?_, fun v hv j ↦ ?_⟩
  · change (∑ i ∈ Finset.univ, v i • q i) ∈ 𝒬 c
    exact Submodule.sum_mem _ fun i _ ↦ by
      have hmem := SetLike.GradedSMul.smul_mem (hv i) (hq i); rwa [vadd_eq_add,
        sub_add_cancel] at hmem
  · by_contra hj0
    have hcomp := congrArg (fun x ↦ (DirectSum.decompose 𝒬 x (d j : ℤ) : Q))
      (LinearMap.mem_ker.mp hv)
    dsimp only [π, LinearMap.coe_mk, AddHom.coe_mk] at hcomp
    rw [DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero, DirectSum.decompose_sum,
      DirectSum.sum_apply, Submodule.coe_sum] at hcomp
    simp_rw [decompose_smul_right_mem τ 𝒬 (hq _)] at hcomp
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), sub_self,
      decompose_gradedZPiece_zero] at hcomp
    let idx := (Finset.univ.erase j).equivFin
    let q' : Fin (Finset.univ.erase j).card → Q := fun k ↦ q (idx.symm k).1
    have hq_span : q j ∈ Submodule.span S (Set.range q') := by
      have h2 := congrArg (fun x ↦ (C ((v j).coeff 0)⁻¹ : S) • x) (eq_neg_of_add_eq_zero_left hcomp)
      rw [smul_smul, ← map_mul, inv_mul_cancel₀ hj0, map_one, one_smul, smul_neg] at h2
      rw [h2]; exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i hi ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨idx ⟨i, hi⟩, by simp [q']⟩)))
    have hspan' : Submodule.span S (Set.range q') = ⊤ := le_antisymm le_top
      (hspan ▸ Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ by
        subst hi; by_cases hij : i = j
        · subst hij; exact hq_span
        · exact Submodule.subset_span ⟨idx ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩⟩,
            by simp [q']⟩)
    have hlt : (Finset.univ.erase j).card < r := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
      exact Nat.sub_lt j.pos Nat.one_pos
    exact Nat.find_min hP hlt ⟨fun k ↦ d (idx.symm k).1, q', fun k ↦ hq _, hspan'⟩

/-- Every finitely generated nonnegatively `ℤ`-graded module over `MvPolynomial τ K` admits a
homogeneous surjection from a finitely generated graded free module `(Fin r → MvPolynomial τ K)`. -/
theorem exists_graded_surjection_fin_of_finite {K τ Q : Type*} [Field K] [AddCommGroup Q]
    [Module K Q] [Module (MvPolynomial τ K) Q]
    (𝒬 : ℤ → Submodule K Q) [DirectSum.Decomposition 𝒬] [SetLike.GradedSMul (gradedZPiece K τ) 𝒬]
    [Module.Finite (MvPolynomial τ K) Q] (hneg : ∀ c < 0, 𝒬 c = ⊥) :
    ∃ (r : ℕ) (d : Fin r → ℕ) (π : (Fin r → MvPolynomial τ K) →ₗ[MvPolynomial τ K] Q),
      Function.Surjective π ∧ (∀ (c : ℤ) (v : Fin r → MvPolynomial τ K),
        (∀ i : Fin r, v i ∈ gradedZPiece K τ (c - (d i : ℤ))) → π v ∈ 𝒬 c) :=
  let ⟨r, d, π, hsurj, hhom, _⟩ := exists_minimal_graded_surjection τ 𝒬 hneg; ⟨r, d, π, hsurj, hhom⟩

/-- Every finitely generated, nonnegatively `ℤ`-graded, projective module over `MvPolynomial τ K`
is homogeneously isomorphic to a finite graded free module `Fin r → MvPolynomial τ K`. -/
theorem exists_linearEquiv_free_of_graded_projective {K τ Q : Type*} [Field K] [AddCommGroup Q]
    [Module K Q] [Module (MvPolynomial τ K) Q]
    (𝒬 : ℤ → Submodule K Q) [DirectSum.Decomposition 𝒬] [SetLike.GradedSMul (gradedZPiece K τ) 𝒬]
    [Module.Finite (MvPolynomial τ K) Q] [Module.Projective (MvPolynomial τ K) Q]
    (hneg : ∀ c < 0, 𝒬 c = ⊥) :
    ∃ (r : ℕ) (d : Fin r → ℕ) (e : (Fin r → MvPolynomial τ K) ≃ₗ[MvPolynomial τ K] Q),
      ∀ (c : ℤ) (v : Fin r → MvPolynomial τ K),
        (∀ i : Fin r, v i ∈ gradedZPiece K τ (c - (d i : ℤ))) ↔ e v ∈ 𝒬 c := by classical
  let S := MvPolynomial τ K
  obtain ⟨r, d, π, hsurj, hhom, hker⟩ := exists_minimal_graded_surjection τ 𝒬 hneg
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hsurj
  let ℱ : ℤ → Submodule K (Fin r → S) := fun c ↦
    { carrier := {v | ∀ i : Fin r, v i ∈ gradedZPiece K τ (c - (d i : ℤ))}
      zero_mem' := fun _ ↦ (gradedZPiece K τ _).zero_mem
      add_mem' := fun ha hb i ↦ (gradedZPiece K τ _).add_mem (ha i) (hb i)
      smul_mem' := fun k _ hv i ↦ (gradedZPiece K τ _).smul_mem k (hv i) }
  let comp : ℤ → (Fin r → S) → (Fin r → S) := fun c v i ↦
    (DirectSum.decompose (gradedZPiece K τ) (v i) (c - (d i : ℤ)) : S)
  have hcomp_mem (c : ℤ) (v : Fin r → S) : comp c v ∈ ℱ c :=
    fun i ↦ (DirectSum.decompose (gradedZPiece K τ) (v i) (c - (d i : ℤ))).2
  have hcomp_sum (v : Fin r → S) :
      ∃ supp : Finset ℤ, (∀ c ∉ supp, comp c v = 0) ∧ ∑ c ∈ supp, comp c v = v := by
    let u : Fin r → Finset ℤ := fun i ↦
      (DirectSum.decompose (gradedZPiece K τ) (v i)).support.image (· + (d i : ℤ))
    let supp := Finset.univ.biUnion u
    have hzero {c : ℤ} {i : Fin r}
        (hnot : c - (d i : ℤ) ∉ (DirectSum.decompose (gradedZPiece K τ) (v i)).support) :
        comp c v i = 0 := by
      change (DirectSum.decompose (gradedZPiece K τ) (v i) (c - (d i : ℤ)) : S) = 0
      rw [DFinsupp.notMem_support_iff.mp hnot, Submodule.coe_zero]
    refine ⟨supp, fun c hc ↦ funext fun i ↦ hzero fun hm ↦ hc (Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨_, hm, sub_add_cancel c _⟩⟩), funext fun i ↦ ?_⟩
    rw [Finset.sum_apply, ← Finset.sum_subset (Finset.subset_biUnion_of_mem u (Finset.mem_univ i))
      (fun c _ hc ↦ hzero fun hm ↦ hc (Finset.mem_image.mpr ⟨_, hm, sub_add_cancel c _⟩)),
      Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
    conv_rhs => rw [← DirectSum.sum_support_decompose (gradedZPiece K τ) (v i)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; dsimp only [comp]; rw [add_sub_cancel_right]
  let Kmod := LinearMap.ker π
  have hK_hom (c : ℤ) {v : Fin r → S} (hv : v ∈ Kmod) : comp c v ∈ Kmod := by
    obtain ⟨supp, hsupp0, hsum⟩ := hcomp_sum v
    by_cases hcs : c ∈ supp
    · have hdec := congrArg (fun x ↦ (DirectSum.decompose 𝒬 x c : Q))
        (by rw [← map_sum, hsum]; exact hv : ∑ p ∈ supp, π (comp p v) = 0)
      rw [DirectSum.decompose_zero, DirectSum.zero_apply, Submodule.coe_zero,
        DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum,
        Finset.sum_eq_single_of_mem c hcs] at hdec
      · rwa [DirectSum.decompose_of_mem_same 𝒬 (hhom c _ (hcomp_mem c v))] at hdec
      · exact fun p _ hpc ↦ DirectSum.decompose_of_mem_ne 𝒬 (hhom p _ (hcomp_mem p v)) hpc
    · rw [hsupp0 c hcs]; exact Kmod.zero_mem
  let 𝒦 : ℤ → Submodule K Kmod := fun c ↦ (ℱ c).comap (Kmod.subtype.restrictScalars K)
  have h𝒦_int : DirectSum.IsInternal 𝒦 := by
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top 𝒦).mpr ⟨?_, ?_⟩
    · have hS_indep := ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top
        (gradedZPiece K τ)).mp (DirectSum.Decomposition.isInternal (gradedZPiece K τ))).1
      intro c; rw [Submodule.disjoint_def]; rintro ⟨v, hv⟩ hvc hsup
      have hcoord (i : Fin r) : v i ∈ ⨆ m ≠ c - (d i : ℤ), gradedZPiece K τ m :=
        Submodule.iSup_induction (p := fun p ↦ ⨆ (_ : p ≠ c), 𝒦 p)
          (motive := fun w ↦ w.1 i ∈ ⨆ m ≠ c - (d i : ℤ), gradedZPiece K τ m) hsup
          (fun p _ hx ↦ Submodule.iSup_induction (p := fun _ : p ≠ c ↦ 𝒦 p)
            (motive := fun w ↦ w.1 i ∈ ⨆ m ≠ c - (d i : ℤ), gradedZPiece K τ m) hx
            (fun hpc _ hy ↦ Submodule.mem_iSup_of_mem (p - (d i : ℤ))
              (Submodule.mem_iSup_of_mem (fun h ↦ hpc (sub_left_injective h)) (hy i)))
            (by simp) fun _ _ ha hb ↦ by simpa using Submodule.add_mem _ ha hb)
          (by simp) fun _ _ ha hb ↦ by simpa using Submodule.add_mem _ ha hb
      exact Subtype.ext (funext fun i ↦ Submodule.disjoint_def.mp (hS_indep (c - (d i : ℤ)))
        (v i) (hvc i) (hcoord i))
    · refine top_unique fun ⟨v, hv⟩ _ ↦ ?_; obtain ⟨supp, _, hsum⟩ := hcomp_sum v
      rw [(Subtype.ext (by rw [Submodule.coe_sum]; exact hsum.symm) :
        (⟨v, hv⟩ : Kmod) = ∑ c ∈ supp, (⟨comp c v, hK_hom c hv⟩ : Kmod))]
      exact Submodule.sum_mem _ fun c _ ↦ Submodule.mem_iSup_of_mem c (hcomp_mem c v)
  let G : TauCeti.InternalGrading K Kmod ℤ := ⟨𝒦, h𝒦_int⟩
  let _ : SetLike.GradedSMul (gradedZPiece K τ) G.piece :=
    { smul_mem := fun {i j _ _} ha hx k ↦ by
        have h1 := SetLike.GradedSMul.smul_mem (A := gradedZPiece K τ) ha (hx k)
        rwa [vadd_eq_add, show i + (j - (d k : ℤ)) = i + j - (d k : ℤ) by ring] at h1 }
  have hbelow : ∀ p < (0 : ℤ), G.piece p = ⊥ := fun p hp ↦ (Submodule.eq_bot_iff _).mpr
    fun x hxp ↦ Subtype.ext (funext fun i ↦ by
      have hxi := hxp i; rwa [gradedZPiece_of_neg K τ (by omega), Submodule.mem_bot] at hxi)
  have hnak : (⨆ (i : ℤ) (_ : 0 < i), gradedZPiece K τ i) • (⊤ : Submodule K Kmod) = ⊤ := by
    refine top_unique fun ⟨v, hv⟩ _ ↦ ?_
    let proj : (Fin r → S) →ₗ[S] Kmod :=
      { toFun := fun w ↦ ⟨w - s (π w), by
          change π (w - s (π w)) = 0
          rw [map_sub, ← LinearMap.comp_apply, hs, LinearMap.id_apply, sub_self]⟩
        map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ by simp [map_add]; ring)
        map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ by simp [map_smul]; ring) }
    rw [show (⟨v, hv⟩ : Kmod) = proj v from Subtype.ext (funext fun _ ↦ by
        have hpi : π v = 0 := hv; simp [proj, hpi]),
      show v = ∑ i : Fin r, v i • Pi.single i (1 : S) from funext fun _ ↦ by
        simp [Finset.sum_apply, Pi.single_apply], map_sum]
    exact Submodule.sum_mem _ fun i _ ↦ by
      rw [map_smul]; exact Submodule.smul_mem_smul
        ((mem_irrelevant_iff_coeff_zero K τ).mpr (hker v hv i)) Submodule.mem_top
  have hsub := TauCeti.InternalGrading.subsingleton_of_positive_smul_top_eq_top
    (gradedZPiece K τ) (G := G) 0 hbelow hnak
  let e : (Fin r → S) ≃ₗ[S] Q := LinearEquiv.ofBijective π ⟨LinearMap.ker_eq_bot.mp
    ((Submodule.eq_bot_iff _).mpr fun x hx ↦ congrArg Subtype.val (hsub.elim ⟨x, hx⟩ 0)), hsurj⟩
  refine ⟨r, d, e, fun c v ↦ ⟨fun hv ↦ hhom c v hv, fun hev ↦ ?_⟩⟩
  obtain ⟨supp, hsupp0, hsum⟩ := hcomp_sum v
  have hmem (q : ℤ) : e (comp q v) ∈ 𝒬 q := hhom q _ (hcomp_mem q v)
  have hcomp_zero (p : ℤ) (hpc : p ≠ c) : comp p v = 0 := by
    by_cases hp : p ∈ supp
    · apply e.injective; rw [map_zero]
      have hdec := DirectSum.decompose_of_mem_ne 𝒬 hev hpc.symm
      rw [show e v = ∑ q ∈ supp, e (comp q v) by rw [← map_sum, hsum], DirectSum.decompose_sum,
        DirectSum.sum_apply, Submodule.coe_sum, Finset.sum_eq_single_of_mem p hp] at hdec
      · rwa [DirectSum.decompose_of_mem_same 𝒬 (hmem p)] at hdec
      · exact fun q _ hqp ↦ DirectSum.decompose_of_mem_ne 𝒬 (hmem q) hqp
    · exact hsupp0 p hp
  have hv_eq : v = comp c v := by
    conv_lhs => rw [← hsum]
    by_cases hc : c ∈ supp
    · exact Finset.sum_eq_single_of_mem c hc fun p _ hpc ↦ hcomp_zero p hpc
    · rw [hsupp0 c hc]; exact Finset.sum_eq_zero fun p hp ↦ hcomp_zero p fun hpeq ↦ hc (hpeq ▸ hp)
  rw [hv_eq]; exact hcomp_mem c v

end GradedNakayama

/-! ## Section 2: Homogeneous Prime Filtrations and Growth Bounds -/

section GrowthBounds

private noncomputable abbrev qPiece (K τ : Type*) [CommRing K] (p : Ideal (MvPolynomial τ K)) :
    ℤ → Submodule K (MvPolynomial τ K ⧸ p) :=
  TauCeti.GradedAlgebra.quotientPiece (gradedZPiece K τ) p

private instance finite_gradedZPiece {K τ : Type*} [Field K] [Finite τ] (c : ℤ) :
    Module.Finite K (gradedZPiece K τ c) := by
  cases c with
  | negSucc n => rw [gradedZPiece_of_neg K τ (Int.negSucc_lt_zero n)]; infer_instance
  | ofNat n =>
    change Module.Finite K (gradedZPiece K τ (n : ℤ)); rw [gradedZPiece_natCast]
    exact Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg τ K n)

/-- Every graded piece `ℳ c` of a finitely generated `ℤ`-graded `MvPolynomial τ K`-module is
finite-dimensional over `K`. -/
theorem moduleFinite_gradedPiece {K τ M : Type*} [Field K] [Finite τ] [AddCommGroup M] [Module K M]
    [Module (MvPolynomial τ K) M] [IsScalarTower K (MvPolynomial τ K) M]
    [Module.Finite (MvPolynomial τ K) M] (ℳ : ℤ → Submodule K M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (gradedZPiece K τ) ℳ] (c : ℤ) : Module.Finite K (ℳ c) := by classical
  let S := MvPolynomial τ K; obtain ⟨r, d, q, hq, hspan⟩ := exists_fin_homogeneous_gen τ ℳ
  let Φ : (Π i : Fin r, ↥(gradedZPiece K τ (c - d i))) →ₗ[K] ↥(ℳ c) :=
    { toFun := fun v ↦ ⟨∑ i : Fin r, (v i : S) • q i, Submodule.sum_mem _ fun i _ ↦ by
        have h := SetLike.GradedSMul.smul_mem (v i).2 (hq i); rwa [vadd_eq_add,
          sub_add_cancel] at h⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun _ _ ↦ Subtype.ext (by
        simp only [Pi.smul_apply, SetLike.val_smul, smul_assoc, Finset.smul_sum,
          RingHom.id_apply]) }
  refine Module.Finite.of_surjective Φ fun ⟨x, hx⟩ ↦ ?_
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun S).mp
    (hspan ▸ Submodule.mem_top : x ∈ Submodule.span S (Set.range q))
  refine ⟨fun i ↦ DirectSum.decompose (gradedZPiece K τ) (a i) (c - d i), Subtype.ext ?_⟩
  have hdec := congrArg (fun y ↦ (DirectSum.decompose ℳ y c : M)) ha
  rw [DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum,
    DirectSum.decompose_of_mem_same ℳ hx] at hdec
  simpa only [Φ, LinearMap.coe_mk, AddHom.coe_mk, decompose_smul_right_mem τ ℳ (hq _)] using hdec

/-- For any commutative ring `R`, `R`-module `N`, and `p ∈ Module.support R N`,
`ringKrullDim (R ⧸ p.asIdeal) ≤ Module.supportDim R N`. -/
theorem ringKrullDim_quotient_le_supportDim (R : Type*) [CommRing R] (N : Type*) [AddCommGroup N]
    [Module R N] {p : PrimeSpectrum R} (hp : p ∈ Module.support R N) :
    ringKrullDim (R ⧸ p.asIdeal) ≤ Module.supportDim R N :=
  Order.krullDim_le_of_strictMono (fun q ↦ (⟨PrimeSpectrum.comap (Ideal.Quotient.mk p.asIdeal) q,
    Module.isUpperSet_support R N (fun r hr ↦ by
      change Ideal.Quotient.mk p.asIdeal r ∈ q.asIdeal
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr]; exact q.asIdeal.zero_mem) hp⟩ :
      ↥(Module.support R N)))
    fun _ _ hlt ↦ lt_of_le_of_ne (fun _ hr ↦ Ideal.comap_mono hlt.le hr) fun heq ↦
      hlt.ne (PrimeSpectrum.ext (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective
        (congrArg (fun x : ↥(Module.support R N) ↦ x.1.asIdeal) heq)))

private abbrev StepQuotProp {K τ M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    [Module (MvPolynomial τ K) M] (ℳ : ℤ → Submodule K M)
    (A B : Submodule (MvPolynomial τ K) M) (p : Ideal (MvPolynomial τ K)) (a : ℤ) : Prop :=
  ∃ e : (↥B ⧸ A.comap B.subtype) ≃ₗ[MvPolynomial τ K] (MvPolynomial τ K ⧸ p),
    ∀ (c : ℤ) (v : ↥B ⧸ A.comap B.subtype),
      (∃ y ∈ ℳ c, ∃ hy : y ∈ B, Submodule.Quotient.mk ⟨y, hy⟩ = v) ↔
      ∃ r ∈ gradedZPiece K τ (c - a), Ideal.Quotient.mk p r = e v

private lemma exists_graded_prime_step {K τ M : Type*} [Field K] [Finite τ] [AddCommGroup M]
    [Module K M] [Module (MvPolynomial τ K) M] [IsScalarTower K (MvPolynomial τ K) M]
    [Module.Finite (MvPolynomial τ K) M] (ℳ : ℤ → Submodule K M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (gradedZPiece K τ) ℳ] (U : Submodule (MvPolynomial τ K) M) (hUne : U ≠ ⊤)
    (hU : DirectSum.SetLike.IsHomogeneous ℳ (U.restrictScalars K)) :
    ∃ (U' : Submodule (MvPolynomial τ K) M) (p : Ideal (MvPolynomial τ K)) (hp : p.IsPrime) (a : ℤ),
      U < U' ∧ DirectSum.SetLike.IsHomogeneous ℳ (U'.restrictScalars K) ∧
      p.IsHomogeneous (gradedZPiece K τ) ∧
      (⟨p, hp⟩ : PrimeSpectrum (MvPolynomial τ K)) ∈ Module.support (MvPolynomial τ K) M ∧
      (∃ x ∈ ℳ a, x ≠ 0) ∧ StepQuotProp ℳ U U' p a := by classical
  let S := MvPolynomial τ K
  let ann (m : M) : Ideal S :=
    { carrier := {r : S | r • m ∈ U}, zero_mem' := by simp
      add_mem' := fun hr hs ↦ by
        simp only [Set.mem_ofPred_eq, add_smul] at hr hs ⊢; exact U.add_mem hr hs
      smul_mem' := fun r _ hs ↦ by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, mul_smul] at hs ⊢; exact U.smul_mem r hs }
  let ℐ : Set (Ideal S) := {I | ∃ (c : ℤ) (m : M), m ∈ ℳ c ∧ m ∉ U ∧ I = ann m}
  have hℐ_ne : ℐ.Nonempty := by
    obtain ⟨x, hxU⟩ : ∃ x : M, x ∉ U := by
      by_contra h; push Not at h; exact hUne (top_unique fun x _ ↦ h x)
    obtain ⟨c, _, hcU⟩ : ∃ c ∈ (DirectSum.decompose ℳ x).support,
      (DirectSum.decompose ℳ x c : M) ∉ U := by
      by_contra h; push Not at h; rw [← DirectSum.sum_support_decompose ℳ x] at hxU
      exact hxU (U.sum_mem h)
    exact ⟨ann _, c, _, (DirectSum.decompose ℳ x c).2, hcU, rfl⟩
  obtain ⟨_, ⟨a, m₀, hm₀_piece, hm₀_nmem, rfl⟩, hpmax⟩ :=
    (set_has_maximal_iff_noetherian (R := S) (M := S)).mpr inferInstance ℐ hℐ_ne
  have hp_hom : (ann m₀).IsHomogeneous (gradedZPiece K τ) := fun i r hr ↦ by
    change (DirectSum.decompose (gradedZPiece K τ) r i : S) • m₀ ∈ U
    have hUi := hU (i + a) (hr : r • m₀ ∈ U)
    rwa [DirectSum.coe_decompose_smul_add_of_right_mem (𝒜 := gradedZPiece K τ) (ℳ :=
      ℳ) hm₀_piece] at hUi
  have hp_prime : (ann m₀).IsPrime := by
    refine ⟨fun h1 ↦ hm₀_nmem (one_smul S m₀ ▸ (Ideal.eq_top_iff_one (ann m₀)).mp h1),
      fun {u v} huv ↦ ?_⟩
    by_contra hnot; obtain ⟨hu, hv⟩ := not_or.mp hnot
    let S₀ (w : S) := (DirectSum.decompose (gradedZPiece K τ) w).support.filter
      fun i ↦ (DirectSum.decompose (gradedZPiece K τ) w i : S) ∉ ann m₀
    have hS₀ {w : S} (hw : w ∉ ann m₀) : (S₀ w).Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; apply hw
      rw [← DirectSum.sum_support_decompose (gradedZPiece K τ) w]
      exact (ann m₀).sum_mem fun i hi ↦ by
        by_contra hni; exact Finset.notMem_empty i (h ▸ Finset.mem_filter.mpr ⟨hi, hni⟩)
    let i₀ := (S₀ u).min' (hS₀ hu); let j₀ := (S₀ v).min' (hS₀ hv)
    have hi₀ := Finset.mem_filter.mp ((S₀ u).min'_mem (hS₀ hu))
    have hj₀ := Finset.mem_filter.mp ((S₀ v).min'_mem (hS₀ hv))
    let s₁ := (DirectSum.decompose (gradedZPiece K τ) u).support
    let s₂ := (DirectSum.decompose (gradedZPiece K τ) v).support
    let du (i : ℤ) := (DirectSum.decompose (gradedZPiece K τ) u i : S)
    let dv (j : ℤ) := (DirectSum.decompose (gradedZPiece K τ) v j : S)
    have hmul_p (i j : ℤ) : du i * dv j ∈ gradedZPiece K τ (i + j) :=
      SetLike.GradedMul.mul_mem (DirectSum.decompose (gradedZPiece K τ) u i).2
        (DirectSum.decompose (gradedZPiece K τ) v j).2
    have huv_sum : u * v = ∑ i ∈ s₁, ∑ j ∈ s₂, du i * dv j := by
      conv_lhs => rw [← DirectSum.sum_support_decompose (gradedZPiece K τ) u,
        ← DirectSum.sum_support_decompose (gradedZPiece K τ) v, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    have hdec_uv : (DirectSum.decompose (gradedZPiece K τ) (u * v) (i₀ + j₀) : S) =
        du i₀ * dv j₀ + ∑ i ∈ s₁.erase i₀, ∑ j ∈ s₂,
          (DirectSum.decompose (gradedZPiece K τ) (du i * dv j) (i₀ + j₀) : S) := by
      rw [huv_sum, DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum,
        ← Finset.add_sum_erase s₁ _ hi₀.1]
      simp_rw [DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
      rw [← Finset.add_sum_erase s₂ _ hj₀.1,
        DirectSum.decompose_of_mem_same (gradedZPiece K τ) (hmul_p i₀ j₀),
        Finset.sum_eq_zero fun j hj ↦ DirectSum.decompose_of_mem_ne (gradedZPiece K τ)
          (hmul_p i₀ j) (fun h ↦ Finset.ne_of_mem_erase hj (by omega)), add_zero]
    have htail : ∑ i ∈ s₁.erase i₀, ∑ j ∈ s₂,
        (DirectSum.decompose (gradedZPiece K τ) (du i * dv j) (i₀ + j₀) : S) ∈ ann m₀ := by
      refine (ann m₀).sum_mem fun i hi ↦ (ann m₀).sum_mem fun j hj ↦ ?_
      by_cases hij : i + j = i₀ + j₀
      · rw [DirectSum.decompose_of_mem_same (gradedZPiece K τ) (hij ▸ hmul_p i j)]
        rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with hlt | _
        · refine (ann m₀).mul_mem_right _ ?_
          by_contra hni
          exact not_le.mpr hlt
            (Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hi, hni⟩))
        · refine (ann m₀).mul_mem_left _ ?_
          by_contra hnj
          exact not_le.mpr (by omega : j < j₀)
            (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨hj, hnj⟩))
      · rw [DirectSum.decompose_of_mem_ne (gradedZPiece K τ) (hmul_p i j) hij]
        exact (ann m₀).zero_mem
    have hprod_mem : du i₀ * dv j₀ ∈ ann m₀ := by
      have h0 := hp_hom.mem_iff.mp huv (i₀ + j₀)
      rw [hdec_uv] at h0; simpa using (ann m₀).sub_mem h0 htail
    have hu₀_mem : du i₀ • m₀ ∈ ℳ (i₀ + a) := by
      have h := SetLike.GradedSMul.smul_mem
        (DirectSum.decompose (gradedZPiece K τ) u i₀).2 hm₀_piece
      rwa [vadd_eq_add] at h
    have heq : ann m₀ = ann (du i₀ • m₀) := (lt_or_eq_of_le (fun r hr ↦ by
      change r • (du i₀ • m₀) ∈ U; rw [smul_comm]; exact U.smul_mem (du i₀) hr)).resolve_left
      fun hlt ↦ hpmax (ann (du i₀ • m₀)) ⟨i₀ + a, du i₀ • m₀, hu₀_mem, hi₀.2, rfl⟩ hlt
    exact hj₀.2 (heq ▸ (by
      change dv j₀ • (du i₀ • m₀) ∈ U; rw [← mul_smul, mul_comm]; exact hprod_mem))
  have hp_supp : (⟨ann m₀, hp_prime⟩ : PrimeSpectrum S) ∈ Module.support S M := by
    rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus]
    intro r hr; change r • m₀ ∈ U; rw [Module.mem_annihilator.mp hr m₀]; exact U.zero_mem
  let U' : Submodule S M := U ⊔ Submodule.span S {m₀}
  have hU'_hom : DirectSum.SetLike.IsHomogeneous ℳ (U'.restrictScalars K) := fun c x hx ↦ by
    obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
      decompose_smul_right_mem τ ℳ hm₀_piece]
    exact U'.add_mem (Submodule.mem_sup_left (hU c hu))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self m₀)))
  let qmk : ↥U' → ↥U' ⧸ U.comap U'.subtype := Submodule.Quotient.mk
  let φ : S →ₗ[S] (↥U' ⧸ U.comap U'.subtype) :=
    { toFun := fun r ↦ qmk ⟨r • m₀, Submodule.mem_sup_right (Submodule.smul_mem _ r
        (Submodule.mem_span_singleton_self m₀))⟩
      map_add' := fun _ _ ↦ by simp only [add_smul]; rfl
      map_smul' := fun _ _ ↦ by simp only [smul_eq_mul, mul_smul, RingHom.id_apply]; rfl }
  have hφ_surj : Function.Surjective φ := fun v ↦ by
    induction v using Submodule.Quotient.induction_on with | _ x =>
      rcases x with ⟨x, hx⟩; obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz; refine ⟨r, ?_⟩
      change qmk ⟨r • m₀, _⟩ = qmk ⟨u + r • m₀, hx⟩
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
      simpa [Submodule.mem_comap] using U.neg_mem hu
  have hφ_ker : LinearMap.ker φ = ann m₀ := by
    ext r; simp [φ, qmk, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, ann]
  let e : (↥U' ⧸ U.comap U'.subtype) ≃ₗ[S] (S ⧸ ann m₀) :=
    ((Submodule.quotEquivOfEq _ _ hφ_ker).symm.trans
      (LinearMap.quotKerEquivOfSurjective φ hφ_surj)).symm
  have he_apply (r : S) : e (φ r) = Ideal.Quotient.mk (ann m₀) r := by
    apply e.symm.injective; rw [e.symm_apply_apply]; rfl
  refine ⟨U', ann m₀, hp_prime, a, lt_of_le_of_ne le_sup_left fun heq ↦ hm₀_nmem
    (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self m₀)), hU'_hom, hp_hom,
    hp_supp, ⟨m₀, hm₀_piece, fun h ↦ hm₀_nmem (h ▸ U.zero_mem)⟩, e,
    fun c v ↦ ⟨fun ⟨y, hyℳ, hyU', hyv⟩ ↦ ?_, fun ⟨r, hr, hrv⟩ ↦ ?_⟩⟩
  · obtain ⟨u, hu, z, hz, hy_eq⟩ := Submodule.mem_sup.mp hyU'
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
    let r := (DirectSum.decompose (gradedZPiece K τ) s (c - a) : S)
    refine ⟨r, (DirectSum.decompose (gradedZPiece K τ) s (c - a)).2, ?_⟩
    rw [← he_apply r, ← hyv]; congr 1
    change qmk ⟨r • m₀, _⟩ = qmk ⟨y, hyU'⟩
    rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
    have hdec := congrArg (fun w ↦ (DirectSum.decompose ℳ w c : M)) hy_eq
    rw [DirectSum.decompose_of_mem_same ℳ hyℳ, DirectSum.decompose_add,
      DirectSum.add_apply, Submodule.coe_add, decompose_smul_right_mem τ ℳ hm₀_piece] at hdec
    change r • m₀ - y ∈ U
    have hsub : r • m₀ - y = -(DirectSum.decompose ℳ u c : M) := by
      rw [← hdec]; dsimp only [r]; abel
    rw [hsub]; exact U.neg_mem (hU c hu)
  · have hrm : r • m₀ ∈ ℳ c := by
      have h := SetLike.GradedSMul.smul_mem hr hm₀_piece; rwa [vadd_eq_add, sub_add_cancel] at h
    refine ⟨r • m₀, hrm, Submodule.mem_sup_right (Submodule.smul_mem _ r
      (Submodule.mem_span_singleton_self m₀)), e.injective ?_⟩
    change e (φ r) = e v; rw [he_apply, hrv]

/-- **Graded Prime Filtration**: every finitely generated `ℤ`-graded `MvPolynomial τ K`-module
admits a finite homogeneous filtration with shifted homogeneous prime quotient factors in
`Module.support (MvPolynomial τ K) M`. -/
theorem exists_graded_module_prime_filtration {K τ M : Type*} [Field K] [Finite τ] [AddCommGroup M]
    [Module K M] [Module (MvPolynomial τ K) M] [IsScalarTower K (MvPolynomial τ K) M]
    [Module.Finite (MvPolynomial τ K) M] (ℳ : ℤ → Submodule K M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (gradedZPiece K τ) ℳ] :
    ∃ (t : ℕ) (F : Fin (t + 1) → Submodule (MvPolynomial τ K) M)
      (p : Fin t → Ideal (MvPolynomial τ K)) (a : Fin t → ℤ),
      F 0 = ⊥ ∧ F (Fin.last t) = ⊤ ∧ (∀ j : Fin t, F j.castSucc ≤ F j.succ) ∧
      (∀ i : Fin (t + 1), DirectSum.SetLike.IsHomogeneous ℳ ((F i).restrictScalars K)) ∧
      (∀ j : Fin t, ∃ (hp : (p j).IsPrime), (p j).IsHomogeneous (gradedZPiece K τ) ∧
        (⟨p j, hp⟩ : PrimeSpectrum (MvPolynomial τ K)) ∈ Module.support (MvPolynomial τ K) M) ∧
      (∀ j : Fin t, ∃ x ∈ ℳ (a j), x ≠ 0) ∧
      (∀ j : Fin t, ∃ e : (↥(F j.succ) ⧸ (F j.castSucc).comap (F j.succ).subtype) ≃ₗ[
          MvPolynomial τ K] (MvPolynomial τ K ⧸ p j),
        ∀ (c : ℤ) (v : ↥(F j.succ) ⧸ (F j.castSucc).comap (F j.succ).subtype),
          (∃ y ∈ ℳ c, ∃ hy : y ∈ F j.succ, Submodule.Quotient.mk ⟨y, hy⟩ = v) ↔
          ∃ r ∈ gradedZPiece K τ (c - a j), Ideal.Quotient.mk (p j) r = e v) := by
  let S := MvPolynomial τ K
  have _ : IsNoetherian S M := isNoetherian_of_isNoetherianRing_of_finite S M
  have hfrom : ∀ U : Submodule S M, DirectSum.SetLike.IsHomogeneous ℳ (U.restrictScalars K) →
      ∃ (t : ℕ) (F : Fin (t + 1) → Submodule S M) (p : Fin t → Ideal S) (a : Fin t → ℤ),
        F 0 = U ∧ F (Fin.last t) = ⊤ ∧ (∀ j : Fin t, F j.castSucc ≤ F j.succ) ∧
        (∀ i : Fin (t + 1), DirectSum.SetLike.IsHomogeneous ℳ ((F i).restrictScalars K)) ∧
        (∀ j : Fin t, ∃ (hp : (p j).IsPrime), (p j).IsHomogeneous (gradedZPiece K τ) ∧
          (⟨p j, hp⟩ : PrimeSpectrum S) ∈ Module.support S M) ∧
        (∀ j : Fin t, ∃ x ∈ ℳ (a j), x ≠ 0) ∧
          ∀ j : Fin t, StepQuotProp ℳ (F j.castSucc) (F j.succ) (p j) (a j) := by
    intro U; induction U using (IsNoetherian.wellFoundedGT (R := S) (M := M)).induction with
    | ind U ih =>
      intro hU; by_cases htop : U = ⊤
      · subst htop; exact ⟨0, fun _ ↦ ⊤, Fin.elim0, Fin.elim0, rfl, rfl, fun j ↦ Fin.elim0 j,
          fun _ ↦ Submodule.isHomogeneous_top ℳ, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j,
          fun j ↦ Fin.elim0 j⟩
      · obtain ⟨U', p₀, hp₀, a₀, hlt, hU'_hom, hp₀_hom, hp₀_supp, ha₀, e₀, he₀⟩ :=
          exists_graded_prime_step ℳ U htop hU
        obtain ⟨t, F', p', a', hF'0, hF't, hF'mono, hF'hom, hp', ha', he'⟩ := ih U' hlt hU'_hom
        let iso : (↥(F' 0) ⧸ U.comap (F' 0).subtype) ≃ₗ[S] (↥U' ⧸ U.comap U'.subtype) :=
          Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq _ _ hF'0)
            (by ext ⟨x, hx⟩; simp [Submodule.mem_comap])
        refine ⟨t + 1, Fin.cons U F', Fin.cons p₀ p', Fin.cons a₀ a', rfl, by simpa using hF't,
          Fin.cases (by simpa [hF'0] using hlt.le) (fun k ↦ by simpa using hF'mono k),
          Fin.cases hU hF'hom, Fin.cases ⟨hp₀, hp₀_hom, hp₀_supp⟩ hp', Fin.cases ha₀ ha', ?_⟩
        intro j; refine Fin.cases ?_ (fun k ↦ he' k) j
        refine ⟨iso.trans e₀, fun c v ↦ ⟨fun ⟨y, hyℳ, hy, hyv⟩ ↦ ?_, fun h ↦ ?_⟩⟩
        · exact (he₀ c (iso v)).mp ⟨y, hyℳ, by simpa [hF'0] using hy, by rw [← hyv]; rfl⟩
        · obtain ⟨y, hyℳ, hyU', hy_eq⟩ := (he₀ c (iso v)).mpr h
          have hy0 : y ∈ (Fin.cons U F' : Fin (t + 2) →
              Submodule S M) (Fin.succ (0 : Fin (t + 1))) := by
            rw [Fin.cons_succ, hF'0]; exact hyU'
          exact ⟨y, hyℳ, hy0, iso.injective
            (by change Submodule.Quotient.mk ⟨y, hyU'⟩ = iso v; exact hy_eq)⟩
  exact hfrom ⊥ (Submodule.isHomogeneous_bot ℳ)

private lemma finrank_quotient_eq_sum_filtration {K τ M : Type*} [Field K] [Finite τ]
    [AddCommGroup M] [Module K M] [Module (MvPolynomial τ K) M]
    [IsScalarTower K (MvPolynomial τ K) M] [Module.Finite (MvPolynomial τ K) M]
    (ℳ : ℤ → Submodule K M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul (gradedZPiece K τ) ℳ]
    {t : ℕ} (F : Fin (t + 1) → Submodule (MvPolynomial τ K) M)
    (p : Fin t → Ideal (MvPolynomial τ K)) (a : Fin t → ℤ) (hF0 : F 0 = ⊥)
    (hFt : F (Fin.last t) = ⊤) (hFmono : ∀ j : Fin t, F j.castSucc ≤ F j.succ)
    (he : ∀ j : Fin t, StepQuotProp ℳ (F j.castSucc) (F j.succ) (p j) (a j)) (c : ℤ) :
    Module.finrank K (ℳ c) = ∑ j : Fin t, Module.finrank K (qPiece K τ (p j) (c - a j)) := by
  classical
  let S := MvPolynomial τ K
  let W : Fin (t + 1) → Submodule K (ℳ c) := fun i ↦ ((F i).restrictScalars K).comap (ℳ c).subtype
  have hW0 : W 0 = ⊥ := by ext ⟨_, _⟩; simp [W, hF0]
  have hWt : W (Fin.last t) = ⊤ := by ext ⟨_, _⟩; simp [W, hFt]
  have _ : Module.Finite K (ℳ c) := moduleFinite_gradedPiece (τ := τ) ℳ c
  have hstep (j : Fin t) : Module.finrank K (W j.succ) =
      Module.finrank K (W j.castSucc) + Module.finrank K (qPiece K τ (p j) (c - a j)) := by
    obtain ⟨e, he_prop⟩ := he j; let eK := e.toLinearMap.restrictScalars K
    let φ : ↥(W j.succ) →ₗ[K] (S ⧸ p j) :=
      { toFun := fun ⟨⟨x, _⟩, hxF⟩ ↦ eK (Submodule.Quotient.mk ⟨x, hxF⟩)
        map_add' := fun ⟨⟨x, _⟩, hxF⟩ ⟨⟨y, _⟩, hyF⟩ ↦ by
          change eK (Submodule.Quotient.mk (⟨x, hxF⟩ + ⟨y, hyF⟩)) = _; simp [map_add]
        map_smul' := fun k ⟨⟨x, _⟩, hxF⟩ ↦ by
          change eK (Submodule.Quotient.mk (k • ⟨x, hxF⟩)) = _
          rw [Submodule.Quotient.mk_smul, map_smul]; rfl }
    have hrange : LinearMap.range φ = qPiece K τ (p j) (c - a j) := by
      ext z; rw [LinearMap.mem_range, TauCeti.GradedAlgebra.mem_quotientPiece_iff]
      refine ⟨fun ⟨⟨⟨x, hxℳ⟩, hxF⟩, hzx⟩ ↦ hzx ▸ (he_prop c (Submodule.Quotient.mk ⟨x, hxF⟩)).mp
        ⟨x, hxℳ, hxF, rfl⟩, fun ⟨r, hr, hzr⟩ ↦ by
        obtain ⟨y, hyℳ, hyF, hy_eq⟩ :=
          (he_prop c (e.symm (Ideal.Quotient.mk (p j) r))).mpr ⟨r, hr, by simp⟩
        exact ⟨⟨⟨y, hyℳ⟩, hyF⟩, hzr ▸ show e (Submodule.Quotient.mk ⟨y, hyF⟩) = _ by
          rw [hy_eq, e.apply_symm_apply]⟩⟩
    have hker : LinearMap.ker φ = (W j.castSucc).comap (W j.succ).subtype := by
      ext ⟨⟨x, _⟩, _⟩; simp [φ, eK, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap, W]
    have heq : (↥(W j.succ) ⧸ (W j.castSucc).comap (W j.succ).subtype) ≃ₗ[K]
        ↥(qPiece K τ (p j) (c - a j)) :=
      (Submodule.quotEquivOfEq _ _ hker).symm.trans
        ((LinearMap.quotKerEquivRange φ).trans (LinearEquiv.ofEq _ _ hrange))
    have _ : Module.Finite K ↥(W j.succ) := inferInstance
    have hsub := Submodule.finrank_quotient_add_finrank ((W j.castSucc).comap (W j.succ).subtype)
    rw [heq.finrank_eq, (Submodule.comapSubtypeEquivOfLe (R := K)
      (fun _ hx ↦ hFmono j hx)).finrank_eq, add_comm] at hsub
    exact hsub.symm
  have htel : ∀ k : ℕ, ∀ hk : k ≤ t, Module.finrank K (W ⟨k, Nat.lt_succ_of_le hk⟩) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin t ↦ j.1 < k),
        Module.finrank K (qPiece K τ (p j) (c - a j)) := by
    intro k hk; induction k with
    | zero =>
      rw [show (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (t + 1)) = 0 from rfl, hW0, finrank_bot]; simp
    | succ k ihk =>
      let j₀ : Fin t := ⟨k, hk⟩
      have hfilt : Finset.univ.filter (fun j : Fin t ↦ j.1 < k + 1) =
          insert j₀ (Finset.univ.filter (fun j : Fin t ↦ j.1 < k)) := by
        ext j; simp only [j₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [show (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (t + 1)) = j₀.succ from rfl, hstep j₀,
        ← show (⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ : Fin (t + 1)) = j₀.castSucc from rfl,
        ihk (Nat.le_of_succ_le hk), hfilt, Finset.sum_insert (by simp [j₀]), add_comm]
  have htop := htel t le_rfl
  rw [show (⟨t, Nat.lt_succ_of_le le_rfl⟩ : Fin (t + 1)) = Fin.last t from rfl,
    hWt, finrank_top] at htop
  simpa using htop

private noncomputable def quotientPieceFactor {K τ : Type*} [Field K]
    {p q : Ideal (MvPolynomial τ K)} (hpq : p ≤ q) (d : ℤ) :
    ↥(qPiece K τ p d) →ₗ[K] ↥(qPiece K τ q d) where
  toFun := fun ⟨y, hy⟩ ↦ ⟨Ideal.Quotient.factor hpq y, by
    obtain ⟨f, hf, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hy
    exact TauCeti.GradedAlgebra.mk_mem_quotientPiece _ q hf⟩
  map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Subtype.ext (map_add _ _ _)
  map_smul' := fun k ⟨a, _⟩ ↦ Subtype.ext (by
    rcases Ideal.Quotient.mk_surjective a with ⟨x, rfl⟩
    change Ideal.Quotient.factor hpq (k • Ideal.Quotient.mk p x) =
      k • Ideal.Quotient.factor hpq (Ideal.Quotient.mk p x)
    rw [← Ideal.Quotient.mkₐ_eq_mk K p, ← map_smul, Ideal.Quotient.mkₐ_eq_mk]; rfl)

private lemma homogeneous_prime_le_idealOfVars {K τ : Type*} [Field K]
    {p : Ideal (MvPolynomial τ K)} [p.IsPrime] (hp : p.IsHomogeneous (gradedZPiece K τ)) :
    p ≤ MvPolynomial.idealOfVars τ K := by
  intro f hf; rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker, MvPolynomial.constantCoeff_eq]
  have h0 : (DirectSum.decompose (gradedZPiece K τ) f 0 : MvPolynomial τ K) ∈ p :=
    hp.mem_iff.mp hf 0
  rw [decompose_gradedZPiece_zero] at h0
  by_contra hne; exact ‹p.IsPrime›.ne_top ((Ideal.eq_top_iff_one p).mpr (by
    simpa [← map_mul, inv_mul_cancel₀ hne] using p.mul_mem_left (C (f.coeff 0)⁻¹) h0))

private lemma quotientGradedPiece_finrank_idealOfVars {K τ : Type*} [Field K] (n : ℕ) :
    Module.finrank K (qPiece K τ (MvPolynomial.idealOfVars τ K) (n : ℤ)) =
      if n = 0 then 1 else 0 := by
  have hm_prime := MvPolynomial.isPrime_idealOfVars τ K
  split_ifs with hn
  · subst hn; rw [Nat.cast_zero]
    have h1 : (1 : MvPolynomial τ K ⧸ MvPolynomial.idealOfVars τ K) ≠ 0 := by
      rw [Ne, ← map_one (Ideal.Quotient.mk (MvPolynomial.idealOfVars τ K)),
        Ideal.Quotient.eq_zero_iff_mem]
      exact hm_prime.ne_top ∘ (Ideal.eq_top_iff_one (MvPolynomial.idealOfVars τ K)).mpr
    have heq := TauCeti.GradedAlgebra.quotientPiece_eq_span_image (gradedZPiece K τ)
      (MvPolynomial.idealOfVars τ K) (gradedZPiece_zero K τ)
    rw [Set.image_singleton, map_one] at heq
    rw [(LinearEquiv.ofEq _ _ heq).finrank_eq]; exact finrank_span_singleton h1
  · have hbot : qPiece K τ (MvPolynomial.idealOfVars τ K) (n : ℤ) = ⊥ := by
      rw [TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff]; intro y hy
      rw [← Submodule.restrictScalars_mem K,
        ← iSup_pos_gradedZPiece_eq_restrictScalars_idealOfVars (K := K) τ]
      exact Submodule.mem_iSup_of_mem (n : ℤ)
        (Submodule.mem_iSup_of_mem (Int.natCast_pos.mpr (Nat.pos_of_ne_zero hn)) hy)
    rw [hbot, finrank_bot]

private lemma quotientGradedPiece_succ_finrank_of_X_notMem {K τ : Type*} [Field K] [Finite τ]
    {p : Ideal (MvPolynomial τ K)} [p.IsPrime] (hp : p.IsHomogeneous (gradedZPiece K τ))
    {i : τ} (hi : X i ∉ p) (m : ℕ) :
    Module.finrank K (qPiece K τ p ((m + 1 : ℕ) : ℤ)) =
      Module.finrank K (qPiece K τ p (m : ℤ)) +
      Module.finrank K (qPiece K τ (p ⊔ Ideal.span {X i}) ((m + 1 : ℕ) : ℤ)) := by classical
  let J := p ⊔ Ideal.span {X i}
  have hx1 : (X i : MvPolynomial τ K) ∈ gradedZPiece K τ 1 := MvPolynomial.isHomogeneous_X K i
  let mulX : ↥(qPiece K τ p (m : ℤ)) →ₗ[K] ↥(qPiece K τ p ((m + 1 : ℕ) : ℤ)) :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨y * Ideal.Quotient.mk p (X i), by
        have h := TauCeti.GradedAlgebra.mul_mem_quotientPiece (gradedZPiece K τ) p hy
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece (gradedZPiece K τ) p hx1)
        rwa [← Nat.cast_succ] at h⟩
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Subtype.ext (add_mul _ _ _)
      map_smul' := fun k ⟨a, _⟩ ↦ Subtype.ext (smul_mul_assoc k a _) }
  have hmulX_inj : Function.Injective mulX := fun ⟨_, _⟩ ⟨_, _⟩ hab ↦ Subtype.ext
    (mul_right_cancel₀ (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem] :
      (Ideal.Quotient.mk p (X i) : MvPolynomial τ K ⧸ p) ≠ 0) (congrArg Subtype.val hab))
  let qMap := quotientPieceFactor (le_sup_left : p ≤ J) ((m + 1 : ℕ) : ℤ)
  have hqMap_surj : Function.Surjective qMap := fun ⟨_, hz⟩ ↦ by
    obtain ⟨f, hf, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hz
    exact ⟨⟨Ideal.Quotient.mk p f, TauCeti.GradedAlgebra.mk_mem_quotientPiece _ p hf⟩, rfl⟩
  have hker_eq_range : LinearMap.ker qMap = LinearMap.range mulX := by
    ext ⟨y, hy⟩; rw [LinearMap.mem_ker, LinearMap.mem_range]
    obtain ⟨f, hf, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hy
    refine ⟨fun h0 ↦ ?_, fun ⟨⟨w, hw⟩, hweq⟩ ↦ ?_⟩
    · obtain ⟨g, hg, z, hz, hfg⟩ := Submodule.mem_sup.mp
        ((Ideal.Quotient.eq_zero_iff_mem).mp (congrArg Subtype.val h0))
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      have hdec := congrArg (fun w ↦ (DirectSum.decompose (gradedZPiece K τ) w
        ((m + 1 : ℕ) : ℤ) : MvPolynomial τ K)) hfg
      rw [DirectSum.decompose_of_mem_same _ hf, DirectSum.decompose_add, DirectSum.add_apply,
        Submodule.coe_add, Nat.cast_succ, ← smul_eq_mul s (X i),
        DirectSum.coe_decompose_smul_add_of_right_mem (𝒜 := gradedZPiece K τ)
          (ℳ := gradedZPiece K τ) hx1, smul_eq_mul] at hdec
      let s₀ := (DirectSum.decompose (gradedZPiece K τ) s (m : ℤ) : MvPolynomial τ K)
      refine ⟨⟨Ideal.Quotient.mk p s₀, TauCeti.GradedAlgebra.mk_mem_quotientPiece _ p
        (DirectSum.decompose (gradedZPiece K τ) s (m : ℤ)).2⟩, Subtype.ext ?_⟩
      change Ideal.Quotient.mk p s₀ * Ideal.Quotient.mk p (X i) = Ideal.Quotient.mk p f
      rw [← map_mul, Ideal.Quotient.eq, show s₀ * X i - f =
        -(DirectSum.decompose (gradedZPiece K τ) g ((m + 1 : ℕ) : ℤ) : MvPolynomial τ K) by
          dsimp only [s₀]; rw [← hdec, Nat.cast_succ]; ring]
      exact p.neg_mem (hp.mem_iff.mp hg ((m + 1 : ℕ) : ℤ))
    · have hweq' : w * Ideal.Quotient.mk p (X i) = Ideal.Quotient.mk p f :=
      congrArg Subtype.val hweq
      obtain ⟨s, _, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hw
      refine Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr ?_)
      rw [← map_mul, Ideal.Quotient.eq] at hweq'; rw [show f = s * X i - (s * X i - f) by ring]
      exact J.sub_mem (Ideal.mem_sup_right (Ideal.mul_mem_left _ s
        (Ideal.mem_span_singleton_self (X i)))) (Ideal.mem_sup_left hweq')
  have hdim := LinearMap.finrank_range_add_finrank_ker qMap
  rw [LinearMap.range_eq_top.mpr hqMap_surj, finrank_top, hker_eq_range,
    ← (LinearEquiv.ofInjective mulX hmulX_inj).finrank_eq, add_comm] at hdim
  exact hdim.symm

private lemma quotientGradedPiece_finrank_eq_sum_of_X_notMem {K τ : Type*} [Field K] [Finite τ]
    {p : Ideal (MvPolynomial τ K)} [p.IsPrime] (hp : p.IsHomogeneous (gradedZPiece K τ))
    {i : τ} (hi : X i ∉ p) (m : ℕ) :
    Module.finrank K (qPiece K τ p (m : ℤ)) =
      ∑ l ∈ Finset.range (m + 1), Module.finrank K (qPiece K τ (p ⊔ Ideal.span {X i}) (l : ℤ)) := by
  induction m with
  | zero =>
    let J := p ⊔ Ideal.span {X i}; let qMap := quotientPieceFactor (le_sup_left : p ≤ J) (0 : ℤ)
    have hbij : Function.Bijective qMap := ⟨fun ⟨_, ha⟩ ⟨_, hb⟩ hab ↦ by
      obtain ⟨fa, hfa, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp ha
      obtain ⟨fb, hfb, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hb
      have hdiff : fa - fb ∈ J := (Ideal.Quotient.eq_zero_iff_mem).mp
        (by simpa [qMap, quotientPieceFactor, Subtype.ext_iff, map_sub, sub_eq_zero] using hab)
      obtain ⟨g, hg, z, hz, hfg⟩ := Submodule.mem_sup.mp hdiff
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hz
      have hdec :=
        congrArg (fun w ↦ (DirectSum.decompose (gradedZPiece K τ) w 0 : MvPolynomial τ K)) hfg
      rw [DirectSum.decompose_of_mem_same _ ((gradedZPiece K τ 0).sub_mem hfa hfb),
        DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add,
        decompose_gradedZPiece_zero, decompose_gradedZPiece_zero, ← MvPolynomial.constantCoeff_eq,
        ← MvPolynomial.constantCoeff_eq, map_mul, MvPolynomial.constantCoeff_X, mul_zero, map_zero,
        add_zero] at hdec
      have hg0 : C (g.coeff 0) ∈ p := by
        simpa [decompose_gradedZPiece_zero] using hp.mem_iff.mp hg 0
      rw [← MvPolynomial.constantCoeff_eq] at hg0
      exact Subtype.ext (Ideal.Quotient.eq.mpr (hdec ▸ hg0)), fun ⟨_, hz⟩ ↦ by
        obtain ⟨f, hf, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hz
        exact ⟨⟨Ideal.Quotient.mk p f, TauCeti.GradedAlgebra.mk_mem_quotientPiece _ p hf⟩, rfl⟩⟩
    simpa using (LinearEquiv.ofBijective qMap hbij).finrank_eq
  | succ m ih => rw [quotientGradedPiece_succ_finrank_of_X_notMem hp hi m, ih,
    ← Finset.sum_range_succ]

private lemma exists_nat_ringKrullDim_quotient {K τ : Type*} [Field K] [Finite τ]
    (p : Ideal (MvPolynomial τ K)) [p.IsPrime] :
    ∃ n : ℕ, ringKrullDim (MvPolynomial τ K ⧸ p) = (n : WithBot ℕ∞) := by
  obtain ⟨d, hd⟩ := WithBot.ne_bot_iff_exists.mp (ne_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe 0)
    (Order.krullDim_nonneg : (0 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial τ K ⧸ p))))
  have hd_lt : d < ⊤ := by
    rw [← WithBot.coe_lt_coe, hd]; exact TauCeti.ringKrullDim_lt_top_of_finiteType K _
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hd_lt.ne
  exact ⟨n, by change Order.krullDim _ = _; rw [← hd, ← hn]; rfl⟩

private lemma exists_nat_height_poly {K τ : Type*} [Field K] [Finite τ]
    (p : Ideal (MvPolynomial τ K)) [p.IsPrime] : ∃ h : ℕ, (h : ℕ∞) = p.height :=
  ENat.ne_top_iff_exists.mp (WithBot.coe_lt_coe.mp (lt_of_le_of_lt
    (Ideal.height_le_ringKrullDim_of_isPrime (I := p))
    (TauCeti.ringKrullDim_lt_top_of_finiteType K (MvPolynomial τ K)))).ne

private lemma ringKrullDim_quotient_lt_of_lt {K τ : Type*} [Field K] [Finite τ]
    {p q : Ideal (MvPolynomial τ K)} [p.IsPrime] [q.IsPrime] (hpq : p < q) :
    ringKrullDim (MvPolynomial τ K ⧸ q) + 1 ≤ ringKrullDim (MvPolynomial τ K ⧸ p) := by
  have hp_sum := Ideal.height_add_ringKrullDim_quotient_of_finiteType K p
  have hq_sum := Ideal.height_add_ringKrullDim_quotient_of_finiteType K q
  have hht : p.height + 1 ≤ q.height := Ideal.height_add_one_le_of_lt_of_isPrime hpq
  obtain ⟨qh, hqh⟩ := exists_nat_height_poly q; obtain ⟨ph, hph⟩ := exists_nat_height_poly p
  obtain ⟨pn, hpn⟩ := exists_nat_ringKrullDim_quotient p
  obtain ⟨qn, hqn⟩ := exists_nat_ringKrullDim_quotient q
  have hph_lt : ph + 1 ≤ qh := by
    rw [← hph, ← hqh, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_le] at hht; exact hht
  have hsum_nat : qh + qn = ph + pn := by
    rw [← hp_sum, ← hqh, ← hph, hqn, hpn] at hq_sum
    exact Nat.cast_injective (WithBot.coe_injective hq_sum)
  rw [hqn, hpn]; exact_mod_cast (by omega : qn + 1 ≤ pn)

private lemma finrank_quotientPiece_shift_le {K τ : Type*} [Field K]
    (q : Ideal (MvPolynomial τ K)) {b a : ℤ} (hba : b ≤ a) (k : ℕ) :
    ∑ m ∈ Finset.range (k + 1), Module.finrank K (qPiece K τ q (b + (m : ℤ) - a)) ≤
      ∑ n ∈ Finset.range (k + 1), Module.finrank K (qPiece K τ q (n : ℤ)) := by
  let s := (a - b).toNat
  have hfilt : ∑ m ∈ Finset.range (k + 1), Module.finrank K (qPiece K τ q (b + (m : ℤ) - a)) =
      ∑ m ∈ (Finset.range (k + 1)).filter (s ≤
        ·), Module.finrank K (qPiece K τ q (((m - s : ℕ) : ℤ))) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs with hm
    · rw [show b + (m : ℤ) - a = ((m - s : ℕ) : ℤ) by omega]
    · have hbot : qPiece K τ q (b + (m : ℤ) - a) = ⊥ := by
        rw [TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff]; intro y hy
        rw [gradedZPiece_of_neg K τ (by omega), Submodule.mem_bot] at hy; simp [hy]
      rw [hbot, finrank_bot]
  rw [hfilt]
  refine Finset.sum_le_sum_of_injOn (fun m ↦ m - s)
    (fun m₁ hm₁ m₂ hm₂ h ↦ by
      simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂; dsimp only at h
      have hs1 : s ≤ m₁ := hm₁.2; have hs2 : s ≤ m₂ := hm₂.2; omega)
    (fun n hn ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      rw [Finset.mem_filter, Finset.mem_range] at hm; exact Finset.mem_range.mpr (by omega))
    (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ Nat.zero_le _)

private lemma finrank_quotientPiece_le_shift {K τ : Type*} [Field K]
    (q : Ideal (MvPolynomial τ K)) {b a : ℤ} (hba : b ≤ a) (k : ℕ) :
    ∑ l ∈ Finset.range (k + 1), Module.finrank K (qPiece K τ q (l : ℤ)) ≤
      ∑ m ∈ Finset.range (k + (a - b).toNat + 1), Module.finrank K (qPiece K τ q (b +
        (m : ℤ) - a)) := by
  let s := (a - b).toNat
  refine Finset.sum_le_sum_of_injOn (fun l ↦ s + l) (fun _ _ _ _ h ↦ add_left_cancel h)
    (fun m hm ↦ by
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hm
      exact Finset.mem_range.mpr (by rw [Finset.mem_range] at hl; omega))
    (fun l _ ↦ by rw [show b + ((s + l : ℕ) : ℤ) - a =
      (l : ℤ) by omega]) (fun _ _ _ ↦ Nat.zero_le _)

private lemma sup_span_X_isHomogeneous {K τ : Type*} [CommSemiring K] {p : Ideal (MvPolynomial τ K)}
    (hp : p.IsHomogeneous (gradedZPiece K τ)) (i : τ) :
    (p ⊔ Ideal.span {X i}).IsHomogeneous (gradedZPiece K τ) :=
  Ideal.IsHomogeneous.sup hp (Ideal.homogeneous_span _ _ fun _ hx ↦
    ⟨1, Set.mem_singleton_iff.mp hx ▸ MvPolynomial.isHomogeneous_X K i⟩)

private lemma exists_X_notMem_of_ne_idealOfVars {K τ : Type*} [Field K]
    {p : Ideal (MvPolynomial τ K)} (hm : p ≠ MvPolynomial.idealOfVars τ K)
    (hle : p ≤ MvPolynomial.idealOfVars τ K) : ∃ i : τ, X i ∉ p := by
  by_contra h; push Not at h
  exact hm (le_antisymm hle (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)))

private lemma ringKrullDim_idealOfVars_eq_zero {K τ : Type*} [Field K] :
    ringKrullDim (MvPolynomial τ K ⧸ MvPolynomial.idealOfVars τ K) = 0 := by
  let eAlg : (MvPolynomial τ K ⧸ MvPolynomial.idealOfVars τ K) ≃+* K :=
    (Ideal.quotEquivOfEq (MvPolynomial.ker_constantCoeff (σ := τ) (R := K)).symm).trans
      (RingHom.quotientKerEquivOfSurjective (fun c ↦ ⟨C c, by simp⟩))
  rw [ringKrullDim_eq_of_ringEquiv eAlg, ringKrullDim_eq_zero_of_field]

private lemma exists_finrank_sum_le_prime {K τ : Type*} [Field K] [Finite τ] :
    ∀ (d : ℕ) (p : Ideal (MvPolynomial τ K)) [p.IsPrime], p.IsHomogeneous (gradedZPiece K τ) →
      ringKrullDim (MvPolynomial τ K ⧸ p) ≤ (d : WithBot ℕ∞) →
      ∃ C : ℕ, ∀ k : ℕ, ∑ m ∈ Finset.range (k + 1), Module.finrank K (qPiece K τ p (m : ℤ)) ≤
        C * (k + 1) ^ d := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro p hp_prime hp_hom hdim
    by_cases hm : p = MvPolynomial.idealOfVars τ K
    · subst hm; refine ⟨1, fun k ↦ ?_⟩; simp_rw [quotientGradedPiece_finrank_idealOfVars]
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos k))
        (fun _ _ hm0 ↦ by simp [hm0])]; simp [Nat.one_le_pow]
    · have hle_m := homogeneous_prime_le_idealOfVars hp_hom
      have hd_pos : 0 < d := by
        have _ := MvPolynomial.isPrime_idealOfVars τ K
        have hlt1 := ringKrullDim_quotient_lt_of_lt (lt_of_le_of_ne hle_m hm)
        rw [ringKrullDim_idealOfVars_eq_zero, zero_add] at hlt1
        have h1d : (1 : ℕ) ≤ d := by exact_mod_cast hlt1.trans hdim
        omega
      obtain ⟨i, hi⟩ := exists_X_notMem_of_ne_idealOfVars hm hle_m
      let J : Ideal (MvPolynomial τ K) := p ⊔ Ideal.span {X i}
      let _ : DirectSum.Decomposition (qPiece K τ J) :=
        (TauCeti.GradedAlgebra.isInternal_quotientPiece (gradedZPiece K τ) J
          (sup_span_X_isHomogeneous hp_hom i)).chooseDecomposition
      let _ : SetLike.GradedSMul (gradedZPiece K τ) (qPiece K τ J) :=
        { smul_mem := fun {c₁ c₂ _ _} ha hy ↦ by
            rw [Algebra.smul_def]
            exact TauCeti.GradedAlgebra.mul_mem_quotientPiece (gradedZPiece K τ) J
              (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ J ha) hy }
      obtain ⟨t, F, q, a, hF0, hFt, hFmono, _, hq_info, ha_nz, he⟩ :=
        exists_graded_module_prime_filtration (τ := τ) (qPiece K τ J)
      have hbound_j (j : Fin t) : ∃ Cj : ℕ, ∀ k : ℕ,
          ∑ l ∈ Finset.range (k + 1), Module.finrank K (qPiece K τ (q j) ((l : ℤ) - a j)) ≤
            Cj * (k + 1) ^ (d - 1) := by
        obtain ⟨hq_prime, hq_hom, hq_supp⟩ := hq_info j
        have hJ_le_q : J ≤ q j := by
          rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus] at hq_supp
          intro r hr; refine hq_supp (Module.mem_annihilator.mpr fun z ↦ ?_)
          rcases Ideal.Quotient.mk_surjective z with ⟨w, rfl⟩
          change Ideal.Quotient.mk J (r * w) = 0; rw [Ideal.Quotient.eq_zero_iff_mem]
          exact J.mul_mem_right w hr
        have hp_lt_q : p < q j := lt_of_lt_of_le (lt_of_le_of_ne le_sup_left fun heq ↦ hi
          (heq.symm ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self (X i)))) hJ_le_q
        obtain ⟨qn, hqn⟩ := exists_nat_ringKrullDim_quotient (q j)
        have hlt := (ringKrullDim_quotient_lt_of_lt hp_lt_q).trans hdim; rw [hqn] at hlt
        have hq_dim : ringKrullDim (MvPolynomial τ K ⧸ q j) ≤ ((d - 1 : ℕ) : WithBot ℕ∞) := by
          rw [hqn]; have hnat : qn + 1 ≤ d := by exact_mod_cast hlt
          exact_mod_cast (by omega : qn ≤ d - 1)
        obtain ⟨Cj, hCj⟩ := ih (d - 1) (Nat.sub_lt hd_pos Nat.one_pos) (q j) hq_hom hq_dim
        have ha_nonneg : 0 ≤ a j := by
          obtain ⟨x, hx, hxz⟩ := ha_nz j; by_contra hlt_a; push Not at hlt_a
          obtain ⟨y, hy, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
          rw [gradedZPiece_of_neg K τ hlt_a, Submodule.mem_bot] at hy; simp [hy] at hxz
        refine ⟨Cj, fun k ↦ ?_⟩
        have h0 := (finrank_quotientPiece_shift_le (q j) ha_nonneg k).trans (hCj k)
        rwa [Finset.sum_congr rfl fun m _ ↦
          (LinearEquiv.ofEq _ _ (by rw [zero_add])).finrank_eq] at h0
      choose Cj hCj using hbound_j
      refine ⟨∑ j : Fin t, Cj j, fun k ↦ ?_⟩
      have hfl (m : ℕ) :=
        finrank_quotient_eq_sum_filtration (qPiece K τ J) F q a hF0 hFt hFmono he m
      calc ∑ m ∈ Finset.range (k + 1), Module.finrank K (qPiece K τ p (m : ℤ))
          = ∑ m ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (m + 1),
              Module.finrank K (qPiece K τ J (l : ℤ)) :=
            Finset.sum_congr rfl fun m _ ↦
              quotientGradedPiece_finrank_eq_sum_of_X_notMem hp_hom hi m
        _ ≤ ∑ _m ∈ Finset.range (k + 1), (∑ j : Fin t, Cj j) * (k + 1) ^ (d - 1) :=
            Finset.sum_le_sum fun m hm ↦ by
              have hle_k : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
              calc ∑ l ∈ Finset.range (m + 1), Module.finrank K (qPiece K τ J (l : ℤ))
                  = ∑ j : Fin t, ∑ l ∈ Finset.range (m + 1),
                      Module.finrank K (qPiece K τ (q j) ((l : ℤ) - a j)) := by
                    rw [Finset.sum_congr rfl fun l _ ↦ hfl l]; exact Finset.sum_comm
                _ ≤ ∑ j : Fin t, Cj j * (m + 1) ^ (d - 1) := Finset.sum_le_sum fun j _ ↦ hCj j m
                _ ≤ ∑ j : Fin t, Cj j * (k + 1) ^ (d - 1) := Finset.sum_le_sum fun j _ ↦
                    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hle_k) _)
                _ = (∑ j : Fin t, Cj j) * (k + 1) ^ (d - 1) := (Finset.sum_mul _ _ _).symm
        _ = (∑ j : Fin t, Cj j) * (k + 1) ^ d := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_left_comm, ← pow_succ',
              Nat.sub_add_cancel hd_pos]

private lemma choose_le_finrank_sum_prime {K τ : Type*} [Field K] [Finite τ] :
    ∀ (e : ℕ) (p : Ideal (MvPolynomial τ K)) [p.IsPrime], p.IsHomogeneous (gradedZPiece K τ) →
      (e : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial τ K ⧸ p) →
      ∀ k : ℕ, (k + e).choose e ≤
        ∑ m ∈ Finset.range (k + 1), Module.finrank K (qPiece K τ p (m : ℤ)) := by
  intro e; induction e with
  | zero =>
    intro p hp_prime _ _ k; rw [add_zero, Nat.choose_zero_right]
    have h1 : (1 : MvPolynomial τ K ⧸ p) ≠ 0 := by
      rw [Ne, ← map_one (Ideal.Quotient.mk p), Ideal.Quotient.eq_zero_iff_mem]
      exact hp_prime.ne_top ∘ (Ideal.eq_top_iff_one p).mpr
    have hpos : 0 < Module.finrank K (qPiece K τ p (0 : ℤ)) :=
      (@Module.finrank_pos_iff K ↥(qPiece K τ p (0 : ℤ)) _ _ _ _).mpr ⟨⟨⟨1,
        TauCeti.GradedAlgebra.mk_mem_quotientPiece (gradedZPiece K τ) p
          SetLike.GradedOne.one_mem⟩, 0, fun h ↦ h1 (congrArg Subtype.val h)⟩⟩
    exact (Nat.succ_le_of_lt hpos).trans (Finset.single_le_sum
      (f := fun m : ℕ ↦ Module.finrank K (qPiece K τ p (m : ℤ))) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.succ_pos k)))
  | succ e ih =>
    intro p hp_prime hp_hom hdim k; let S := MvPolynomial τ K
    have hm : p ≠ MvPolynomial.idealOfVars τ K := by
      intro heq; subst heq; rw [ringKrullDim_idealOfVars_eq_zero] at hdim
      have hle : e + 1 ≤ 0 := by exact_mod_cast hdim
      omega
    have hle_m := homogeneous_prime_le_idealOfVars hp_hom
    obtain ⟨i, hi⟩ := exists_X_notMem_of_ne_idealOfVars hm hle_m
    let J := p ⊔ Ideal.span {X i}; have _ := MvPolynomial.isPrime_idealOfVars τ K
    obtain ⟨q, hq_min, _⟩ := Ideal.exists_minimalPrimes_le (sup_le hle_m (Ideal.span_le.mpr
      fun _ (h : _ = X i) ↦ h ▸ Ideal.subset_span ⟨i, rfl⟩) : J ≤ MvPolynomial.idealOfVars τ K)
    have _ : q.IsPrime := hq_min.isPrime
    have hq_hom := Ideal.IsHomogeneous.isHomogeneous_of_mem_minimalPrimes
      (sup_span_X_isHomogeneous hp_hom i) hq_min
    have hq_dim : (e : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ q) := by
      have hmap_ht := Ideal.map_height_le_one_of_mem_minimalPrimes hq_min
      have _ : IsDomain (S ⧸ p) := Ideal.Quotient.isDomain p
      have _ : (q.map (Ideal.Quotient.mk p)).IsPrime :=
        Ideal.isPrime_map_quotientMk_of_isPrime (le_sup_left.trans hq_min.le)
      have hsum :=
        Ideal.height_add_ringKrullDim_quotient_of_finiteType K (q.map (Ideal.Quotient.mk p))
      rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE
        (le_sup_left.trans hq_min.le))] at hsum
      have hle_sum : ringKrullDim (S ⧸ p) ≤ 1 + ringKrullDim (S ⧸ q) := by
        rw [← hsum]; exact add_le_add_left (by exact_mod_cast hmap_ht) _
      obtain ⟨qn, hqn⟩ := exists_nat_ringKrullDim_quotient q
      have he1 := hdim.trans hle_sum; rw [hqn] at he1 ⊢
      have hnat : e + 1 ≤ 1 + qn := by exact_mod_cast he1
      exact_mod_cast (by omega : e ≤ qn)
    have hsurj_piece (l : ℕ) :
        Module.finrank K (qPiece K τ q (l : ℤ)) ≤ Module.finrank K (qPiece K τ J (l : ℤ)) :=
      (quotientPieceFactor hq_min.le (l : ℤ)).finrank_le_finrank_of_surjective fun ⟨_, hz⟩ ↦ by
        obtain ⟨g, hg, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hz
        exact ⟨⟨Ideal.Quotient.mk J g, TauCeti.GradedAlgebra.mk_mem_quotientPiece _ J hg⟩, rfl⟩
    calc (k + (e + 1)).choose (e + 1)
        = ∑ m ∈ Finset.range (k + 1), (m + e).choose e := by
          rw [← add_assoc, ← Nat.sum_range_add_choose]
      _ ≤ ∑ m ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (m + 1),
            Module.finrank K (qPiece K τ q (l : ℤ)) :=
              Finset.sum_le_sum fun m _ ↦ ih q hq_hom hq_dim m
      _ ≤ ∑ m ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (m + 1),
            Module.finrank K (qPiece K τ J (l : ℤ)) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun l _ ↦ hsurj_piece l
      _ = ∑ m ∈ Finset.range (k + 1), Module.finrank K (qPiece K τ p (m : ℤ)) :=
          Finset.sum_congr rfl fun m _ ↦
            (quotientGradedPiece_finrank_eq_sum_of_X_notMem hp_hom hi m).symm

/-- **Support dimension bounds graded Hilbert growth**: if every prime in `Module.support S M` has
quotient Krull dimension at most `d`, cumulative `K`-dimension grows at most as `C * (k +
  1) ^ d`. -/
theorem exists_finrank_sum_le_of_supportDim_le {K τ M : Type*} [Field K] [Finite τ]
    [AddCommGroup M] [Module K M] [Module (MvPolynomial τ K) M]
    [IsScalarTower K (MvPolynomial τ K) M] [Module.Finite (MvPolynomial τ K) M]
    (ℳ : ℤ → Submodule K M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul (gradedZPiece K τ) ℳ]
    (b : ℤ) (hb : ∀ c < b, ℳ c = ⊥) {d : ℕ}
    (hdim : ∀ p ∈ Module.support (MvPolynomial τ K) M,
      ringKrullDim (MvPolynomial τ K ⧸ p.asIdeal) ≤ (d : WithBot ℕ∞)) :
    ∃ C : ℕ, ∀ k : ℕ, ∑ m ∈ Finset.range (k + 1), Module.finrank K (ℳ (b + (m : ℤ))) ≤
      C * (k + 1) ^ d := by classical
  obtain ⟨t, F, p, a, hF0, hFt, hFmono, _, hp_info, ha_nz, he⟩ :=
    exists_graded_module_prime_filtration (τ := τ) ℳ
  have hbound_j (j : Fin t) : ∃ Cj : ℕ, ∀ k : ℕ,
      ∑ m ∈ Finset.range (k + 1), Module.finrank K (qPiece K τ (p j) (b + (m : ℤ) - a j)) ≤
        Cj * (k + 1) ^ d := by
    obtain ⟨hp_prime, hp_hom, hp_supp⟩ := hp_info j
    obtain ⟨Cj, hCj⟩ := @exists_finrank_sum_le_prime K τ _ _ d (p j) hp_prime hp_hom
      (hdim ⟨p j, hp_prime⟩ hp_supp)
    have hba : b ≤ a j := by
      obtain ⟨x, hx, hxz⟩ := ha_nz j; by_contra hlt; push Not at hlt
      rw [hb (a j) hlt, Submodule.mem_bot] at hx; exact hxz hx
    exact ⟨Cj, fun k ↦ (finrank_quotientPiece_shift_le (p j) hba k).trans (hCj k)⟩
  choose Cj hCj using hbound_j
  refine ⟨∑ j : Fin t, Cj j, fun k ↦ ?_⟩
  have hfl (m : ℕ) := finrank_quotient_eq_sum_filtration ℳ F p a hF0 hFt hFmono he (b + m)
  calc ∑ m ∈ Finset.range (k + 1), Module.finrank K (ℳ (b + (m : ℤ)))
      = ∑ j : Fin t, ∑ m ∈ Finset.range (k + 1),
          Module.finrank K (qPiece K τ (p j) (b + (m : ℤ) - a j)) := by
        rw [Finset.sum_congr rfl fun m _ ↦ hfl m]; exact Finset.sum_comm
    _ ≤ ∑ j : Fin t, Cj j * (k + 1) ^ d := Finset.sum_le_sum fun j _ ↦ hCj j k
    _ = (∑ j : Fin t, Cj j) * (k + 1) ^ d := (Finset.sum_mul _ _ _).symm

private lemma pow_le_factorial_mul_choose (k e : ℕ) : k ^ e ≤ e.factorial * (k + e).choose e := by
  induction e with | zero => simp | succ e ih =>
    calc k ^ (e + 1) = k ^ e * k := pow_succ k e
      _ ≤ (e.factorial * (k + e).choose e) * (k + e + 1) := Nat.mul_le_mul ih (by omega)
      _ = e.factorial * ((k + e + 1) * (k + e).choose e) := by ring
      _ = e.factorial * ((k + e + 1).choose (e + 1) * (e + 1)) := by rw [Nat.add_one_mul_choose_eq]
      _ = (e + 1).factorial * (k + (e + 1)).choose (e + 1) := by
        rw [Nat.factorial_succ, add_assoc]; ring

private lemma prod_le_annihilator_of_filtration {K τ M : Type*} [Field K]
    [AddCommGroup M] [Module (MvPolynomial τ K) M] {t : ℕ}
    (F : Fin (t + 1) → Submodule (MvPolynomial τ K) M) (p : Fin t → Ideal (MvPolynomial τ K))
    (hF0 : F 0 = ⊥) (hFt : F (Fin.last t) = ⊤)
    (he : ∀ j : Fin t, Nonempty ((↥(F j.succ) ⧸ (F j.castSucc).comap (F j.succ).subtype) ≃ₗ[
        MvPolynomial τ K] (MvPolynomial τ K ⧸ p j))) :
    (Finset.univ.prod p) ≤ Module.annihilator (MvPolynomial τ K) M := by
  have hstep_ann (j : Fin t) : ∀ r ∈ p j, ∀ x ∈ F j.succ, r • x ∈ F j.castSucc := fun r hr x hx ↦ by
    obtain ⟨e⟩ := he j
    have h0 : r • (Submodule.Quotient.mk ⟨x, hx⟩ :
        ↥(F j.succ) ⧸ (F j.castSucc).comap (F j.succ).subtype) = 0 := e.injective (by
      rcases Ideal.Quotient.mk_surjective (e (Submodule.Quotient.mk ⟨x, hx⟩)) with ⟨y, hy⟩
      rw [map_zero, map_smul, ← hy]
      have hmk : r • Ideal.Quotient.mk (p j) y = Ideal.Quotient.mk (p j) (r * y) := rfl
      rw [hmk, Ideal.Quotient.eq_zero_iff_mem]; exact (p j).mul_mem_right y hr)
    change Submodule.Quotient.mk (⟨r • x, (F j.succ).smul_mem r hx⟩ : F j.succ) = 0 at h0
    rwa [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h0
  have hind : ∀ (k : ℕ) (hk : k ≤ t) (x : M), x ∈ F ⟨k, Nat.lt_succ_of_le hk⟩ →
      ∀ r ∈ (Finset.univ.filter (fun j : Fin t ↦ j.1 < k)).prod p, r • x = 0 := by
    intro k hk; induction k with
    | zero => intro x hx r _; rw [show (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (t + 1)) = 0 from rfl, hF0,
        Submodule.mem_bot] at hx; simp [hx]
    | succ k ihk =>
      intro x hx r hr; let j₀ : Fin t := ⟨k, hk⟩
      have hfilt : Finset.univ.filter (fun j : Fin t ↦ j.1 < k + 1) =
          insert j₀ (Finset.univ.filter (fun j : Fin t ↦ j.1 < k)) := by
        ext j; simp only [j₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hfilt, Finset.prod_insert (by simp [j₀])] at hr
      refine Submodule.mul_induction_on hr (fun a ha b hb ↦ ?_) (fun u v hu hv ↦ by
        rw [add_smul, hu, hv, add_zero])
      rw [mul_comm, mul_smul]
      exact ihk (Nat.le_of_succ_le hk) _ (hstep_ann j₀ a ha x (hx : x ∈ F j₀.succ)) b hb
  intro r hr; refine Module.mem_annihilator.mpr fun x ↦ hind t le_rfl x
    (by change x ∈ F (Fin.last t); rw [hFt]; trivial) r (by simpa using hr)

/-- **Graded Hilbert growth bounds support dimension**: if a finitely generated `ℤ`-graded
`MvPolynomial τ K`-module `M` has `ℳ c = ⊥` for `c < b` and cumulative `K`-dimension growth at
most `C * (k + 1) ^ d` for `k ≥ k₀`, then every `p ∈ Module.support S M` has
`ringKrullDim (S ⧸ p.asIdeal) ≤ d` (and `Module.supportDim S M ≤ d` when `[Nontrivial M]`). -/
theorem supportDim_le_of_finrank_sum_le {K τ M : Type*} [Field K] [Finite τ] [AddCommGroup M]
    [Module K M] [Module (MvPolynomial τ K) M] [IsScalarTower K (MvPolynomial τ K) M]
    [Module.Finite (MvPolynomial τ K) M] (ℳ : ℤ → Submodule K M) [DirectSum.Decomposition ℳ]
    [SetLike.GradedSMul (gradedZPiece K τ) ℳ] (b : ℤ) (hb : ∀ c < b, ℳ c = ⊥) {d : ℕ}
    (hgrowth : ∃ C k₀ : ℕ, ∀ k ≥ k₀,
      ∑ m ∈ Finset.range (k + 1), Module.finrank K (ℳ (b + (m : ℤ))) ≤ C * (k + 1) ^ d) :
    (∀ p ∈ Module.support (MvPolynomial τ K) M,
      ringKrullDim (MvPolynomial τ K ⧸ p.asIdeal) ≤ (d : WithBot ℕ∞)) ∧
    (Nontrivial M → Module.supportDim (MvPolynomial τ K) M ≤ (d : WithBot ℕ∞)) := by classical
  let S := MvPolynomial τ K; obtain ⟨C, k₀, hbound⟩ := hgrowth
  obtain ⟨t, F, p, a, hF0, hFt, hFmono, _, hp_info, ha_nz, he⟩ :=
    exists_graded_module_prime_filtration (τ := τ) ℳ
  have hprod_ann := prod_le_annihilator_of_filtration F p hF0 hFt fun j ↦ ⟨(he j).choose⟩
  have hpoint : ∀ q ∈ Module.support S M, ringKrullDim (S ⧸ q.asIdeal) ≤ (d : WithBot ℕ∞) := by
    intro q hq; by_contra hlt; push Not at hlt
    rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus] at hq
    obtain ⟨j, _, hle_q⟩ :=
      (Ideal.IsPrime.prod_le q.isPrime).mp (hprod_ann.trans (by simpa using hq))
    have hlt_pj :=
      hlt.trans_le (ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hle_q))
    obtain ⟨hp_prime, hp_hom, _⟩ := hp_info j
    obtain ⟨xn, hxn⟩ := exists_nat_ringKrullDim_quotient (p j); rw [hxn] at hlt_pj
    have he_dim : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ p j) := by
      rw [hxn]; exact_mod_cast (by exact_mod_cast hlt_pj : d + 1 ≤ xn)
    have hba : b ≤ a j := by
      obtain ⟨x, hx, hxz⟩ := ha_nz j; by_contra hlt_b; push Not at hlt_b
      rw [hb (a j) hlt_b, Submodule.mem_bot] at hx; exact hxz hx
    let s := (a j - b).toNat
    let k := max k₀ ((d + 1).factorial * C * (s + 1) ^ d * 2 ^ d + 1)
    have hfl (m : ℕ) := finrank_quotient_eq_sum_filtration ℳ F p a hF0 hFt hFmono he (b + m)
    have hsum_le : ∑ l ∈ Finset.range (k + 1), Module.finrank K (qPiece K τ (p j) (l : ℤ)) ≤
        ∑ m ∈ Finset.range (k + s + 1), Module.finrank K (ℳ (b + (m : ℤ))) :=
      (finrank_quotientPiece_le_shift (p j) hba k).trans (Finset.sum_le_sum fun m _ ↦ by
        rw [hfl m]; exact Finset.single_le_sum (f := fun i ↦ Module.finrank K (qPiece K τ (p i)
          (b + (m : ℤ) - a i))) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
    have hpow_le : k ^ (d + 1) ≤ (d + 1).factorial * C * (k + s + 1) ^ d := calc
      k ^ (d + 1) ≤ (d + 1).factorial * (k + (d + 1)).choose (d + 1) :=
        pow_le_factorial_mul_choose k (d + 1)
      _ ≤ (d + 1).factorial * (C * (k + s + 1) ^ d) := Nat.mul_le_mul_left _
          ((choose_le_finrank_sum_prime (d + 1) (p j) hp_hom he_dim k).trans
            (hsum_le.trans (hbound (k + s) ((le_max_left _ _).trans (Nat.le_add_right _ s)))))
      _ = (d + 1).factorial * C * (k + s + 1) ^ d := by ring
    have hk_pos : 1 ≤ k := (Nat.le_add_left 1 _).trans (le_max_right _ _)
    have hstep1 : k + s + 1 ≤ (s + 1) * (2 * k) := by nlinarith
    have hlt_k : (d + 1).factorial * C * ((s + 1) ^ d * 2 ^ d) < k := lt_of_lt_of_le
      (by rw [← mul_assoc ((d + 1).factorial * C)]; exact Nat.lt_succ_self _) (le_max_right _ _)
    have hpow_rhs : (d + 1).factorial * C * (k + s + 1) ^ d < k ^ (d + 1) := calc
      (d + 1).factorial * C * (k + s + 1) ^ d
          ≤ (d + 1).factorial * C * ((s + 1) * (2 * k)) ^ d :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hstep1 d)
      _ = ((d + 1).factorial * C * ((s + 1) ^ d * 2 ^ d)) * k ^ d := by rw [mul_pow, mul_pow]; ring
      _ < k * k ^ d := Nat.mul_lt_mul_of_pos_right hlt_k (pow_pos hk_pos d)
      _ = k ^ (d + 1) := (pow_succ' k d).symm
    exact absurd hpow_le (not_le.mpr hpow_rhs)
  refine ⟨hpoint, fun _ ↦ ?_⟩
  rw [Module.supportDim_eq_iSup_minimalPrimes_annihilator]
  exact iSup₂_le fun q hq ↦ hpoint ⟨q, hq.isPrime⟩ (by
    rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus]; exact fun _ hx ↦ hq.le hx)

end GrowthBounds

end PaperLib.MvPolynomial
