module

public import PaperLib.NumberTheory.MultipleZeta.DoubleShuffleDual
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Order.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Grading
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.DividedPowers
import Mathlib.RingTheory.Coalgebra.Convolution
import TauCeti.Algebra.Lie.UniversalEnveloping.Bialgebra
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Subalgebra

/-!
# Polynomial Algebra Structure on the Graded Dual $\mathcal{U}(L)^\vee$

For any Lie subalgebra `L : LieSubalgebra ℚ IharaLie`, this module proves under standard Lean
axioms that the graded dual `GradedDualUEA L` of the universal enveloping algebra of `L` is
isomorphic as a commutative $\mathbb{Q}$-algebra to the multivariate polynomial ring
`MvPolynomial (LieHomogeneousBasisIdx L) ℚ` over a homogeneous $\mathbb{Q}$-basis of
$\bigoplus_{n \ge 1} L_n$.

The proof combines:
1. Weight decomposition of the polynomial Lie subalgebra $\bigoplus_{n \ge 1} L_n \le L$ into
   finite-dimensional homogeneous subspaces `lieWeight L n` (vanishing at weight `0`).
2. Construction of the divided-power Poincaré–Birkhoff–Witt basis (`pbwDividedPowerBasis`) in
   $\mathcal{U}(\bigoplus_n L_n)$, identification of its weight-$n$ span with `ueaWeight L n` via
   PBW injectivity, and the explicit antidiagonal coproduct formula on divided-power PBW vectors.
3. Dualization to a $\mathbb{Q}$-basis $\{\varphi_c\}$ of `GradedDualUEA L` satisfying
   $\varphi_0 = 1$ and $\varphi_{c_1} \cdot \varphi_{c_2} = \varphi_{c_1 + c_2}$, yielding a
   bijective $\mathbb{Q}$-algebra homomorphism from `MvPolynomial (LieHomogeneousBasisIdx L) ℚ`.

## Main definitions

- `PaperLib.MultipleZeta.LieHomogeneousBasisIdx`: homogeneous basis index type
  $\Sigma_{n \ge 0} \mathrm{Fin}(\dim_{\mathbb{Q}} L_n)$ for a Lie subalgebra `L ≤ IharaLie`.
- `PaperLib.MultipleZeta.gradedDualUEAMvPolyEquiv`: $\mathbb{Q}$-algebra isomorphism
  `GradedDualUEA L ≃ₐ[ℚ] MvPolynomial (LieHomogeneousBasisIdx L) ℚ`.

## Main results

- `PaperLib.MultipleZeta.lieWeight_zero_eq_bot`: vanishing of `lieWeight L 0`.
- `PaperLib.MultipleZeta.one_le_weight_of_lieHomogeneousBasisIdx`: positivity of the weight
  component on `LieHomogeneousBasisIdx L`.
- `PaperLib.MultipleZeta.eval_zero_gradedDualUEAMvPolyEquiv`: compatibility of
  `gradedDualUEAMvPolyEquiv L` with the counit `GradedDualUEA.counit L` and evaluation at `0`.

- `\label{def:mz_racinet_dual_poly_idx}`: `PaperLib.MultipleZeta.LieHomogeneousBasisIdx`,
  `PaperLib.MultipleZeta.lieWeight_zero_eq_bot`,
  `PaperLib.MultipleZeta.one_le_weight_of_lieHomogeneousBasisIdx`.
- `\label{thm:mz_racinet_dual_poly_equiv}`: `PaperLib.MultipleZeta.gradedDualUEAMvPolyEquiv`,
  `PaperLib.MultipleZeta.eval_zero_gradedDualUEAMvPolyEquiv`.

## References

- G. Racinet, *Doubles mélanges des polylogarithmes multiples aux racines de l'unité*, Publ. Math.
  Inst. Hautes Études Sci. **95** (2002), 185–231, `doi:10.1007/s102400200004`.
- K. Ihara, M. Kaneko, and D. Zagier, *Derivation and double shuffle relations for multiple zeta
  values*, Compos. Math. **142** (2006), no. 2, 307–338, `doi:10.1112/s0010437x0500182x`.
- J. Zhao, *Multiple Zeta Functions, Multiple Polylogarithms and Their Special Values*, Series on
  Number Theory and Its Applications, World Scientific, 2016, `doi:10.1142/9634`.
- J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, Graduate Texts in
  Mathematics, vol. 9, Springer New York, 1972, `doi:10.1007/978-1-4612-6398-2`.
- M. Aguiar and S. Mahajan, *Monoidal Functors, Species and Hopf Algebras*, CRM Monograph Series,
  vol. 29, American Mathematical Society, 2010, `doi:10.1090/crmm/029`.

## Tags

multiple zeta values, Ihara Lie algebra, universal enveloping algebra, graded dual, PBW basis
-/

public section

namespace PaperLib.MultipleZeta

open scoped DirectSum TensorProduct

section DualPolynomial

variable (L : LieSubalgebra ℚ IharaLie)

/-- The homogeneous basis index type $\Sigma_{n \in \mathbb{N}} \mathrm{Fin}(\dim_{\mathbb{Q}}
L_n)$ parametrizing a weight-homogeneous $\mathbb{Q}$-basis of $\bigoplus_{n \ge 1} L_n$ for a
Lie subalgebra `L : LieSubalgebra ℚ IharaLie`. -/
@[expose] noncomputable def LieHomogeneousBasisIdx : Type :=
  Σ n : ℕ, Fin (Module.finrank ℚ (lieWeight L n))

/-- The weight-$0$ slice `lieWeight L 0` vanishes for every Lie subalgebra `L ≤ IharaLie`. -/
theorem lieWeight_zero_eq_bot : lieWeight L 0 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  apply Subtype.ext
  have hx0 : (x : IharaLie) ∈ IharaLie.weightSubmodule 0 := hx
  rwa [IharaLie.weightSubmodule_zero_eq_bot, Submodule.mem_bot] at hx0

/-- Every index `i : LieHomogeneousBasisIdx L` has positive weight `1 ≤ i.1`, because
`lieWeight L 0 = ⊥`. -/
theorem one_le_weight_of_lieHomogeneousBasisIdx (i : LieHomogeneousBasisIdx L) : 1 ≤ i.1 := by
  rcases i with ⟨n, k⟩
  cases n with
  | zero =>
    have h0 : Module.finrank ℚ (lieWeight L 0) = 0 := by
      rw [lieWeight_zero_eq_bot L, finrank_bot]
    exact Fin.elim0 (Fin.cast h0 k)
  | succ n => exact Nat.succ_le_succ (Nat.zero_le n)

private noncomputable instance instRacinetDualFiniteDimensionalLieWeight (n : ℕ) :
    FiniteDimensional ℚ (lieWeight L n) := by
  let f : lieWeight L n →ₗ[ℚ] IharaLie.weightSubmodule n :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : IharaLie.weightSubmodule n ↦ z.1) h))
  exact FiniteDimensional.of_injective f hinj

private noncomputable instance instRacinetDualBasisIdxLinearOrder :
    LinearOrder (LieHomogeneousBasisIdx L) :=
  LinearOrder.lift' (fun i : LieHomogeneousBasisIdx L ↦ toLex (i.1, (i.2 : ℕ)))
    fun ⟨n₁, k₁⟩ ⟨n₂, k₂⟩ h ↦ by
      have hp := congrArg ofLex h
      obtain ⟨rfl, hk⟩ := Prod.mk.inj hp
      exact congrArg (Sigma.mk n₁) (Fin.ext hk)

private noncomputable def liePolySub : LieSubalgebra ℚ L where
  __ := ⨆ n : ℕ, lieWeight L n
  lie_mem' {x y} hx hy := by
    refine Submodule.iSup_induction (lieWeight L)
      (motive := fun a ↦ ⁅a, y⁆ ∈ ⨆ n : ℕ, lieWeight L n) hx (fun m a ha ↦ ?_) (by simp)
      (fun a b h1 h2 ↦ by rw [add_lie]; exact Submodule.add_mem _ h1 h2)
    exact Submodule.iSup_induction (lieWeight L)
      (motive := fun b ↦ ⁅a, b⁆ ∈ ⨆ n : ℕ, lieWeight L n) hy
      (fun n b hb ↦ Submodule.mem_iSup_of_mem (m + n) (IharaLie.bracket_mem_weightSubmodule ha hb))
      (by simp) (fun b₁ b₂ h1 h2 ↦ by rw [lie_add]; exact Submodule.add_mem _ h1 h2)

private noncomputable def liePolyPiece (n : ℕ) : Submodule ℚ (liePolySub L) :=
  (lieWeight L n).comap (liePolySub L).incl.toLinearMap

private lemma isInternal_liePolyPiece : DirectSum.IsInternal (liePolyPiece L) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro n
    rw [Submodule.disjoint_def]
    intro x hx1 hx2
    apply Subtype.ext
    apply Subtype.ext
    apply IharaLie.ext
    ext w
    by_cases hw : w.length = n
    · have h0 : ∀ y : liePolySub L, y ∈ ⨆ i, ⨆ (_ : i ≠ n), liePolyPiece L i →
          y.1.1.val.coeff w = 0 := fun y hy ↦
        Submodule.iSup_induction (fun i ↦ ⨆ (_ : i ≠ n), liePolyPiece L i)
          (motive := fun z ↦ z.1.1.val.coeff w = 0) hy
          (fun i _ hz ↦ Submodule.iSup_induction (fun (_ : i ≠ n) ↦ liePolyPiece L i)
            (motive := fun u ↦ u.1.1.val.coeff w = 0) hz
            (fun hi _ hu ↦ hu w (hw.trans_ne hi.symm)) rfl
            (fun _ _ ha hb ↦ by simp [ha, hb]))
          rfl (fun _ _ ha hb ↦ by simp [ha, hb])
      exact h0 x hx2
    · exact hx1 w hw
  · rw [eq_top_iff]
    intro x _
    have hmem : ∀ y : L, (hy : y ∈ ⨆ n : ℕ, lieWeight L n) →
        (⟨y, hy⟩ : liePolySub L) ∈ ⨆ n : ℕ, liePolyPiece L n := fun y hy ↦
      Submodule.iSup_induction' (lieWeight L)
        (motive := fun z hz ↦ (⟨z, hz⟩ : liePolySub L) ∈ ⨆ n : ℕ, liePolyPiece L n)
        (fun n _ hz ↦ Submodule.mem_iSup_of_mem n hz) (Submodule.zero_mem _)
        (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb) hy
    exact hmem x.1 x.2

private noncomputable instance instRacinetDualGradedLiePolyPiece :
    GradedLieAlgebra (liePolyPiece L) where
  bracket_mem {_ _ _ _} hx hy := IharaLie.bracket_mem_weightSubmodule hx hy
  toDecomposition := (isInternal_liePolyPiece L).chooseDecomposition

private noncomputable def lieWeightEquivPiece (n : ℕ) :
    lieWeight L n ≃ₗ[ℚ] liePolyPiece L n where
  toFun x := ⟨⟨x.1, Submodule.mem_iSup_of_mem n x.2⟩, x.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def directSumBasis {ι : Type*} {M : ι → Type*} {η : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module ℚ (M i)]
    (b : ∀ i, Module.Basis (η i) ℚ (M i)) :
    Module.Basis (Σ i, η i) ℚ (⨁ i, M i) :=
  .ofRepr
    ((DirectSum.congrLinearEquiv fun i ↦ (b i).repr).trans (sigmaFinsuppLequivDFinsupp ℚ).symm)

private lemma directSumBasis_apply {ι : Type*} [DecidableEq ι] {M : ι → Type*} {η : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module ℚ (M i)]
    (b : ∀ i, Module.Basis (η i) ℚ (M i)) (p : Σ i, η i) :
    directSumBasis b p = DirectSum.lof ℚ ι M p.1 (b p.1 p.2) := by
  apply (directSumBasis b).repr.injective
  ext ⟨j, k⟩
  rw [Module.Basis.repr_self]
  change Finsupp.single p (1 : ℚ) ⟨j, k⟩ =
    (b j).repr ((DirectSum.lof ℚ ι M p.1 (b p.1 p.2)) j) k
  symm
  by_cases h : p.1 = j
  · cases p
    subst h
    simp [Finsupp.single_apply_left sigma_mk_injective]
  · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero, Finsupp.zero_apply,
      Finsupp.single_eq_of_ne (fun hp ↦ h (congrArg Sigma.fst hp.symm))]

private noncomputable def liePolyBasis :
    Module.Basis (LieHomogeneousBasisIdx L) ℚ (liePolySub L) :=
  let pieceBasis (n : ℕ) :
      Module.Basis (Fin (Module.finrank ℚ (lieWeight L n))) ℚ (liePolyPiece L n) :=
    (Module.finBasis ℚ (lieWeight L n)).map (lieWeightEquivPiece L n)
  let intEquiv : (⨁ n, liePolyPiece L n) ≃ₗ[ℚ] liePolySub L :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap (liePolyPiece L))
      (isInternal_liePolyPiece L)
  (directSumBasis pieceBasis).map intEquiv

private lemma liePolyBasis_mem_piece (i : LieHomogeneousBasisIdx L) :
    liePolyBasis L i ∈ liePolyPiece L i.1 := by
  let pieceBasis (n : ℕ) :
      Module.Basis (Fin (Module.finrank ℚ (lieWeight L n))) ℚ (liePolyPiece L n) :=
    (Module.finBasis ℚ (lieWeight L n)).map (lieWeightEquivPiece L n)
  let p : Σ n : ℕ, Fin (Module.finrank ℚ (lieWeight L n)) := i
  change DirectSum.coeLinearMap (liePolyPiece L) (directSumBasis pieceBasis p) ∈
    liePolyPiece L p.1
  rw [directSumBasis_apply, DirectSum.coeLinearMap_lof]
  exact (pieceBasis p.1 p.2).2

private noncomputable def basisWeight (c : LieHomogeneousBasisIdx L →₀ ℕ) : ℕ :=
  c.sum fun i k ↦ k * i.1

private lemma basisWeight_zero : basisWeight L 0 = 0 :=
  Finsupp.sum_zero_index

private lemma basisWeight_add (c₁ c₂ : LieHomogeneousBasisIdx L →₀ ℕ) :
    basisWeight L (c₁ + c₂) = basisWeight L c₁ + basisWeight L c₂ :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

private lemma basisWeight_eq_zero_iff (c : LieHomogeneousBasisIdx L →₀ ℕ) :
    basisWeight L c = 0 ↔ c = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact basisWeight_zero L⟩
  ext i
  have hle : c i * i.1 ≤ basisWeight L c := by
    by_cases hi : i ∈ c.support
    · exact Finset.single_le_sum (f := fun j ↦ c j * j.1) (fun _ _ ↦ Nat.zero_le _) hi
    · rw [Finsupp.notMem_support_iff.mp hi, zero_mul]
      exact Nat.zero_le _
  have hpos := one_le_weight_of_lieHomogeneousBasisIdx L i
  have hmul0 : c i * i.1 = 0 := Nat.eq_zero_of_le_zero (hle.trans_eq h)
  rcases Nat.mul_eq_zero.mp hmul0 with hci | hi0
  · exact hci
  · omega

private lemma finite_basisWeight_eq (n : ℕ) :
    Finite { c : LieHomogeneousBasisIdx L →₀ ℕ // basisWeight L c = n } := by
  classical
  let S : Finset (LieHomogeneousBasisIdx L) :=
    (Finset.Icc 1 n).sigma fun k ↦
      (Finset.univ : Finset (Fin (Module.finrank ℚ (lieWeight L k))))
  let f : { c : LieHomogeneousBasisIdx L →₀ ℕ // basisWeight L c = n } → (S → Fin (n + 1)) :=
    fun c i ↦ ⟨c.1 i.1, by
      have hle : c.1 i.1 * i.1.1 ≤ basisWeight L c.1 := by
        by_cases hi : i.1 ∈ c.1.support
        · exact Finset.single_le_sum (f := fun j ↦ c.1 j * j.1) (fun _ _ ↦ Nat.zero_le _) hi
        · rw [Finsupp.notMem_support_iff.mp hi, zero_mul]
          exact Nat.zero_le _
      have hpos := one_le_weight_of_lieHomogeneousBasisIdx L i.1
      have hci : c.1 i.1 ≤ c.1 i.1 * i.1.1 := Nat.le_mul_of_pos_right _ hpos
      exact Nat.lt_succ_of_le (hci.trans (hle.trans_eq c.2))⟩
  refine Finite.of_injective f fun c₁ c₂ h ↦ ?_
  apply Subtype.ext
  ext i
  by_cases hi : i ∈ S
  · exact congrArg Fin.val (congrFun h ⟨i, hi⟩)
  · have hnot : ∀ c : { c : LieHomogeneousBasisIdx L →₀ ℕ // basisWeight L c = n },
        c.1 i = 0 := fun c ↦ by
      by_contra hnz
      have hsupp : i ∈ c.1.support := Finsupp.mem_support_iff.mpr hnz
      have hle : c.1 i * i.1 ≤ basisWeight L c.1 :=
        Finset.single_le_sum (f := fun j ↦ c.1 j * j.1) (fun _ _ ↦ Nat.zero_le _) hsupp
      have hci1 : 1 ≤ c.1 i := Nat.pos_of_ne_zero hnz
      have hi_le : i.1 ≤ n := by
        calc i.1 = 1 * i.1 := (one_mul _).symm
          _ ≤ c.1 i * i.1 := Nat.mul_le_mul_right _ hci1
          _ ≤ basisWeight L c.1 := hle
          _ = n := c.2
      have hi_ge : 1 ≤ i.1 := one_le_weight_of_lieHomogeneousBasisIdx L i
      exact hi (Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hi_ge, hi_le⟩, Finset.mem_univ _⟩)
    rw [hnot c₁, hnot c₂]

private noncomputable def dpPBW :
    Module.Basis (LieHomogeneousBasisIdx L →₀ ℕ) ℚ
      (UniversalEnvelopingAlgebra ℚ (liePolySub L)) :=
  (liePolyBasis L).pbwDividedPowerBasis

private lemma dpPBW_mem_homogeneousSubmodule (c : LieHomogeneousBasisIdx L →₀ ℕ) :
    dpPBW L c ∈
      TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (liePolyPiece L)
        (basisWeight L c) := by
  let W0 := TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (liePolyPiece L)
  rw [dpPBW, Module.Basis.pbwDividedPowerBasis_eq_smul_pbwBasis,
    Module.Basis.pbwBasis_eq_prod_pow]
  refine Submodule.smul_mem _ _ ?_
  have hprod : ∀ l : List (LieHomogeneousBasisIdx L),
      (l.map fun i ↦ UniversalEnvelopingAlgebra.ι ℚ (liePolyBasis L i) ^ c i).prod ∈
        W0 (l.map fun i ↦ c i * i.1).sum := fun l ↦ by
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil]
      exact (TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule_gradedMonoid
        (liePolyPiece L)).one_mem
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have hι : UniversalEnvelopingAlgebra.ι ℚ (liePolyBasis L i) ∈ W0 i.1 :=
        TauCeti.UniversalEnvelopingAlgebra.ι_mem_homogeneousSubmodule (liePolyPiece L)
          (liePolyBasis_mem_piece L i)
      have hpow : UniversalEnvelopingAlgebra.ι ℚ (liePolyBasis L i) ^ c i ∈ W0 (c i * i.1) := by
        simpa only [smul_eq_mul] using SetLike.pow_mem_graded (c i) hι
      exact SetLike.mul_mem_graded hpow ih
  have hsum : ((c.support.sort (· ≤ ·)).map fun i ↦ c i * i.1).sum = basisWeight L c := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq]
    rfl
  simpa only [hsum] using hprod (c.support.sort (· ≤ ·))

private lemma homogeneousSubmodule_eq_span_dpPBW (n : ℕ) :
    TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (liePolyPiece L) n =
      Submodule.span ℚ (dpPBW L '' { c | basisWeight L c = n }) := by
  let W0 := TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (liePolyPiece L)
  apply le_antisymm
  · intro x hx
    let r := (dpPBW L).repr x
    have hsum : (∑ c ∈ r.support, r c • dpPBW L c) = x := by
      change r.sum (fun c a ↦ a • dpPBW L c) = x
      rw [← Finsupp.linearCombination_apply]
      exact (dpPBW L).linearCombination_repr x
    let xEq := ∑ c ∈ r.support.filter (fun c ↦ basisWeight L c = n), r c • dpPBW L c
    let xNe := ∑ c ∈ r.support.filter (fun c ↦ basisWeight L c ≠ n), r c • dpPBW L c
    have hsplit : x = xEq + xNe := by
      rw [← hsum]
      exact (Finset.sum_filter_add_sum_filter_not r.support (fun c ↦ basisWeight L c = n)
        (fun c ↦ r c • dpPBW L c)).symm
    have hxEq_span : xEq ∈ Submodule.span ℚ (dpPBW L '' { c | basisWeight L c = n }) :=
      Submodule.sum_mem _ fun c hc ↦ Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨c, (Finset.mem_filter.mp hc).2, rfl⟩)
    have hxEq_W : xEq ∈ W0 n :=
      Submodule.sum_mem _ fun c hc ↦ Submodule.smul_mem _ _
        ((Finset.mem_filter.mp hc).2 ▸ dpPBW_mem_homogeneousSubmodule L c)
    have hxNe_sup : xNe ∈ ⨆ k, ⨆ (_ : k ≠ n), W0 k :=
      Submodule.sum_mem _ fun c hc ↦ Submodule.mem_iSup_of_mem (basisWeight L c)
        (Submodule.mem_iSup_of_mem (Finset.mem_filter.mp hc).2
          (Submodule.smul_mem _ _ (dpPBW_mem_homogeneousSubmodule L c)))
    have hxNe_W : xNe ∈ W0 n := by
      have heq : xNe = x - xEq := eq_sub_of_add_eq' hsplit.symm
      rw [heq]
      exact Submodule.sub_mem _ hx hxEq_W
    have hind : iSupIndep W0 :=
      (TauCeti.UniversalEnvelopingAlgebra.isInternal_homogeneousSubmodule
        (liePolyPiece L)).submodule_iSupIndep
    have hxNe0 : xNe = 0 := Submodule.disjoint_def.mp (iSupIndep_def.mp hind n) xNe hxNe_W hxNe_sup
    have hx_eq : x = xEq := by rw [hsplit, hxNe0, add_zero]
    exact hx_eq ▸ hxEq_span
  · rw [Submodule.span_le]
    rintro _ ⟨c, rfl, rfl⟩
    exact dpPBW_mem_homogeneousSubmodule L c

private lemma dpPBW_eq_prod_of_pairwise {l : List (LieHomogeneousBasisIdx L)}
    (hl : l.Pairwise (· < ·)) {c : LieHomogeneousBasisIdx L →₀ ℕ}
    (hc : ∀ i, c i ≠ 0 → i ∈ l) :
    dpPBW L c =
      (l.map fun i ↦ TauCeti.Associative.dividedPower (c i)
        (UniversalEnvelopingAlgebra.ι ℚ (liePolyBasis L i))).prod := by
  have hsort : l.filter (· ∈ c.support) = c.support.sort (· ≤ ·) := by
    apply (hl.filter _).eq_of_mem_iff c.support.sortedLT_sort.pairwise
    intro i
    simp only [List.mem_filter, Finset.mem_sort, decide_eq_true_eq, and_iff_right_iff_imp,
      Finsupp.mem_support_iff]
    exact hc i
  have hprod : ∀ m : List (LieHomogeneousBasisIdx L),
      ((m.filter (· ∈ c.support)).map fun i ↦
        TauCeti.Associative.dividedPower (c i)
          (UniversalEnvelopingAlgebra.ι ℚ (liePolyBasis L i))).prod =
      (m.map fun i ↦ TauCeti.Associative.dividedPower (c i)
        (UniversalEnvelopingAlgebra.ι ℚ (liePolyBasis L i))).prod := fun m ↦ by
    induction m with
    | nil => simp
    | cons i m ih =>
      by_cases hi : i ∈ c.support
      · simp only [List.filter_cons, hi, decide_true, ite_true, List.map_cons, List.prod_cons, ih]
      · simp only [List.filter_cons, hi, decide_false, Bool.false_eq_true, ite_false,
          List.map_cons, List.prod_cons, Finsupp.notMem_support_iff.mp hi,
          TauCeti.Associative.dividedPower_zero, one_mul, ih]
  rw [dpPBW, Module.Basis.pbwDividedPowerBasis_eq_prod, ← hsort, hprod]

private lemma comulAlgHom_dpPBW_of_pairwise :
    ∀ (l : List (LieHomogeneousBasisIdx L)), l.Pairwise (· < ·) →
      ∀ (c : LieHomogeneousBasisIdx L →₀ ℕ), (∀ i, c i ≠ 0 → i ∈ l) →
        Bialgebra.comulAlgHom ℚ (UniversalEnvelopingAlgebra ℚ (liePolySub L)) (dpPBW L c) =
          ∑ p ∈ Finset.antidiagonal c, dpPBW L p.1 ⊗ₜ[ℚ] dpPBW L p.2
  | [], _, c, hc => by
    have hc0 : c = 0 := Finsupp.ext fun i ↦ by
      by_contra hne
      exact List.not_mem_nil (hc i hne)
    subst hc0
    simp only [dpPBW, Module.Basis.pbwDividedPowerBasis_zero, map_one,
      Finsupp.antidiagonal_zero, Finset.sum_singleton, Algebra.TensorProduct.one_def]
  | i :: l, hl, c, hc => by
    have hi_not_mem : i ∉ l := fun hmem ↦ (List.rel_of_pairwise_cons hl hmem).ne rfl
    have hl' : l.Pairwise (· < ·) := (List.pairwise_cons.mp hl).2
    let c' : LieHomogeneousBasisIdx L →₀ ℕ := c.update i 0
    have hc' : ∀ j, c' j ≠ 0 → j ∈ l := fun j hj ↦ by
      by_cases hij : j = i
      · subst hij; simp [c'] at hj
      · have hjc : c j ≠ 0 := by simpa [c', hij] using hj
        exact (List.mem_cons.mp (hc j hjc)).resolve_left hij
    have hc_eq : c = Finsupp.single i (c i) + c' := by
      ext j
      by_cases hij : j = i
      · subst hij; simp [c']
      · simp [c', hij]
    have hdp_split : ∀ (m : ℕ) (a : LieHomogeneousBasisIdx L →₀ ℕ),
        (∀ j, a j ≠ 0 → j ∈ l) →
        dpPBW L (Finsupp.single i m + a) =
          TauCeti.Associative.dividedPower m
              (UniversalEnvelopingAlgebra.ι ℚ (liePolyBasis L i)) *
            dpPBW L a := fun m a ha ↦ by
      have ha_supp : ∀ j, (Finsupp.single i m + a) j ≠ 0 → j ∈ i :: l := fun j hj ↦ by
        by_cases hij : j = i
        · subst hij; exact List.mem_cons_self
        · have haj : a j ≠ 0 := by simpa [hij] using hj
          exact List.mem_cons_of_mem i (ha j haj)
      rw [dpPBW_eq_prod_of_pairwise L hl ha_supp, dpPBW_eq_prod_of_pairwise L hl' ha,
        List.map_cons, List.prod_cons]
      have hi0 : a i = 0 := by
        by_contra hne
        exact hi_not_mem (ha i hne)
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, hi0, add_zero]
      congr 1
      apply congrArg List.prod
      apply List.map_congr_left
      intro j hj
      have hij : j ≠ i := fun h ↦ hi_not_mem (h ▸ hj)
      simp [hij]
    rw [hc_eq, hdp_split (c i) c' hc', map_mul]
    have hhead : Bialgebra.comulAlgHom ℚ (UniversalEnvelopingAlgebra ℚ (liePolySub L))
        (TauCeti.Associative.dividedPower (c i)
          (UniversalEnvelopingAlgebra.ι ℚ (liePolyBasis L i))) =
        ∑ mn ∈ Finset.antidiagonal (c i),
          TauCeti.Associative.dividedPower mn.1
            (UniversalEnvelopingAlgebra.ι ℚ (liePolyBasis L i)) ⊗ₜ[ℚ]
          TauCeti.Associative.dividedPower mn.2
            (UniversalEnvelopingAlgebra.ι ℚ (liePolyBasis L i)) := by
      rw [Bialgebra.comulAlgHom_apply]
      exact TauCeti.UniversalEnvelopingAlgebra.comul_ι_dividedPower (liePolySub L)
        (liePolyBasis L i) (c i)
    have htail := comulAlgHom_dpPBW_of_pairwise l hl' c' hc'
    rw [hhead, htail, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij
      (fun (x : (ℕ × ℕ) × ((LieHomogeneousBasisIdx L →₀ ℕ) × (LieHomogeneousBasisIdx L →₀ ℕ)))
        _ ↦ (Finsupp.single i x.1.1 + x.2.1, Finsupp.single i x.1.2 + x.2.2))
      (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_) (fun p hp ↦ ?_) (fun x hx ↦ ?_)
    · rw [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hx
      rw [Finset.mem_antidiagonal]
      calc (Finsupp.single i x.1.1 + x.2.1) + (Finsupp.single i x.1.2 + x.2.2)
          = Finsupp.single i (x.1.1 + x.1.2) + (x.2.1 + x.2.2) := by
              rw [Finsupp.single_add]; abel
        _ = Finsupp.single i (c i) + c' := by rw [hx.1, hx.2]
    · rw [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hx₁ hx₂
      have hx₁_i : x₁.2.1 i = 0 ∧ x₁.2.2 i = 0 := by
        have hsum : x₁.2.1 i + x₁.2.2 i = c' i := congrArg (fun f ↦ f i) hx₁.2
        have hc'i : c' i = 0 := by simp [c']
        rw [hc'i, Nat.add_eq_zero_iff] at hsum
        exact hsum
      have hx₂_i : x₂.2.1 i = 0 ∧ x₂.2.2 i = 0 := by
        have hsum : x₂.2.1 i + x₂.2.2 i = c' i := congrArg (fun f ↦ f i) hx₂.2
        have hc'i : c' i = 0 := by simp [c']
        rw [hc'i, Nat.add_eq_zero_iff] at hsum
        exact hsum
      have h1 := congrArg (fun p ↦ p.1 i) heq
      have h2 := congrArg (fun p ↦ p.2 i) heq
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, hx₁_i.1, hx₂_i.1, hx₁_i.2, hx₂_i.2,
        add_zero] at h1 h2
      have hfst : x₁.1 = x₂.1 := Prod.ext h1 h2
      have ha1 : x₁.2.1 = x₂.2.1 := by
        have h := congrArg Prod.fst heq
        simp only [h1] at h
        exact add_left_cancel h
      have ha2 : x₁.2.2 = x₂.2.2 := by
        have h := congrArg Prod.snd heq
        simp only [h2] at h
        exact add_left_cancel h
      exact Prod.ext hfst (Prod.ext ha1 ha2)
    · rw [Finset.mem_antidiagonal] at hp
      refine ⟨((p.1 i, p.2 i), (p.1.update i 0, p.2.update i 0)), ?_, ?_⟩
      · rw [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal]
        refine ⟨?_, ?_⟩
        · have h := congrArg (fun f ↦ f i) hp
          simp only [Finsupp.add_apply, Finsupp.single_eq_same, c', Finsupp.coe_update,
            Function.update_self, add_zero] at h
          exact h
        · ext j
          by_cases hij : j = i
          · subst hij; simp [c']
          · have h := congrArg (fun f ↦ f j) hp
            simp only [Finsupp.add_apply, Finsupp.single_eq_of_ne hij, zero_add] at h
            have hupd : ∀ f : LieHomogeneousBasisIdx L →₀ ℕ, f.update i 0 j = f j :=
              fun f ↦ by simp [hij]
            change (p.1.update i 0) j + (p.2.update i 0) j = c' j
            rw [hupd, hupd]
            exact h
      · ext j <;> by_cases hij : j = i
        · subst hij; simp
        · simp [hij]
        · subst hij; simp
        · simp [hij]
    · rw [Finset.mem_product, Finset.mem_antidiagonal, Finset.mem_antidiagonal] at hx
      have hsupp1 : ∀ j, x.2.1 j ≠ 0 → j ∈ l := fun j hj ↦ by
        apply hc' j
        intro h0
        have hsum : x.2.1 j + x.2.2 j = c' j := congrArg (fun f ↦ f j) hx.2
        rw [h0, Nat.add_eq_zero_iff] at hsum
        exact hj hsum.1
      have hsupp2 : ∀ j, x.2.2 j ≠ 0 → j ∈ l := fun j hj ↦ by
        apply hc' j
        intro h0
        have hsum : x.2.1 j + x.2.2 j = c' j := congrArg (fun f ↦ f j) hx.2
        rw [h0, Nat.add_eq_zero_iff] at hsum
        exact hj hsum.2
      rw [Algebra.TensorProduct.tmul_mul_tmul, hdp_split x.1.1 x.2.1 hsupp1,
        hdp_split x.1.2 x.2.2 hsupp2]

private lemma comulAlgHom_dpPBW (c : LieHomogeneousBasisIdx L →₀ ℕ) :
    Bialgebra.comulAlgHom ℚ (UniversalEnvelopingAlgebra ℚ (liePolySub L)) (dpPBW L c) =
      ∑ p ∈ Finset.antidiagonal c, dpPBW L p.1 ⊗ₜ[ℚ] dpPBW L p.2 := by
  refine comulAlgHom_dpPBW_of_pairwise L (c.support.sort (· ≤ ·))
    c.support.sortedLT_sort.pairwise c fun i hi ↦ ?_
  rw [Finset.mem_sort]
  exact Finsupp.mem_support_iff.mpr hi

private noncomputable def ueaInclHom :
    UniversalEnvelopingAlgebra ℚ (liePolySub L) →ₐ[ℚ] UniversalEnvelopingAlgebra ℚ L :=
  TauCeti.UniversalEnvelopingAlgebra.map ℚ (liePolySub L).incl

private lemma ueaInclHom_injective : Function.Injective (ueaInclHom L) :=
  TauCeti.UniversalEnvelopingAlgebra.map_injective ℚ (liePolySub L).incl Subtype.val_injective

private lemma map_homogeneousSubmodule_ueaInclHom (n : ℕ) :
    (TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule (liePolyPiece L) n).map
        (ueaInclHom L).toLinearMap =
      ueaWeight L n := by
  have huea : ueaWeight L n = Submodule.span ℚ
      { a | ∃ l : List (Σ i : ℕ, lieWeight L i), (l.map Sigma.fst).sum = n ∧
        (l.map fun x ↦ UniversalEnvelopingAlgebra.ι ℚ (x.2 : L)).prod = a } := rfl
  rw [TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule_def, Submodule.map_span, huea]
  congr 1
  ext a
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    refine ⟨l.map fun x ↦ ⟨x.1, ⟨x.2.1.1, x.2.2⟩⟩, by simp [hl, List.map_map, Function.comp_def],
      ?_⟩
    change (List.map (fun x : Σ i, lieWeight L i ↦
        UniversalEnvelopingAlgebra.ι ℚ (x.2 : L)) _).prod =
      (ueaInclHom L) (List.map (fun x : Σ i, liePolyPiece L i ↦
        UniversalEnvelopingAlgebra.ι ℚ (x.2 : liePolySub L)) l).prod
    rw [map_list_prod, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    exact (TauCeti.UniversalEnvelopingAlgebra.map_ι ℚ (liePolySub L).incl _).symm
  · rintro ⟨l, hl, rfl⟩
    let l' : List (Σ i : ℕ, liePolyPiece L i) :=
      l.map fun x ↦ ⟨x.1, ⟨⟨x.2.1, Submodule.mem_iSup_of_mem x.1 x.2.2⟩, x.2.2⟩⟩
    refine ⟨_, ⟨l', by simpa [l', List.map_map, Function.comp_def] using hl, rfl⟩, ?_⟩
    change (ueaInclHom L) (List.map (fun x : Σ i, liePolyPiece L i ↦
        UniversalEnvelopingAlgebra.ι ℚ (x.2 : liePolySub L)) l').prod =
      (List.map (fun x : Σ i, lieWeight L i ↦
        UniversalEnvelopingAlgebra.ι ℚ (x.2 : L)) l).prod
    rw [map_list_prod, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro x _
    exact TauCeti.UniversalEnvelopingAlgebra.map_ι ℚ (liePolySub L).incl _

private lemma dpPBW_incl_mem_ueaWeight (c : LieHomogeneousBasisIdx L →₀ ℕ) :
    ueaInclHom L (dpPBW L c) ∈ ueaWeight L (basisWeight L c) := by
  rw [← map_homogeneousSubmodule_ueaInclHom L (basisWeight L c)]
  exact Submodule.mem_map_of_mem (dpPBW_mem_homogeneousSubmodule L c)

private noncomputable def ueaWeightBasis (n : ℕ) :
    Module.Basis { c : LieHomogeneousBasisIdx L →₀ ℕ // basisWeight L c = n } ℚ
      (ueaWeight L n) :=
  let v : { c : LieHomogeneousBasisIdx L →₀ ℕ // basisWeight L c = n } → ueaWeight L n :=
    fun c ↦ ⟨ueaInclHom L (dpPBW L c.1), by
      have h := dpPBW_incl_mem_ueaWeight L c.1
      rw [c.2] at h
      exact h⟩
  have hli : LinearIndependent ℚ v := by
    have hcomp : LinearIndependent ℚ ((ueaWeight L n).subtype ∘ v) := by
      have h1 : LinearIndependent ℚ (fun c : LieHomogeneousBasisIdx L →₀ ℕ ↦
          ueaInclHom L (dpPBW L c)) :=
        (dpPBW L).linearIndependent.map' (ueaInclHom L).toLinearMap
          (LinearMap.ker_eq_bot.mpr (ueaInclHom_injective L))
      exact h1.comp Subtype.val Subtype.val_injective
    exact hcomp.of_comp (ueaWeight L n).subtype
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range v) := by
    intro ⟨y, hy⟩ _
    have hy' : y ∈ (TauCeti.UniversalEnvelopingAlgebra.homogeneousSubmodule
        (liePolyPiece L) n).map (ueaInclHom L).toLinearMap :=
      (map_homogeneousSubmodule_ueaInclHom L n).symm ▸ hy
    rcases Submodule.mem_map.mp hy' with ⟨x, hx, rfl⟩
    rw [homogeneousSubmodule_eq_span_dpPBW] at hx
    have hind : ∀ z ∈ Submodule.span ℚ (dpPBW L '' { c | basisWeight L c = n }),
        ∀ hz : ueaInclHom L z ∈ ueaWeight L n,
        (⟨ueaInclHom L z, hz⟩ : ueaWeight L n) ∈ Submodule.span ℚ (Set.range v) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem _ hmem =>
        rcases hmem with ⟨c, hc, rfl⟩
        intro _
        exact Submodule.subset_span ⟨⟨c, hc⟩, rfl⟩
      | zero =>
        intro hz
        have heq : (⟨ueaInclHom L 0, hz⟩ : ueaWeight L n) = 0 := Subtype.ext (map_zero _)
        rw [heq]
        exact Submodule.zero_mem _
      | add a b ha hb iha ihb =>
        intro hab
        have ha' : ueaInclHom L a ∈ ueaWeight L n := by
          rw [← map_homogeneousSubmodule_ueaInclHom L n]
          exact Submodule.mem_map_of_mem ((homogeneousSubmodule_eq_span_dpPBW L n).symm ▸ ha)
        have hb' : ueaInclHom L b ∈ ueaWeight L n := by
          rw [← map_homogeneousSubmodule_ueaInclHom L n]
          exact Submodule.mem_map_of_mem ((homogeneousSubmodule_eq_span_dpPBW L n).symm ▸ hb)
        have heq : (⟨ueaInclHom L (a + b), hab⟩ : ueaWeight L n) =
            ⟨ueaInclHom L a, ha'⟩ + ⟨ueaInclHom L b, hb'⟩ := Subtype.ext (map_add _ _ _)
        rw [heq]
        exact Submodule.add_mem _ (iha ha') (ihb hb')
      | smul r a ha iha =>
        intro hra
        have ha' : ueaInclHom L a ∈ ueaWeight L n := by
          rw [← map_homogeneousSubmodule_ueaInclHom L n]
          exact Submodule.mem_map_of_mem ((homogeneousSubmodule_eq_span_dpPBW L n).symm ▸ ha)
        have heq : (⟨ueaInclHom L (r • a), hra⟩ : ueaWeight L n) = r • ⟨ueaInclHom L a, ha'⟩ :=
          Subtype.ext (map_smul _ _ _)
        rw [heq]
        exact Submodule.smul_mem _ _ (iha ha')
    exact hind x hx hy
  Module.Basis.mk hli hsp

private lemma coe_ueaWeightBasis_apply (n : ℕ)
    (c : { c : LieHomogeneousBasisIdx L →₀ ℕ // basisWeight L c = n }) :
    (ueaWeightBasis L n c : UniversalEnvelopingAlgebra ℚ L) = ueaInclHom L (dpPBW L c.1) := by
  rw [ueaWeightBasis, Module.Basis.mk_apply]

private noncomputable def dualBasisPiece (c : LieHomogeneousBasisIdx L →₀ ℕ) :
    Module.Dual ℚ (ueaWeight L (basisWeight L c)) :=
  have : Finite { d : LieHomogeneousBasisIdx L →₀ ℕ // basisWeight L d = basisWeight L c } :=
    finite_basisWeight_eq L (basisWeight L c)
  (ueaWeightBasis L (basisWeight L c)).dualBasis ⟨c, rfl⟩

private noncomputable def dualBasisElem (c : LieHomogeneousBasisIdx L →₀ ℕ) : GradedDualUEA L :=
  DirectSum.of (fun n ↦ Module.Dual ℚ (ueaWeight L n)) (basisWeight L c) (dualBasisPiece L c)

private lemma liftDual_dualBasisPiece_dpPBW (c d : LieHomogeneousBasisIdx L →₀ ℕ) :
    liftDual L (dualBasisPiece L c) (ueaInclHom L (dpPBW L d)) = if d = c then 1 else 0 := by
  have : Finite { x : LieHomogeneousBasisIdx L →₀ ℕ // basisWeight L x = basisWeight L c } :=
    finite_basisWeight_eq L (basisWeight L c)
  rw [liftDual_apply_of_mem L (dualBasisPiece L c)
    ⟨ueaInclHom L (dpPBW L d), dpPBW_incl_mem_ueaWeight L d⟩]
  by_cases hwt : basisWeight L d = basisWeight L c
  · rw [dite_eq_left hwt]
    have hvec : (⟨ueaInclHom L (dpPBW L d), hwt ▸ dpPBW_incl_mem_ueaWeight L d⟩ :
        ueaWeight L (basisWeight L c)) = ueaWeightBasis L (basisWeight L c) ⟨d, hwt⟩ :=
      Subtype.ext (coe_ueaWeightBasis_apply L (basisWeight L c) ⟨d, hwt⟩).symm
    rw [hvec, dualBasisPiece, Module.Basis.dualBasis_apply_self]
    by_cases hdc : d = c
    · subst hdc; simp
    · have hne : (⟨d, hwt⟩ : { x // basisWeight L x = basisWeight L c }) ≠ ⟨c, rfl⟩ :=
        fun h ↦ hdc (congrArg Subtype.val h)
      simp [hne, hdc]
  · rw [dite_eq_right hwt, ite_eq_right]
    intro hdc
    exact hwt (congrArg (basisWeight L) hdc)

private lemma dualBasisElem_zero : dualBasisElem L 0 = 1 := by
  rw [dualBasisElem]
  have h1 : (1 : GradedDualUEA L) =
      DirectSum.of (fun n ↦ Module.Dual ℚ (ueaWeight L n)) 0 (GradedDualUEA.gone L) := rfl
  rw [h1]
  apply DirectSum.of_eq_of_gradedMonoid_eq
  refine GradedDualUEA.gradedMonoid_mk_ext L (basisWeight_zero L) fun x ↦ ?_
  have : Finite { c : LieHomogeneousBasisIdx L →₀ ℕ // basisWeight L c = 0 } :=
    finite_basisWeight_eq L 0
  let e0 : ueaWeight L 0 ≃ₗ[ℚ] ueaWeight L (basisWeight L 0) :=
    LinearEquiv.ofEq _ _ (congrArg (ueaWeight L) (basisWeight_zero L).symm)
  have hlin : (dualBasisPiece L 0).comp e0.toLinearMap = GradedDualUEA.gone L := by
    apply (ueaWeightBasis L 0).ext
    intro d
    have hd0 : d.1 = 0 := (basisWeight_eq_zero_iff L d.1).mp d.2
    have hval : (ueaWeightBasis L 0 d : UniversalEnvelopingAlgebra ℚ L) = 1 := by
      rw [coe_ueaWeightBasis_apply, hd0]
      simp [dpPBW]
    have hgone : GradedDualUEA.gone L (ueaWeightBasis L 0 d) = 1 := by
      change Coalgebra.counit (R := ℚ) (ueaWeightBasis L 0 d : UniversalEnvelopingAlgebra ℚ L) = 1
      rw [hval, Bialgebra.counit_one]
    have hvec : e0 (ueaWeightBasis L 0 d) = ueaWeightBasis L (basisWeight L 0) ⟨0, rfl⟩ := by
      apply Subtype.ext
      change (ueaWeightBasis L 0 d : UniversalEnvelopingAlgebra ℚ L) =
        (ueaWeightBasis L (basisWeight L 0) ⟨0, rfl⟩ : UniversalEnvelopingAlgebra ℚ L)
      rw [hval, coe_ueaWeightBasis_apply]
      simp [dpPBW]
    change dualBasisPiece L 0 (e0 (ueaWeightBasis L 0 d)) =
      GradedDualUEA.gone L (ueaWeightBasis L 0 d)
    rw [hvec, dualBasisPiece, Module.Basis.dualBasis_apply_self, ite_eq_left rfl, hgone]
  exact LinearMap.congr_fun hlin x

private lemma dualBasisElem_add (c₁ c₂ : LieHomogeneousBasisIdx L →₀ ℕ) :
    dualBasisElem L c₁ * dualBasisElem L c₂ = dualBasisElem L (c₁ + c₂) := by
  classical
  rw [dualBasisElem, dualBasisElem, DirectSum.of_mul_of, dualBasisElem]
  apply DirectSum.of_eq_of_gradedMonoid_eq
  refine GradedDualUEA.gradedMonoid_mk_ext L (basisWeight_add L c₁ c₂).symm fun x ↦ ?_
  let e : ueaWeight L (basisWeight L (c₁ + c₂)) ≃ₗ[ℚ]
      ueaWeight L (basisWeight L c₁ + basisWeight L c₂) :=
    LinearEquiv.ofEq _ _ (congrArg (ueaWeight L) (basisWeight_add L c₁ c₂))
  have hlin : (GradedDualUEA.gmul L (dualBasisPiece L c₁) (dualBasisPiece L c₂)).comp
      e.toLinearMap = dualBasisPiece L (c₁ + c₂) := by
    apply (ueaWeightBasis L (basisWeight L (c₁ + c₂))).ext
    intro d
    let j0Bialg : UniversalEnvelopingAlgebra ℚ (liePolySub L) →ₐc[ℚ]
        UniversalEnvelopingAlgebra ℚ L :=
      TauCeti.UniversalEnvelopingAlgebra.mapBialgHom ℚ (liePolySub L).incl
    have hcomul : ueaComul L (ueaWeightBasis L (basisWeight L (c₁ + c₂)) d :
          UniversalEnvelopingAlgebra ℚ L) =
        ∑ p ∈ Finset.antidiagonal d.1,
          ueaInclHom L (dpPBW L p.1) ⊗ₜ[ℚ] ueaInclHom L (dpPBW L p.2) := by
      rw [coe_ueaWeightBasis_apply]
      have hj0_eq : ∀ z, (j0Bialg : UniversalEnvelopingAlgebra ℚ (liePolySub L) →
            UniversalEnvelopingAlgebra ℚ L) z = ueaInclHom L z := fun z ↦
        AlgHom.congr_fun
          (TauCeti.UniversalEnvelopingAlgebra.mapBialgHom_toAlgHom ℚ (liePolySub L).incl) z
      rw [← hj0_eq (dpPBW L d.1)]
      change (Bialgebra.comulAlgHom ℚ (UniversalEnvelopingAlgebra ℚ L) :
            UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] _) (j0Bialg (dpPBW L d.1)) = _
      rw [Bialgebra.comulAlgHom_apply, ← CoalgHomClass.map_comp_comul_apply j0Bialg (dpPBW L d.1),
        ← Bialgebra.comulAlgHom_apply, comulAlgHom_dpPBW, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change TensorProduct.map (j0Bialg : _ →ₗ[ℚ] _) (j0Bialg : _ →ₗ[ℚ] _)
          (dpPBW L p.1 ⊗ₜ[ℚ] dpPBW L p.2) =
        ueaInclHom L (dpPBW L p.1) ⊗ₜ[ℚ] ueaInclHom L (dpPBW L p.2)
      rw [TensorProduct.map_tmul]
      change (j0Bialg : UniversalEnvelopingAlgebra ℚ (liePolySub L) →
          UniversalEnvelopingAlgebra ℚ L) (dpPBW L p.1) ⊗ₜ[ℚ]
        (j0Bialg : UniversalEnvelopingAlgebra ℚ (liePolySub L) →
          UniversalEnvelopingAlgebra ℚ L) (dpPBW L p.2) = _
      rw [hj0_eq, hj0_eq]
    have hlhs : GradedDualUEA.gmul L (dualBasisPiece L c₁) (dualBasisPiece L c₂)
          (e (ueaWeightBasis L (basisWeight L (c₁ + c₂)) d)) =
        ∑ p ∈ Finset.antidiagonal d.1,
          liftDual L (dualBasisPiece L c₁) (ueaInclHom L (dpPBW L p.1)) *
            liftDual L (dualBasisPiece L c₂) (ueaInclHom L (dpPBW L p.2)) := by
      change (WithConv.toConv (liftDual L (dualBasisPiece L c₁)) *
          WithConv.toConv (liftDual L (dualBasisPiece L c₂))).ofConv
          (ueaWeightBasis L (basisWeight L (c₁ + c₂)) d : UniversalEnvelopingAlgebra ℚ L) = _
      change (WithConv.toConv (liftDual L (dualBasisPiece L c₁)) *
          WithConv.toConv (liftDual L (dualBasisPiece L c₂)))
          (ueaWeightBasis L (basisWeight L (c₁ + c₂)) d : UniversalEnvelopingAlgebra ℚ L) = _
      rw [LinearMap.convMul_apply]
      change (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map
          (liftDual L (dualBasisPiece L c₁)) (liftDual L (dualBasisPiece L c₂)))
          (ueaComul L (ueaWeightBasis L (basisWeight L (c₁ + c₂)) d :
            UniversalEnvelopingAlgebra ℚ L)) = _
      rw [hcomul, map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ rfl
    have hsum : (∑ p ∈ Finset.antidiagonal d.1,
          liftDual L (dualBasisPiece L c₁) (ueaInclHom L (dpPBW L p.1)) *
            liftDual L (dualBasisPiece L c₂) (ueaInclHom L (dpPBW L p.2))) =
        if d.1 = c₁ + c₂ then 1 else 0 := by
      have hterm : ∀ p ∈ Finset.antidiagonal d.1,
          liftDual L (dualBasisPiece L c₁) (ueaInclHom L (dpPBW L p.1)) *
            liftDual L (dualBasisPiece L c₂) (ueaInclHom L (dpPBW L p.2)) =
          if p = (c₁, c₂) then (1 : ℚ) else 0 := fun p _ ↦ by
        rw [liftDual_dualBasisPiece_dpPBW, liftDual_dualBasisPiece_dpPBW]
        by_cases hp1 : p.1 = c₁ <;> by_cases hp2 : p.2 = c₂
        · have hp : p = (c₁, c₂) := Prod.ext hp1 hp2
          simp [hp]
        · have hp : p ≠ (c₁, c₂) := fun h ↦ hp2 (congrArg Prod.snd h)
          simp [hp1, hp2, hp]
        · have hp : p ≠ (c₁, c₂) := fun h ↦ hp1 (congrArg Prod.fst h)
          simp [hp1, hp2, hp]
        · have hp : p ≠ (c₁, c₂) := fun h ↦ hp1 (congrArg Prod.fst h)
          simp [hp1, hp2, hp]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hdc : d.1 = c₁ + c₂
      · simp [hdc]
      · have hnot : (c₁, c₂) ∉ Finset.antidiagonal d.1 := by
          rw [Finset.mem_antidiagonal]
          exact Ne.symm hdc
        simp [hdc, hnot]
    have hrhs : dualBasisPiece L (c₁ + c₂) (ueaWeightBasis L (basisWeight L (c₁ + c₂)) d) =
        if d.1 = c₁ + c₂ then 1 else 0 := by
      have : Finite { x : LieHomogeneousBasisIdx L →₀ ℕ //
          basisWeight L x = basisWeight L (c₁ + c₂) } :=
        finite_basisWeight_eq L (basisWeight L (c₁ + c₂))
      rw [dualBasisPiece, Module.Basis.dualBasis_apply_self]
      by_cases hdc : d.1 = c₁ + c₂
      · have hd_eq : d = ⟨c₁ + c₂, rfl⟩ := Subtype.ext hdc
        simp [hd_eq]
      · have hd_ne : d ≠ ⟨c₁ + c₂, rfl⟩ := fun h ↦ hdc (congrArg Subtype.val h)
        simp [hd_ne, hdc]
    exact hlhs.trans (hsum.trans hrhs.symm)
  exact LinearMap.congr_fun hlin x

private noncomputable def dualBasisPieceFamily (n : ℕ) :
    Module.Basis { c : LieHomogeneousBasisIdx L →₀ ℕ // basisWeight L c = n } ℚ
      (Module.Dual ℚ (ueaWeight L n)) :=
  have : Finite { c : LieHomogeneousBasisIdx L →₀ ℕ // basisWeight L c = n } :=
    finite_basisWeight_eq L n
  (ueaWeightBasis L n).dualBasis

private noncomputable def dualBasis :
    Module.Basis (LieHomogeneousBasisIdx L →₀ ℕ) ℚ (GradedDualUEA L) :=
  let e : (Σ n : ℕ, { c : LieHomogeneousBasisIdx L →₀ ℕ // basisWeight L c = n }) ≃
      (LieHomogeneousBasisIdx L →₀ ℕ) :=
    { toFun := fun p ↦ p.2.1
      invFun := fun c ↦ ⟨basisWeight L c, ⟨c, rfl⟩⟩
      left_inv := fun ⟨n, ⟨c, hc⟩⟩ ↦ by subst hc; rfl
      right_inv := fun _ ↦ rfl }
  (directSumBasis (dualBasisPieceFamily L)).reindex e

private lemma dualBasis_apply (c : LieHomogeneousBasisIdx L →₀ ℕ) :
    dualBasis L c = dualBasisElem L c := by
  classical
  rw [dualBasis, Module.Basis.reindex_apply]
  change directSumBasis (dualBasisPieceFamily L) ⟨basisWeight L c, ⟨c, rfl⟩⟩ = dualBasisElem L c
  rw [directSumBasis_apply]
  rfl

private noncomputable def mvPolyToDualAlgHom :
    MvPolynomial (LieHomogeneousBasisIdx L) ℚ →ₐ[ℚ] GradedDualUEA L :=
  MvPolynomial.aeval fun i ↦ dualBasisElem L (Finsupp.single i 1)

private lemma mvPolyToDualAlgHom_monomial_one (c : LieHomogeneousBasisIdx L →₀ ℕ) :
    mvPolyToDualAlgHom L (MvPolynomial.monomial c 1) = dualBasisElem L c := by
  induction c using Finsupp.induction with
  | zero =>
    rw [MvPolynomial.monomial_zero', MvPolynomial.C_1, map_one, dualBasisElem_zero]
  | single_add a b c' _ hb ih =>
    clear hb
    have hpow : mvPolyToDualAlgHom L (MvPolynomial.monomial (Finsupp.single a b) 1) =
        dualBasisElem L (Finsupp.single a b) := by
      rw [← MvPolynomial.X_pow_eq_monomial, map_pow, mvPolyToDualAlgHom, MvPolynomial.aeval_X]
      induction b with
      | zero => simp [dualBasisElem_zero]
      | succ k ihk =>
        rw [pow_succ, ihk, dualBasisElem_add, Finsupp.single_add]
    rw [← one_mul (1 : ℚ), ← MvPolynomial.monomial_mul_monomial, map_mul, hpow, ih,
      dualBasisElem_add]

private lemma mvPolyToDualAlgHom_bijective :
    Function.Bijective (mvPolyToDualAlgHom L) := by
  have hlin : (mvPolyToDualAlgHom L).toLinearMap =
      ((MvPolynomial.basisMonomials (LieHomogeneousBasisIdx L) ℚ).equiv (dualBasis L)
        (Equiv.refl _)).toLinearMap := by
    apply (MvPolynomial.basisMonomials (LieHomogeneousBasisIdx L) ℚ).ext
    intro c
    have h1 : (mvPolyToDualAlgHom L).toLinearMap
        ((MvPolynomial.basisMonomials (LieHomogeneousBasisIdx L) ℚ) c) = dualBasis L c := by
      change mvPolyToDualAlgHom L ((MvPolynomial.basisMonomials (LieHomogeneousBasisIdx L) ℚ) c) =
        dualBasis L c
      rw [MvPolynomial.coe_basisMonomials, mvPolyToDualAlgHom_monomial_one, dualBasis_apply]
    have h2 : ((MvPolynomial.basisMonomials (LieHomogeneousBasisIdx L) ℚ).equiv (dualBasis L)
          (Equiv.refl _)).toLinearMap
        ((MvPolynomial.basisMonomials (LieHomogeneousBasisIdx L) ℚ) c) = dualBasis L c := by
      change ((MvPolynomial.basisMonomials (LieHomogeneousBasisIdx L) ℚ).equiv (dualBasis L)
          (Equiv.refl _)) ((MvPolynomial.basisMonomials (LieHomogeneousBasisIdx L) ℚ) c) =
        dualBasis L c
      rw [Module.Basis.equiv_apply, Equiv.refl_apply]
    exact h1.trans h2.symm
  change Function.Bijective (mvPolyToDualAlgHom L).toLinearMap
  rw [hlin]
  exact ((MvPolynomial.basisMonomials (LieHomogeneousBasisIdx L) ℚ).equiv (dualBasis L)
    (Equiv.refl _)).bijective

/-- For every Lie subalgebra `L : LieSubalgebra ℚ IharaLie`, the graded dual `GradedDualUEA L`
of $\mathcal{U}(L)$ is isomorphic as a $\mathbb{Q}$-algebra to the polynomial ring
`MvPolynomial (LieHomogeneousBasisIdx L) ℚ`. -/
noncomputable def gradedDualUEAMvPolyEquiv :
    GradedDualUEA L ≃ₐ[ℚ] MvPolynomial (LieHomogeneousBasisIdx L) ℚ :=
  (AlgEquiv.ofBijective (mvPolyToDualAlgHom L) (mvPolyToDualAlgHom_bijective L)).symm

/-- Compatibility of `gradedDualUEAMvPolyEquiv L` with the counit `GradedDualUEA.counit L`
and polynomial evaluation at `0`. -/
theorem eval_zero_gradedDualUEAMvPolyEquiv (x : GradedDualUEA L) :
    MvPolynomial.eval 0 (gradedDualUEAMvPolyEquiv L x) = GradedDualUEA.counit L x := by
  set p := gradedDualUEAMvPolyEquiv L x
  have hx : mvPolyToDualAlgHom L p = x := by
    have h := (AlgEquiv.ofBijective (mvPolyToDualAlgHom L)
      (mvPolyToDualAlgHom_bijective L)).apply_symm_apply x
    rwa [AlgEquiv.ofBijective_apply] at h
  conv_rhs => rw [← hx]
  have heq : (MvPolynomial.aeval (0 : LieHomogeneousBasisIdx L → ℚ) :
      MvPolynomial (LieHomogeneousBasisIdx L) ℚ →ₐ[ℚ] ℚ) =
      (GradedDualUEA.counit L).comp (mvPolyToDualAlgHom L) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [MvPolynomial.aeval_X, Pi.zero_apply, AlgHom.comp_apply, mvPolyToDualAlgHom]
    change (0 : ℚ) = GradedDualUEA.counit L (dualBasisElem L (Finsupp.single i 1))
    rw [dualBasisElem, GradedDualUEA.counit_of_ne_zero]
    have hwt : basisWeight L (Finsupp.single i 1) = i.1 := by
      simp [basisWeight]
    have hpos := one_le_weight_of_lieHomogeneousBasisIdx L i
    omega
  change MvPolynomial.eval 0 p = ((GradedDualUEA.counit L).comp (mvPolyToDualAlgHom L)) p
  rw [← MvPolynomial.aeval_eq_eval]
  exact AlgHom.congr_fun heq p

end DualPolynomial

end PaperLib.MultipleZeta
