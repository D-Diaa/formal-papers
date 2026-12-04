module

public import PaperLib.Algebra.Coalgebra.Iterated
public import PaperLib.Combinatorics.SymmetricFunction.QuasisymmetricFunction.MonomialAlgebra
public import Mathlib.RingTheory.Bialgebra.Equiv

import Mathlib.RingTheory.MvPowerSeries.Rename
import TauCeti.Algebra.Bialgebra.BaseChange

/-!
# Coalgebra, Bialgebra, Hopf Algebra, and Base Change of `QuasisymmetricFunction`

This module equips `PaperLib.QuasisymmetricFunction R` over any commutative semiring $R$ with its
canonical deconcatenation coalgebra and bialgebra structure, proves that over any commutative ring
$R$ it is connected $\mathbb{N}$-graded (and hence a Hopf algebra via Takeuchi's antipode
construction), computes the iterated comultiplication and fundamental character-projection
convolution functionals on the monomial basis $\{M_\alpha\}$, and constructs the canonical scalar-
extension bialgebra isomorphism $A \otimes_R \mathrm{QSym}(R) \simeq \mathrm{QSym}(A)$.

## Main declarations

- `PaperLib.QuasisymmetricFunction.counitAlgHom`,
  `PaperLib.QuasisymmetricFunction.comulAlgHom`,
  `PaperLib.QuasisymmetricFunction.instBialgebra`,
  `PaperLib.QuasisymmetricFunction.counit_monomial`,
  `PaperLib.QuasisymmetricFunction.comul_monomial`: deconcatenation bialgebra structure on
  `PaperLib.QuasisymmetricFunction R` over any `CommSemiring R`.
- `PaperLib.QuasisymmetricFunction.splitTrunc`,
  `PaperLib.QuasisymmetricFunction.splitTrunc_tmul`,
  `PaperLib.QuasisymmetricFunction.ext_splitTrunc`,
  `PaperLib.QuasisymmetricFunction.splitTrunc_comul`:
  split-alphabet truncation embedding into `MvPolynomial (Fin d ⊕ Fin e) R`.
- `PaperLib.QuasisymmetricFunction.instIsConnectedGraded`,
  `PaperLib.QuasisymmetricFunction.instHopfAlgebra`:
  connected $\mathbb{N}$-graded bialgebra and Takeuchi Hopf algebra over any `CommRing R`.
- `PaperLib.QuasisymmetricFunction.compSplits`,
  `PaperLib.QuasisymmetricFunction.mem_compSplits_iff`,
  `PaperLib.QuasisymmetricFunction.iteratedComul_monomial`,
  `PaperLib.QuasisymmetricFunction.evalFirstOne_convProd_monomial`: explicit iterated coproduct of
  $M_\alpha$ and duality $\varphi_\alpha(M_\gamma) = \delta_{\alpha,\gamma}$ for the fundamental
  character `evalFirstOne`.
- `PaperLib.QuasisymmetricFunction.mapRingHom`,
  `PaperLib.QuasisymmetricFunction.baseChangeBialgEquiv`: base change of ring homomorphisms and
  the canonical `A`-bialgebra isomorphism $A \otimes_R \mathrm{QSym}(R) \simeq \mathrm{QSym}(A)$.
-/

public section

open scoped TensorProduct

namespace PaperLib.QuasisymmetricFunction

section SplitTruncHelpers

private lemma monomProfile_mapDomain_strictMono {k : ℕ} (e : Fin k ↪o ℕ+) (q : Fin k →₀ ℕ) :
    monomProfile (Finsupp.mapDomain e q) = (q.support.sort (· ≤ ·)).map fun r ↦
      Nat.toPNat (max 1 (q r)) (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (q r))) := by
  have hsupp : (Finsupp.mapDomain e q).support = q.support.map e.toEmbedding :=
    Finsupp.support_mapDomain_embedding e.toEmbedding q
  have hsort : (q.support.map e.toEmbedding).sort (· ≤ ·) = (q.support.sort (· ≤ ·)).map e :=
    (StrictMonoOn.map_finsetSort e.toEmbedding q.support (e.strictMono.strictMonoOn _)).symm
  rw [monomProfile_def, hsupp, hsort, List.map_map]
  refine List.map_congr_left fun r _ ↦ PNat.eq ?_
  change max 1 ((Finsupp.mapDomain e q) (e r)) = max 1 (q r)
  rw [Finsupp.mapDomain_apply_of_injective e.injective]

private def truncEmb (d : ℕ) : Fin d ↪o ℕ+ :=
  OrderEmbedding.ofStrictMono (truncIncl d) fun _ _ h ↦ Nat.succ_lt_succ h

private lemma monomProfile_mapDomain_sum {d e : ℕ} (w : Fin d ⊕ Fin e →₀ ℕ) :
    monomProfile (Finsupp.mapDomain (truncIncl (d + e)) (w.equivMapDomain finSumFinEquiv)) =
      monomProfile (Finsupp.mapDomain (truncIncl d) (w.comapDomain Sum.inl Sum.inl_injective.injOn))
        ++ monomProfile
          (Finsupp.mapDomain (truncIncl e) (w.comapDomain Sum.inr Sum.inr_injective.injOn)) := by
  classical
  let embSum : Fin (d + e) ↪o ℕ+ := truncEmb (d + e)
  let u : Fin d →₀ ℕ := w.comapDomain Sum.inl Sum.inl_injective.injOn
  let v : Fin e →₀ ℕ := w.comapDomain Sum.inr Sum.inr_injective.injOn
  let w' : Fin (d + e) →₀ ℕ := w.equivMapDomain finSumFinEquiv
  have hL : monomProfile (Finsupp.mapDomain (truncIncl (d + e)) w') =
      (w'.support.sort (· ≤ ·)).map fun r ↦
        Nat.toPNat (max 1 (w' r)) (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (w' r))) :=
    monomProfile_mapDomain_strictMono embSum w'
  have hu : monomProfile (Finsupp.mapDomain (truncIncl d) u) =
      (u.support.sort (· ≤ ·)).map fun r ↦
        Nat.toPNat (max 1 (u r)) (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (u r))) :=
    monomProfile_mapDomain_strictMono (truncEmb d) u
  have hv : monomProfile (Finsupp.mapDomain (truncIncl e) v) =
      (v.support.sort (· ≤ ·)).map fun r ↦
        Nat.toPNat (max 1 (v r)) (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 (v r))) :=
    monomProfile_mapDomain_strictMono (truncEmb e) v
  let fL : Fin d ↪ Fin (d + e) := ⟨fun i ↦ finSumFinEquiv (Sum.inl i),
    finSumFinEquiv.injective.comp Sum.inl_injective⟩
  let fR : Fin e ↪ Fin (d + e) := ⟨fun j ↦ finSumFinEquiv (Sum.inr j),
    finSumFinEquiv.injective.comp Sum.inr_injective⟩
  have hfL_mono : StrictMono fL := fun _ _ h ↦ by
    change (finSumFinEquiv (Sum.inl _) : ℕ) < (finSumFinEquiv (Sum.inl _) : ℕ)
    simp only [finSumFinEquiv_apply_left, Fin.val_castAdd]; exact h
  have hfR_mono : StrictMono fR := fun _ _ h ↦ by
    change (finSumFinEquiv (Sum.inr _) : ℕ) < (finSumFinEquiv (Sum.inr _) : ℕ)
    simp only [finSumFinEquiv_apply_right, Fin.val_natAdd]; omega
  have hsupp_eq : w'.support = u.support.map fL ∪ v.support.map fR := by
    ext x
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective x
    cases s with
    | inl i =>
      simp only [Finset.mem_union, Finset.mem_map, Finsupp.mem_support_iff, w',
        Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply, fL, fR, u,
        Finsupp.comapDomain_apply, Function.Embedding.coeFn_mk]
      constructor
      · intro hi; left; exact ⟨i, hi, rfl⟩
      · rintro (⟨i', hi', hEq⟩ | ⟨j', _, hEq⟩)
        · obtain rfl : i' = i := Sum.inl.inj (finSumFinEquiv.injective hEq); exact hi'
        · exact absurd (finSumFinEquiv.injective hEq) Sum.inr_ne_inl
    | inr j =>
      simp only [Finset.mem_union, Finset.mem_map, Finsupp.mem_support_iff, w',
        Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply, fL, fR, v,
        Finsupp.comapDomain_apply, Function.Embedding.coeFn_mk]
      constructor
      · intro hj; right; exact ⟨j, hj, rfl⟩
      · rintro (⟨i', _, hEq⟩ | ⟨j', hj', hEq⟩)
        · exact absurd (finSumFinEquiv.injective hEq) Sum.inl_ne_inr
        · obtain rfl : j' = j := Sum.inr.inj (finSumFinEquiv.injective hEq); exact hj'
  have hlt_lr : ∀ x ∈ u.support.map fL, ∀ y ∈ v.support.map fR, x < y := by
    intro x hx y hy
    rw [Finset.mem_map] at hx hy
    rcases hx with ⟨i, _, rfl⟩
    rcases hy with ⟨j, _, rfl⟩
    change (finSumFinEquiv (Sum.inl i) : ℕ) < (finSumFinEquiv (Sum.inr j) : ℕ)
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd,
      Fin.val_natAdd]
    omega
  have hsort_merge :
      (w'.support.sort (· ≤ ·)) = (u.support.sort (· ≤ ·)).map fL ++
        (v.support.sort (· ≤ ·)).map fR := by
    rw [hsupp_eq]
    have hdisj : Disjoint (u.support.map fL) (v.support.map fR) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact (hlt_lr z hz1 z hz2).ne rfl
    have hperm :
        List.Perm ((u.support.map fL ∪ v.support.map fR).sort (· ≤ ·))
          ((u.support.map fL).sort (· ≤ ·) ++ (v.support.map fR).sort (· ≤ ·)) := by
      rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Finset.sort_eq, Finset.sort_eq,
        Finset.sort_eq, ← Finset.disjUnion_eq_union _ _ hdisj]
      rfl
    have hpair :
        ((u.support.map fL).sort (· ≤ ·) ++ (v.support.map fR).sort (· ≤ ·)).Pairwise (· ≤ ·) :=
      List.pairwise_append.mpr ⟨Finset.pairwise_sort _ _, Finset.pairwise_sort _ _,
        fun x hx y hy ↦
          le_of_lt (hlt_lr x ((Finset.mem_sort _).mp hx) y ((Finset.mem_sort _).mp hy))⟩
    have h1 :
        (u.support.map fL ∪ v.support.map fR).sort (· ≤ ·) =
          (u.support.map fL).sort (· ≤ ·) ++ (v.support.map fR).sort (· ≤ ·) :=
      hperm.eq_of_pairwise' (Finset.pairwise_sort _ _) hpair
    have h2 : (u.support.map fL).sort (· ≤ ·) = (u.support.sort (· ≤ ·)).map fL :=
      (StrictMonoOn.map_finsetSort fL u.support (hfL_mono.strictMonoOn _)).symm
    have h3 : (v.support.map fR).sort (· ≤ ·) = (v.support.sort (· ≤ ·)).map fR :=
      (StrictMonoOn.map_finsetSort fR v.support (hfR_mono.strictMonoOn _)).symm
    rwa [h2, h3] at h1
  change monomProfile (Finsupp.mapDomain (truncIncl (d + e)) w') =
    monomProfile (Finsupp.mapDomain (truncIncl d) u) ++
      monomProfile (Finsupp.mapDomain (truncIncl e) v)
  rw [hL, hsort_merge, List.map_append, List.map_map, List.map_map, hu, hv]
  congr 1
  · refine List.map_congr_left fun i _ ↦ PNat.eq ?_
    change max 1 (w' (finSumFinEquiv (Sum.inl i))) = max 1 (u i)
    dsimp only [w', u]
    rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply, Finsupp.comapDomain_apply]
  · refine List.map_congr_left fun j _ ↦ PNat.eq ?_
    change max 1 (w' (finSumFinEquiv (Sum.inr j))) = max 1 (v j)
    dsimp only [w', v]
    rw [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply, Finsupp.comapDomain_apply]

private lemma mapDomain_inr_inl {α β M : Type*} [AddCommMonoid M] (v : β →₀ M) (i : α) :
    Finsupp.mapDomain (Sum.inr : β → α ⊕ β) v (Sum.inl i) = 0 :=
  Finsupp.mapDomain_of_notMem_range v (Sum.inl i) (by rintro ⟨j, hj⟩; exact Sum.inr_ne_inl hj)

private lemma mapDomain_inl_inr {α β M : Type*} [AddCommMonoid M] (u : α →₀ M) (j : β) :
    Finsupp.mapDomain (Sum.inl : α → α ⊕ β) u (Sum.inr j) = 0 :=
  Finsupp.mapDomain_of_notMem_range u (Sum.inr j) (by rintro ⟨i, hi⟩; exact Sum.inl_ne_inr hi)

private lemma coeff_rename_inl_mul_inr {R : Type*} [CommSemiring R] {d e : ℕ}
    (p : MvPolynomial (Fin d) R) (q : MvPolynomial (Fin e) R) (w : Fin d ⊕ Fin e →₀ ℕ) :
    (MvPolynomial.rename Sum.inl p * MvPolynomial.rename Sum.inr q).coeff w =
      p.coeff (w.comapDomain Sum.inl Sum.inl_injective.injOn) *
        q.coeff (w.comapDomain Sum.inr Sum.inr_injective.injOn) := by
  classical
  let u : Fin d →₀ ℕ := w.comapDomain Sum.inl Sum.inl_injective.injOn
  let v : Fin e →₀ ℕ := w.comapDomain Sum.inr Sum.inr_injective.injOn
  let ua : Fin d ⊕ Fin e →₀ ℕ := Finsupp.mapDomain Sum.inl u
  let vb : Fin d ⊕ Fin e →₀ ℕ := Finsupp.mapDomain Sum.inr v
  have hw_eq : ua + vb = w := by
    ext s; cases s with
    | inl i =>
      rw [Finsupp.add_apply]
      change Finsupp.mapDomain Sum.inl u (Sum.inl i) +
        Finsupp.mapDomain Sum.inr v (Sum.inl i) = w (Sum.inl i)
      rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, mapDomain_inr_inl, add_zero,
        Finsupp.comapDomain_apply]
    | inr j =>
      rw [Finsupp.add_apply]
      change Finsupp.mapDomain Sum.inl u (Sum.inr j) +
        Finsupp.mapDomain Sum.inr v (Sum.inr j) = w (Sum.inr j)
      rw [mapDomain_inl_inr, Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_add,
        Finsupp.comapDomain_apply]
  rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (ua, vb)]
  · rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective,
      MvPolynomial.coeff_rename_mapDomain _ Sum.inr_injective]
  · intro ab hab hne
    rw [Finset.mem_antidiagonal] at hab
    by_contra hnz
    have hp_nz : (MvPolynomial.rename Sum.inl p).coeff ab.1 ≠ 0 := fun h0 ↦ hnz (by simp [h0])
    have hq_nz : (MvPolynomial.rename Sum.inr q).coeff ab.2 ≠ 0 := fun h0 ↦ hnz (by simp [h0])
    obtain ⟨u', hu', _⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hp_nz
    obtain ⟨v', hv', _⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hq_nz
    have hsum : Finsupp.mapDomain Sum.inl u' + Finsupp.mapDomain Sum.inr v' = w := by
      rwa [hu', hv']
    have hu_eq : u' = u := by
      ext i
      have hi := DFunLike.congr_fun hsum (Sum.inl i)
      rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        mapDomain_inr_inl, add_zero] at hi
      exact hi
    have hv_eq : v' = v := by
      ext j
      have hj := DFunLike.congr_fun hsum (Sum.inr j)
      rw [Finsupp.add_apply, mapDomain_inl_inr,
        Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_add] at hj
      exact hj
    exact hne (Prod.ext (hu'.symm.trans (congrArg _ hu_eq)) (hv'.symm.trans (congrArg _ hv_eq)))
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr hw_eq) hnot

private lemma take_drop_sum_eq_ite {R : Type*} [CommSemiring R] (α p₁ p₂ : List ℕ+) :
    (∑ i ∈ Finset.range (α.length + 1),
      (if α.take i = p₁ then (1 : R) else 0) * (if α.drop i = p₂ then (1 : R) else 0)) =
      if p₁ ++ p₂ = α then 1 else 0 := by
  classical
  by_cases h : p₁ ++ p₂ = α
  · rw [ite_eq_left h]
    have hlen : p₁.length < α.length + 1 := by rw [← h, List.length_append]; omega
    rw [Finset.sum_eq_single p₁.length]
    · have htake : α.take p₁.length = p₁ := by rw [← h, List.take_left]
      have hdrop : α.drop p₁.length = p₂ := by rw [← h, List.drop_left]
      simp [htake, hdrop]
    · intro i hi hne
      by_cases ht : α.take i = p₁
      · exfalso
        have hlen_i : i ≤ α.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hc := congrArg List.length ht
        rw [List.length_take, Nat.min_eq_left hlen_i] at hc
        exact hne hc
      · simp [ht]
    · intro hnot; exact absurd (Finset.mem_range.mpr hlen) hnot
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases ht : α.take i = p₁
    · have hd : α.drop i ≠ p₂ := fun hd ↦ h (by rw [← ht, ← hd, List.take_append_drop])
      simp [hd]
    · simp [ht]

end SplitTruncHelpers

section BialgebraStructure

variable {R : Type*} [CommSemiring R]

variable (R) in
private noncomputable def comulLin :
    QuasisymmetricFunction R →ₗ[R] QuasisymmetricFunction R ⊗[R] QuasisymmetricFunction R :=
  (basisM R).constr R fun α ↦
    ∑ i ∈ Finset.range (α.length + 1),
      (monomial (α.take i) : QuasisymmetricFunction R) ⊗ₜ[R] monomial (α.drop i)

private lemma comulLin_monomial (α : List ℕ+) :
    comulLin R (monomial α) =
      ∑ i ∈ Finset.range (α.length + 1),
        (monomial (α.take i) : QuasisymmetricFunction R) ⊗ₜ[R] monomial (α.drop i) := by
  conv_lhs => rw [comulLin]; arg 2; rw [← basisM_apply (R := R) α]
  rw [Module.Basis.constr_basis]

variable (R) in
/-- The coalgebra counit of `QuasisymmetricFunction R`, mapping $M_\emptyset \mapsto 1$ and
$M_\alpha \mapsto 0$ for $\alpha \ne \emptyset$ (algebraically, specialization at zero variables).
-/
@[expose] noncomputable def counitAlgHom : QuasisymmetricFunction R →ₐ[R] R :=
  (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).toAlgHom.comp (truncVars 0)

/-- The counit of `QuasisymmetricFunction R` evaluates to `1` on `monomial []` and `0` on
nonempty `monomial α`. -/
@[simp] theorem counitAlgHom_monomial (α : List ℕ+) :
    counitAlgHom R (monomial α) = if α = [] then 1 else 0 := by
  cases α with
  | nil => simp [counitAlgHom]
  | cons a β =>
    rw [counitAlgHom, AlgHom.comp_apply, truncVars_monomial_eq_zero_of_lt_length (by simp),
      map_zero, ite_eq_right (List.cons_ne_nil a β)]

/-- Evaluating `QuasisymmetricFunction R ⊗[R] QuasisymmetricFunction R` on two disjoint finite
alphabets `Fin d` and `Fin e`. -/
@[expose] noncomputable def splitTrunc (d e : ℕ) :
    QuasisymmetricFunction R ⊗[R] QuasisymmetricFunction R →ₐ[R] MvPolynomial (Fin d ⊕ Fin e) R :=
  Algebra.TensorProduct.productMap ((MvPolynomial.rename Sum.inl).comp (truncVars d))
    ((MvPolynomial.rename Sum.inr).comp (truncVars e))

/-- Action of `QuasisymmetricFunction.splitTrunc` on pure tensors. -/
@[simp] theorem splitTrunc_tmul (d e : ℕ) (f g : QuasisymmetricFunction R) :
    splitTrunc d e (f ⊗ₜ[R] g) =
      MvPolynomial.rename Sum.inl (truncVars d f) * MvPolynomial.rename Sum.inr (truncVars e g) :=
  rfl

/-- Uniqueness of `QuasisymmetricFunction R ⊗[R] QuasisymmetricFunction R` via finite-variable
`splitTrunc` evaluations. -/
theorem ext_splitTrunc {x y : QuasisymmetricFunction R ⊗[R] QuasisymmetricFunction R}
    (h : ∀ d e : ℕ, splitTrunc d e x = splitTrunc d e y) : x = y := by
  classical
  let b := (basisM R).tensorProduct (basisM R)
  refine b.ext_elem fun ⟨α, β⟩ ↦ ?_
  let uα : Fin α.length →₀ ℕ := ∑ r : Fin α.length, Finsupp.single r (α.get r : ℕ)
  let vβ : Fin β.length →₀ ℕ := ∑ r : Fin β.length, Finsupp.single r (β.get r : ℕ)
  let w : Fin α.length ⊕ Fin β.length →₀ ℕ :=
    Finsupp.mapDomain Sum.inl uα + Finsupp.mapDomain Sum.inr vβ
  have huα : Finsupp.mapDomain (truncIncl α.length) uα = stdMonom α := by
    rw [stdMonom_def, ← Finsupp.mapDomain.addMonoidHom_apply, map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finsupp.mapDomain_single
  have hvβ : Finsupp.mapDomain (truncIncl β.length) vβ = stdMonom β := by
    rw [stdMonom_def, ← Finsupp.mapDomain.addMonoidHom_apply, map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ Finsupp.mapDomain_single
  have hwu : w.comapDomain Sum.inl Sum.inl_injective.injOn = uα := by
    ext i
    dsimp only [w]
    rw [Finsupp.comapDomain_apply, Finsupp.add_apply,
      Finsupp.mapDomain_apply_of_injective Sum.inl_injective, mapDomain_inr_inl, add_zero]
  have hwv : w.comapDomain Sum.inr Sum.inr_injective.injOn = vβ := by
    ext j
    dsimp only [w]
    rw [Finsupp.comapDomain_apply, Finsupp.add_apply, mapDomain_inl_inr,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_add]
  have hcoeff (z : QuasisymmetricFunction R ⊗[R] QuasisymmetricFunction R) :
      (splitTrunc α.length β.length z).coeff w = b.repr z (α, β) := by
    conv_lhs =>
      rw [← b.linearCombination_repr z, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ p ∈ (b.repr z).support,
        (splitTrunc α.length β.length (b.repr z p • b p)).coeff w =
          if p = (α, β) then b.repr z (α, β) else 0 := by
      rintro ⟨γ, δ⟩ _
      have hb : b (γ, δ) =
          (monomial γ : QuasisymmetricFunction R) ⊗ₜ[R] monomial δ := by
        simp [b, basisM_apply]
      rw [hb, map_smul, MvPolynomial.coeff_smul, splitTrunc_tmul, coeff_rename_inl_mul_inr,
        hwu, hwv, coeff_truncVars, coeff_truncVars, huα, hvβ, ← coeffM_def, ← coeffM_def,
        coeffM_monomial, coeffM_monomial]
      by_cases h1 : γ = α <;> by_cases h2 : δ = β
      · subst h1; subst h2; simp
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    rw [Finset.sum_congr rfl hterm]
    by_cases hmem : (α, β) ∈ (b.repr z).support
    · rw [Finset.sum_eq_single (α, β) (fun _ _ hne ↦ ite_eq_right hne) (fun hn ↦ absurd hmem hn),
        ite_eq_left rfl]
    · rw [Finsupp.notMem_support_iff.mp hmem]
      exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun hEq ↦ by subst hEq; exact hmem ‹_›
  rw [← hcoeff x, ← hcoeff y, h α.length β.length]

private lemma splitTrunc_comulLin (d e : ℕ) (f : QuasisymmetricFunction R) :
    splitTrunc d e (comulLin R f) =
      MvPolynomial.rename finSumFinEquiv.symm (truncVars (d + e) f) := by
  classical
  have hbasis : ∀ α : List ℕ+,
      splitTrunc d e (comulLin R (monomial α)) =
        MvPolynomial.rename finSumFinEquiv.symm (truncVars (d + e) (monomial α)) := by
    intro α
    rw [comulLin_monomial, map_sum]
    refine MvPolynomial.ext _ _ fun w ↦ ?_
    rw [MvPolynomial.coeff_sum]
    have hcoeff_eq : ∀ i ∈ Finset.range (α.length + 1),
        (splitTrunc d e ((monomial (α.take i) : QuasisymmetricFunction R) ⊗ₜ[R]
          monomial (α.drop i))).coeff w =
          (if monomProfile (Finsupp.mapDomain (truncIncl d)
              (w.comapDomain Sum.inl Sum.inl_injective.injOn)) = α.take i then (1 : R) else 0) *
            (if monomProfile (Finsupp.mapDomain (truncIncl e)
              (w.comapDomain Sum.inr Sum.inr_injective.injOn)) = α.drop i then 1 else 0) := by
      intro i _
      rw [splitTrunc_tmul, coeff_rename_inl_mul_inr, coeff_truncVars, coeff_truncVars,
        toPowerSeries_monomial, toPowerSeries_monomial, coeff_monomSeries, coeff_monomSeries]
    rw [Finset.sum_congr rfl hcoeff_eq]
    have hswap : ∀ i ∈ Finset.range (α.length + 1),
        (if monomProfile (Finsupp.mapDomain (truncIncl d)
            (w.comapDomain Sum.inl Sum.inl_injective.injOn)) = α.take i then (1 : R) else 0) *
          (if monomProfile (Finsupp.mapDomain (truncIncl e)
            (w.comapDomain Sum.inr Sum.inr_injective.injOn)) = α.drop i then 1 else 0) =
        (if α.take i = monomProfile (Finsupp.mapDomain (truncIncl d)
            (w.comapDomain Sum.inl Sum.inl_injective.injOn)) then (1 : R) else 0) *
          (if α.drop i = monomProfile (Finsupp.mapDomain (truncIncl e)
            (w.comapDomain Sum.inr Sum.inr_injective.injOn)) then 1 else 0) :=
      fun _ _ ↦ by simp only [eq_comm]
    rw [Finset.sum_congr rfl hswap, take_drop_sum_eq_ite]
    have hrhs : (MvPolynomial.rename finSumFinEquiv.symm
        (truncVars (d + e) (monomial α : QuasisymmetricFunction R))).coeff w =
        (truncVars (d + e) (monomial α : QuasisymmetricFunction R)).coeff
          (w.equivMapDomain finSumFinEquiv) := by
      have hw : w = (w.equivMapDomain finSumFinEquiv).mapDomain finSumFinEquiv.symm := by
        ext s; simp [Finsupp.equivMapDomain_apply]
      conv_lhs => rw [hw]
      exact MvPolynomial.coeff_rename_mapDomain _ finSumFinEquiv.symm.injective _ _
    rw [hrhs, coeff_truncVars, toPowerSeries_monomial, coeff_monomSeries,
      monomProfile_mapDomain_sum]
  conv_lhs => rw [eq_sum_coeffM_smul_monomial f, map_sum, map_sum]
  conv_rhs => rw [eq_sum_coeffM_smul_monomial f, map_sum, map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by simp only [map_smul, hbasis α]

variable (R) in
/-- The deconcatenation comultiplication algebra homomorphism
$\Delta : \mathrm{QSym}(R) \to \mathrm{QSym}(R) \otimes_R \mathrm{QSym}(R)$. -/
noncomputable def comulAlgHom :
    QuasisymmetricFunction R →ₐ[R] QuasisymmetricFunction R ⊗[R] QuasisymmetricFunction R where
  toFun := comulLin R
  map_zero' := map_zero (comulLin R)
  map_add' := map_add (comulLin R)
  map_one' := ext_splitTrunc fun d e ↦ by
    rw [splitTrunc_comulLin, map_one, map_one, map_one]
  map_mul' f g := ext_splitTrunc fun d e ↦ by
    rw [splitTrunc_comulLin, map_mul, map_mul, map_mul, splitTrunc_comulLin, splitTrunc_comulLin]
  commutes' r := ext_splitTrunc fun d e ↦ by
    rw [splitTrunc_comulLin, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]

/-- Evaluation of `QuasisymmetricFunction.comulAlgHom` on a monomial basis element
`monomial α`. -/
theorem comulAlgHom_monomial (α : List ℕ+) :
    comulAlgHom R (monomial α) =
      ∑ i ∈ Finset.range (α.length + 1),
        (monomial (α.take i) : QuasisymmetricFunction R) ⊗ₜ[R] monomial (α.drop i) :=
  comulLin_monomial α

/-- The canonical deconcatenation `R`-bialgebra structure on `QuasisymmetricFunction R` over any
commutative semiring `R`. -/
noncomputable instance instBialgebra : Bialgebra R (QuasisymmetricFunction R) :=
  .ofAlgHom (comulAlgHom R) (counitAlgHom R)
    (by
      classical
      refine AlgHom.toLinearMap_injective <| (basisM R).ext fun α ↦ ?_
      rw [basisM_apply]
      simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        Algebra.TensorProduct.assoc_tmul, comulAlgHom_monomial, map_sum,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.sum_tmul,
        TensorProduct.tmul_sum]
      let φ (i j : ℕ) :
          QuasisymmetricFunction R ⊗[R]
            (QuasisymmetricFunction R ⊗[R] QuasisymmetricFunction R) :=
        (monomial (α.take i) : QuasisymmetricFunction R) ⊗ₜ[R]
          ((monomial ((α.drop i).take (j - i)) : QuasisymmetricFunction R) ⊗ₜ[R]
            monomial (α.drop j))
      have hLHS :
          (∑ i ∈ Finset.range (α.length + 1),
            ∑ a ∈ Finset.range ((α.take i).length + 1),
              (monomial ((α.take i).take a) : QuasisymmetricFunction R) ⊗ₜ[R]
                ((monomial ((α.take i).drop a) : QuasisymmetricFunction R) ⊗ₜ[R]
                  monomial (α.drop i))) =
          ∑ p ∈ (Finset.range (α.length + 1)).sigma (fun i ↦ Finset.range (i + 1)),
            φ p.2 p.1 := by
        trans ∑ i ∈ Finset.range (α.length + 1), ∑ a ∈ Finset.range (i + 1), φ a i
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_le : i ≤ α.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [List.length_take, Nat.min_eq_left hi_le]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have ha_le : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          have h1 : (α.take i).take a = α.take a := List.take_take.trans (by simp [ha_le])
          have h2 : (α.take i).drop a = (α.drop a).take (i - a) := List.drop_take
          rw [h1, h2]
        · exact Finset.sum_sigma' (Finset.range (α.length + 1)) (fun i ↦ Finset.range (i + 1))
            (fun i a ↦ φ a i)
      have hRHS :
          (∑ i ∈ Finset.range (α.length + 1),
            ∑ b ∈ Finset.range ((α.drop i).length + 1),
              (monomial (α.take i) : QuasisymmetricFunction R) ⊗ₜ[R]
                ((monomial ((α.drop i).take b) : QuasisymmetricFunction R) ⊗ₜ[R]
                  monomial ((α.drop i).drop b))) =
          ∑ q ∈ (Finset.range (α.length + 1)).sigma
            (fun i ↦ Finset.range (α.length + 1 - i)), φ q.1 (q.1 + q.2) := by
        trans ∑ i ∈ Finset.range (α.length + 1),
            ∑ b ∈ Finset.range (α.length + 1 - i), φ i (i + b)
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_le : i ≤ α.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [List.length_drop, show α.length - i + 1 = α.length + 1 - i by omega]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [φ, Nat.add_sub_cancel_left, List.drop_drop]
        · exact Finset.sum_sigma' (Finset.range (α.length + 1))
            (fun i ↦ Finset.range (α.length + 1 - i)) (fun i b ↦ φ i (i + b))
      rw [hLHS, hRHS]
      refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1 - p.2⟩) (fun q ↦ ⟨q.1 + q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨i, a⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
        omega
      · rintro ⟨i, b⟩ hq
        simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢
        omega
      · rintro ⟨i, a⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)
      · rintro ⟨i, b⟩ _
        simp only [Nat.add_sub_cancel_left]
      · rintro ⟨i, a⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        dsimp only
        rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp hp.2)])
    (by
      refine AlgHom.toLinearMap_injective <| (basisM R).ext fun α ↦ ?_
      rw [basisM_apply]
      simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, comulAlgHom_monomial, map_sum,
        Algebra.TensorProduct.map_tmul, counitAlgHom_monomial, AlgHom.id_apply]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i hi hne
        have htake : α.take i ≠ [] := by
          have hi_le : i ≤ α.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          intro h0
          have hc := congrArg List.length h0
          rw [List.length_take, Nat.min_eq_left hi_le, List.length_nil] at hc
          exact hne hc
        simp [htake]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0)
    (by
      refine AlgHom.toLinearMap_injective <| (basisM R).ext fun α ↦ ?_
      rw [basisM_apply]
      simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, comulAlgHom_monomial, map_sum,
        Algebra.TensorProduct.map_tmul, counitAlgHom_monomial, AlgHom.id_apply]
      rw [Finset.sum_eq_single α.length]
      · simp
      · intro i hi hne
        have hdrop : α.drop i ≠ [] := by
          have hi_le : i ≤ α.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          intro h0
          have hc := congrArg List.length h0
          rw [List.length_drop, List.length_nil] at hc
          exact hne (by omega)
        simp [hdrop]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h0)

/-- The coalgebra counit on a monomial quasisymmetric function `monomial α` is `1` if `α = []`
and `0` otherwise. -/
@[simp] theorem counit_monomial (α : List ℕ+) :
    Coalgebra.counit (R := R) (monomial α : QuasisymmetricFunction R) = if α = [] then 1 else 0 :=
  counitAlgHom_monomial α

/-- The coalgebra comultiplication on a monomial quasisymmetric function `monomial α` is the
deconcatenation sum
$\sum_{i=0}^{\ell(\alpha)} M_{\alpha[0..i)} \otimes M_{\alpha[i..\ell(\alpha))}$. -/
@[simp] theorem comul_monomial (α : List ℕ+) :
    Coalgebra.comul (R := R) (monomial α : QuasisymmetricFunction R) =
      ∑ i ∈ Finset.range (α.length + 1),
        (monomial (α.take i) : QuasisymmetricFunction R) ⊗ₜ[R] monomial (α.drop i) :=
  comulAlgHom_monomial α

/-- Split-alphabet truncation of `Coalgebra.comul f` agrees with `(d + e)`-variable truncation
after reindexing `Fin d ⊕ Fin e` via `finSumFinEquiv.symm`. -/
theorem splitTrunc_comul (d e : ℕ) (f : QuasisymmetricFunction R) :
    splitTrunc d e (Coalgebra.comul (R := R) f) =
      MvPolynomial.rename finSumFinEquiv.symm (truncVars (d + e) f) :=
  splitTrunc_comulLin d e f

end BialgebraStructure

section HopfAndIterated

section ConnectedGraded

variable {R : Type*} [CommRing R]

/-- `QuasisymmetricFunction R` graded by weight `grade R` is a connected $\mathbb{N}$-graded
`R`-bialgebra over any commutative ring `R`. -/
instance instIsConnectedGraded : Bialgebra.IsConnectedGraded R (grade R) where
  grade_zero_le_range := by
    intro f hf
    rw [eq_sum_compsOfWeight_of_mem_grade hf, NSym.compsOfWeight_zero, Finset.sum_singleton,
      monomial_nil, ← Algebra.algebraMap_eq_smul_one]
    exact ⟨coeffM [] f, rfl⟩
  counit_eq_zero_of_mem_pos := by
    intro n hn f hf
    rw [eq_sum_compsOfWeight_of_mem_grade hf, map_sum]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    rw [map_smul, counit_monomial, ite_eq_right (fun heq ↦ by
      have hw := NSym.mem_compsOfWeight_iff.mp hα
      subst heq; simp at hw; omega), smul_zero]
  comul_mem_antidiagonal := by
    intro n f hf
    rw [eq_sum_compsOfWeight_of_mem_grade hf, map_sum]
    refine sum_mem fun α hα ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [comul_monomial]
    refine sum_mem fun i _ ↦ ?_
    have hweight : NSym.compWeight (α.take i) + NSym.compWeight (α.drop i) = n := by
      rw [← NSym.compWeight_append, List.take_append_drop, NSym.mem_compsOfWeight_iff.mp hα]
    have hle := Finset.single_le_sum (f := fun ij : ℕ × ℕ ↦ LinearMap.range
      (_root_.TensorProduct.map (grade R ij.1).subtype (grade R ij.2).subtype))
      (fun _ _ ↦ zero_le)
      ((Finset.mem_antidiagonal (a := (NSym.compWeight (α.take i), NSym.compWeight (α.drop i)))).mpr
        hweight)
    exact IsConcreteLE.le_iff.mp hle
      ⟨⟨monomial (α.take i), monomial_mem_grade rfl⟩ ⊗ₜ[R]
        ⟨monomial (α.drop i), monomial_mem_grade rfl⟩, rfl⟩

/-- The canonical `R`-Hopf algebra structure on `QuasisymmetricFunction R` over any commutative
ring `R`, obtained from its connected $\mathbb{N}$-graded bialgebra structure. -/
noncomputable instance instHopfAlgebra : HopfAlgebra R (QuasisymmetricFunction R) :=
  Bialgebra.hopfAlgebraOfConnectedGraded (grade R)

end ConnectedGraded

section IteratedComul

variable {R : Type*} [CommSemiring R]

/-- The finite set of `k`-tuples of compositions concatenating to `α`, i.e., tuples
$u : \mathrm{Fin}\,k \to \mathrm{List}\,\mathbb{N}_+$ with `flatten (ofFn u) = α`. -/
@[expose] def compSplits : (k : ℕ) → List ℕ+ → Finset (Fin k → List ℕ+)
  | 0, [] => {Fin.elim0}
  | 0, _ :: _ => ∅
  | k + 1, α => (Finset.range (α.length + 1)).biUnion fun i ↦
      (compSplits k (α.drop i)).image fun v : Fin k → List ℕ+ ↦
        @Fin.cons k (fun _ ↦ List ℕ+) (α.take i) v

private lemma flatten_ofFn_fin_cons {k : ℕ} (a : List ℕ+) (v : Fin k → List ℕ+) :
    (List.ofFn (Fin.cons a v)).flatten = a ++ (List.ofFn v).flatten := by
  rw [List.ofFn_succ, Fin.cons_zero]
  change (a :: List.ofFn fun i : Fin k ↦ v i).flatten = _
  rw [List.flatten_cons]

/-- Membership in `QuasisymmetricFunction.compSplits k α` characterizes `k`-fold
deconcatenations `(List.ofFn u).flatten = α`. -/
@[simp] theorem mem_compSplits_iff :
    ∀ {k : ℕ} {α : List ℕ+} {u : Fin k → List ℕ+},
      u ∈ compSplits k α ↔ (List.ofFn u).flatten = α
  | 0, [], u => by simp [compSplits, Subsingleton.elim u Fin.elim0]
  | 0, a :: β, u => by simp [compSplits]
  | k + 1, α, u => by
    rw [compSplits, Finset.mem_biUnion]
    constructor
    · rintro ⟨i, hi, hu⟩
      rw [Finset.mem_image] at hu
      rcases hu with ⟨v, hv, rfl⟩
      rw [flatten_ofFn_fin_cons, (mem_compSplits_iff).mp hv, List.take_append_drop]
    · intro hflat
      have hsub : u 0 ++ (List.ofFn (Fin.tail u)).flatten = α := by
        rw [← flatten_ofFn_fin_cons, Fin.cons_self_tail, hflat]
      have hlen : (u 0).length < α.length + 1 := by
        rw [← hsub, List.length_append]; omega
      refine ⟨(u 0).length, Finset.mem_range.mpr hlen, Finset.mem_image.mpr ?_⟩
      have htake : α.take (u 0).length = u 0 := by rw [← hsub, List.take_left]
      have hdrop : α.drop (u 0).length = (List.ofFn (Fin.tail u)).flatten := by
        rw [← hsub, List.drop_left]
      refine ⟨Fin.tail u, (mem_compSplits_iff).mpr hdrop.symm, ?_⟩
      rw [htake, Fin.cons_self_tail]

/-- Explicit deconcatenation formula for the `k`-fold iterated comultiplication of `monomial α`.
-/
theorem iteratedComul_monomial (k : ℕ) (α : List ℕ+) :
    Coalgebra.iteratedComul R (QuasisymmetricFunction R) k (monomial α) =
      ∑ u ∈ compSplits k α, PiTensorProduct.tprod R fun i ↦ (monomial (u i) :
        QuasisymmetricFunction R) := by
  induction k generalizing α with
  | zero =>
    rw [Coalgebra.iteratedComul_zero, LinearMap.comp_apply, counit_monomial]
    cases α with
    | nil =>
      rw [ite_eq_left rfl, LinearEquiv.coe_coe, TensorPower.algebraMap₀_one, TensorPower.gOne_def,
        compSplits, Finset.sum_singleton]
      exact congrArg (PiTensorProduct.tprod R) (funext fun i ↦ Fin.elim0 i)
    | cons a β =>
      rw [ite_eq_right (List.cons_ne_nil a β), map_zero, compSplits, Finset.sum_empty]
  | succ k ih =>
    rw [Coalgebra.iteratedComul_succ, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, comul_monomial, map_sum, map_sum, map_sum, compSplits]
    have hbiUnion :
        (∑ x ∈ Finset.range (α.length + 1),
          ∑ u ∈ (compSplits k (α.drop x)).image
              (fun v : Fin k → List ℕ+ ↦ @Fin.cons k (fun _ ↦ List ℕ+) (α.take x) v),
            PiTensorProduct.tprod R fun i ↦ (monomial (u i) : QuasisymmetricFunction R)) =
        ∑ x ∈ Finset.range (α.length + 1),
          ∑ v ∈ compSplits k (α.drop x),
            PiTensorProduct.tprod R fun i ↦
              (monomial (@Fin.cons k (fun _ ↦ List ℕ+) (α.take x) v i) :
                QuasisymmetricFunction R) := by
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_image ?_
      intro v₁ _ v₂ _ hEq
      funext i
      simpa only [Fin.cons_succ] using congrFun hEq i.succ
    have hdisj :
        Set.PairwiseDisjoint ↑(Finset.range (α.length + 1)) fun x ↦
          (compSplits k (α.drop x)).image
            (fun v : Fin k → List ℕ+ ↦ @Fin.cons k (fun _ ↦ List ℕ+) (α.take x) v) := by
      intro x hx y hy hxy
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro u hu₁ hu₂
      rw [Finset.mem_image] at hu₁ hu₂
      rcases hu₁ with ⟨v₁, _, rfl⟩
      rcases hu₂ with ⟨v₂, _, hEq⟩
      have hxle : x ≤ α.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have hyle : y ≤ α.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
      have h0 : α.take x = α.take y := (congrFun hEq 0).symm
      have hc := congrArg List.length h0
      rw [List.length_take, List.length_take, Nat.min_eq_left hxle, Nat.min_eq_left hyle] at hc
      exact hxy hc
    rw [Finset.sum_biUnion hdisj, hbiUnion]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [_root_.TensorProduct.map_tmul, ih (α.drop x), _root_.TensorProduct.tmul_sum, map_sum,
      map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [LinearEquiv.coe_coe]
    rw [← TensorPower.gMul_def, TauCeti.TensorPower.oneEquiv_symm_apply,
      TensorPower.tprod_mul_tprod, TensorPower.cast_tprod]
    refine congrArg (PiTensorProduct.tprod R) (funext fun i ↦ ?_)
    refine Fin.cases rfl (fun j ↦ ?_) i
    dsimp only [Function.comp_def]
    have hj : Fin.cast (Nat.add_comm 1 k).symm j.succ = Fin.natAdd 1 j := by
      ext; simp; omega
    rw [hj, Fin.append_right, Fin.cons_succ]

/-- The fundamental character-projection convolution functional
$\varphi_\alpha := \prod_{i=1}^{\ell(\alpha)} (\varepsilon_P \circ \pi_{\alpha_i})$ is dual to
the monomial basis $\{M_\gamma\}$: $\varphi_\alpha(M_\gamma) = \delta_{\alpha,\gamma}$. -/
theorem evalFirstOne_convProd_monomial (α γ : List ℕ+) :
    (List.ofFn fun i : Fin α.length ↦
      WithConv.toConv ((Algebra.linearMap R R ∘ₗ (evalFirstOne (R := R)).toLinearMap) ∘ₗ
        GradedAlgebra.proj (grade R) (α.get i : ℕ))).prod (monomial γ) =
      if α = γ then 1 else 0 := by
  classical
  let f : Fin α.length → QuasisymmetricFunction R →ₗ[R] R :=
    fun i ↦ (Algebra.linearMap R R ∘ₗ (evalFirstOne (R := R)).toLinearMap) ∘ₗ
      GradedAlgebra.proj (grade R) (α.get i : ℕ)
  have hconv : (List.ofFn fun i ↦ WithConv.toConv (f i)).prod (monomial γ) =
      Algebra.iteratedMul R R α.length
        (PiTensorProduct.map f (Coalgebra.iteratedComul R _ α.length (monomial γ))) :=
    (Coalgebra.iteratedMul_piTensorProduct_map_iteratedComul α.length f (monomial γ)).symm
  rw [hconv, iteratedComul_monomial, map_sum, map_sum]
  have hterm : ∀ u : Fin α.length → List ℕ+,
      Algebra.iteratedMul R R α.length
          (PiTensorProduct.map f (PiTensorProduct.tprod R fun i ↦ monomial (u i))) =
        (List.ofFn fun i ↦ if u i = [α.get i] then (1 : R) else 0).prod := by
    intro u
    rw [PiTensorProduct.map_tprod, Algebra.iteratedMul_tprod]
    congr 1
    refine congrArg List.ofFn (funext fun i ↦ ?_)
    dsimp only [f, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.linearMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    by_cases hwt : NSym.compWeight (u i) = (α.get i : ℕ)
    · rw [GradedAlgebra.proj_of_mem (monomial_mem_grade hwt), evalFirstOne_monomial]
      by_cases hlen : (u i).length ≤ 1
      · rw [ite_eq_left hlen]
        have heq : u i = [α.get i] := by
          rcases hlist : u i with _ | ⟨b, t⟩
          · rw [hlist, NSym.compWeight_nil] at hwt
            exact absurd hwt.symm (α.get i).ne_zero
          · rcases htail : t with _ | ⟨c, s⟩
            · rw [hlist, htail, NSym.compWeight_singleton] at hwt
              exact congrArg ([·]) (PNat.eq hwt)
            · rw [hlist, htail] at hlen; simp at hlen
        rw [ite_eq_left heq]
      · rw [ite_eq_right hlen, ite_eq_right (fun h ↦ hlen (by rw [h]; simp))]
    · rw [GradedAlgebra.proj_eq_zero_of_ne (monomial_mem_grade rfl) hwt, map_zero,
        ite_eq_right (fun h ↦ hwt (by rw [h, NSym.compWeight_singleton]))]
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u]
  by_cases hEq : α = γ
  · subst hEq
    let u₀ : Fin α.length → List ℕ+ := fun i ↦ [α.get i]
    have hu₀_mem : u₀ ∈ compSplits α.length α := by
      rw [mem_compSplits_iff]
      clear f hconv hterm
      induction α with
      | nil => simp [u₀]
      | cons a β ih =>
        have hcons : (fun i : Fin (a :: β).length ↦ [(a :: β).get i]) =
            Fin.cons [a] (fun j : Fin β.length ↦ [β.get j]) :=
          funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        simp only [u₀, hcons, flatten_ofFn_fin_cons, ih, List.singleton_append]
    rw [Finset.sum_eq_single u₀]
    · rw [ite_eq_left rfl]
      have hl : (List.ofFn fun i : Fin α.length ↦
          if u₀ i = [α.get i] then (1 : R) else 0) = List.replicate α.length (1 : R) := by
        refine List.ext_get (by simp) fun n hn1 hn2 ↦ ?_
        simp [u₀]
      rw [hl, List.prod_replicate, one_pow]
    · intro u _ hne
      have hex : ∃ i : Fin α.length, u i ≠ u₀ i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      have h0 : (0 : R) ∈ List.ofFn fun j : Fin α.length ↦
          if u j = [α.get j] then (1 : R) else 0 :=
        List.mem_ofFn.mpr ⟨i, ite_eq_right hi⟩
      exact List.prod_eq_zero h0
    · intro hnot; exact absurd hu₀_mem hnot
  · rw [ite_eq_right hEq]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hex : ∃ i : Fin α.length, u i ≠ [α.get i] := by
      by_contra hall; push Not at hall
      have hu' : u = fun i ↦ [α.get i] := funext hall
      have hflat := (mem_compSplits_iff.mp hu).symm
      rw [hu'] at hflat
      have hα_flat : (List.ofFn fun i : Fin α.length ↦ [α.get i]).flatten = α := by
        clear f hconv hterm hu hu' hflat hEq
        induction α with
        | nil => simp
        | cons a β ih =>
          have hcons : (fun i : Fin (a :: β).length ↦ [(a :: β).get i]) =
              Fin.cons [a] (fun j : Fin β.length ↦ [β.get j]) :=
            funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
          simp only [hcons, flatten_ofFn_fin_cons, ih, List.singleton_append]
      exact hEq (hflat.trans hα_flat).symm
    obtain ⟨i, hi⟩ := hex
    exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, ite_eq_right hi⟩)

end IteratedComul

end HopfAndIterated

section BaseChange

section MapRingHom

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Functoriality of `QuasisymmetricFunction` under a ring homomorphism `φ : R →+* S`, acting
coefficientwise via `MvPowerSeries.map φ`. -/
@[expose] noncomputable def mapRingHom (φ : R →+* S) :
    QuasisymmetricFunction R →+* QuasisymmetricFunction S where
  toFun f :=
    ⟨MvPowerSeries.map φ f.toPowerSeries,
      ⟨f.isBoundedDegree.choose, fun d hd ↦ by
        rw [MvPowerSeries.coeff_map, f.isBoundedDegree.choose_spec d hd, map_zero]⟩,
      fun d₁ d₂ hprof ↦ by
        rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map, f.isQuasisymmetric d₁ d₂ hprof]⟩
  map_one' := QuasisymmetricFunction.ext (map_one (MvPowerSeries.map (σ := ℕ+) φ))
  map_mul' f g := QuasisymmetricFunction.ext (map_mul (MvPowerSeries.map (σ := ℕ+) φ) _ _)
  map_zero' := QuasisymmetricFunction.ext (map_zero (MvPowerSeries.map (σ := ℕ+) φ))
  map_add' f g := QuasisymmetricFunction.ext (map_add (MvPowerSeries.map (σ := ℕ+) φ) _ _)

@[simp] theorem toPowerSeries_mapRingHom (φ : R →+* S) (f : QuasisymmetricFunction R) :
    (mapRingHom φ f).toPowerSeries = MvPowerSeries.map φ f.toPowerSeries := rfl

@[simp] theorem coeffM_mapRingHom (φ : R →+* S) (α : List ℕ+) (f : QuasisymmetricFunction R) :
    coeffM α (mapRingHom φ f) = φ (coeffM α f) :=
  MvPowerSeries.coeff_map φ (stdMonom α) f.toPowerSeries

@[simp] theorem mapRingHom_monomial (φ : R →+* S) (α : List ℕ+) :
    mapRingHom φ (monomial α) = monomial α := by
  refine ext_coeffM fun β ↦ ?_
  rw [coeffM_mapRingHom, coeffM_monomial, coeffM_monomial]
  split_ifs <;> simp

end MapRingHom

section ScalarExtension

variable (R : Type*) (A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]

private lemma mapRingHom_algebraMap (r : R) :
    mapRingHom (algebraMap R A) (algebraMap R (QuasisymmetricFunction R) r) =
      algebraMap A (QuasisymmetricFunction A) (algebraMap R A r) :=
  QuasisymmetricFunction.ext (MvPowerSeries.map_C (algebraMap R A) r)

private noncomputable def baseChangeBil :
    A →+ QuasisymmetricFunction R →+ QuasisymmetricFunction A where
  toFun a :=
    { toFun f := a • mapRingHom (algebraMap R A) f
      map_zero' := by rw [map_zero, smul_zero]
      map_add' f g := by rw [map_add, smul_add] }
  map_zero' := AddMonoidHom.ext fun f ↦ by simp
  map_add' a₁ a₂ := AddMonoidHom.ext fun f ↦ by simp [add_smul]

private noncomputable def baseChangeAdd :
    A ⊗[R] QuasisymmetricFunction R →+ QuasisymmetricFunction A :=
  _root_.TensorProduct.liftAddHom (baseChangeBil R A) fun r a f ↦ by
    dsimp only [baseChangeBil, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Algebra.smul_def (R := R) r a, mul_comm (algebraMap R A r) a, mul_smul,
      Algebra.smul_def (R := R) r f, map_mul, mapRingHom_algebraMap, ← Algebra.smul_def]

private lemma baseChangeAdd_tmul (a : A) (f : QuasisymmetricFunction R) :
    baseChangeAdd R A (a ⊗ₜ[R] f) = a • mapRingHom (algebraMap R A) f :=
  _root_.TensorProduct.liftAddHom_tmul _ _ a f

private noncomputable def baseChangeFwd :
    A ⊗[R] QuasisymmetricFunction R →ₐ[A] QuasisymmetricFunction A where
  toFun := baseChangeAdd R A
  map_zero' := map_zero (baseChangeAdd R A)
  map_add' := map_add (baseChangeAdd R A)
  map_one' := by
    change baseChangeAdd R A ((1 : A) ⊗ₜ[R] 1) = 1
    rw [baseChangeAdd_tmul, map_one, one_smul]
  map_mul' x y := by
    induction x using _root_.TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ => simp [add_mul, map_add, hx₁, hx₂]
    | tmul a₁ f₁ =>
      induction y using _root_.TensorProduct.inductionOn with
      | add y₁ y₂ hy₁ hy₂ => simp [mul_add, map_add, hy₁, hy₂]
      | tmul a₂ f₂ =>
        change baseChangeAdd R A (a₁ ⊗ₜ[R] f₁ * a₂ ⊗ₜ[R] f₂) =
          baseChangeAdd R A (a₁ ⊗ₜ[R] f₁) * baseChangeAdd R A (a₂ ⊗ₜ[R] f₂)
        rw [Algebra.TensorProduct.tmul_mul_tmul, baseChangeAdd_tmul, baseChangeAdd_tmul,
          baseChangeAdd_tmul, map_mul, smul_mul_smul_comm]
  commutes' a := by
    change baseChangeAdd R A (a ⊗ₜ[R] 1) = algebraMap A (QuasisymmetricFunction A) a
    rw [baseChangeAdd_tmul, map_one, Algebra.algebraMap_eq_smul_one]

private lemma baseChangeFwd_tmul (a : A) (f : QuasisymmetricFunction R) :
    baseChangeFwd R A (a ⊗ₜ[R] f) = a • mapRingHom (algebraMap R A) f :=
  baseChangeAdd_tmul R A a f

private lemma baseChangeFwd_one_tmul_monomial (α : List ℕ+) :
    baseChangeFwd R A ((1 : A) ⊗ₜ[R] (monomial α : QuasisymmetricFunction R)) = monomial α := by
  rw [baseChangeFwd_tmul, mapRingHom_monomial, one_smul]

private lemma ext_baseChange_linear {P : Type*} [AddCommMonoid P] [Module A P]
    {F G : A ⊗[R] QuasisymmetricFunction R →ₗ[A] P}
    (h : ∀ α : List ℕ+,
      F ((1 : A) ⊗ₜ[R] (monomial α : QuasisymmetricFunction R)) =
        G ((1 : A) ⊗ₜ[R] (monomial α : QuasisymmetricFunction R))) :
    F = G := by
  ext z
  induction z using _root_.TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul a f =>
    have ha : a ⊗ₜ[R] f = a • ((1 : A) ⊗ₜ[R] f) := by
      rw [_root_.TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ha, map_smul, map_smul]
    congr 1
    rw [eq_sum_coeffM_smul_monomial f, _root_.TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hscal : (1 : A) ⊗ₜ[R] (coeffM α f • (monomial α : QuasisymmetricFunction R)) =
        algebraMap R A (coeffM α f) • ((1 : A) ⊗ₜ[R] (monomial α : QuasisymmetricFunction R)) := by
      rw [← _root_.TensorProduct.smul_tmul, Algebra.smul_def (R := R) (coeffM α f) (1 : A),
        mul_one, _root_.TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hscal, map_smul, map_smul, h α]

private lemma baseChangeAlgEquiv_bijective :
    Function.Bijective (baseChangeFwd R A) := by
  let inv : QuasisymmetricFunction A →ₗ[A] A ⊗[R] QuasisymmetricFunction R :=
    (basisM A).constr A fun α ↦ (1 : A) ⊗ₜ[R] (monomial α : QuasisymmetricFunction R)
  have hinv_mon (α : List ℕ+) :
      inv (monomial α) = (1 : A) ⊗ₜ[R] (monomial α : QuasisymmetricFunction R) := by
    dsimp only [inv]
    rw [← basisM_apply (R := A) α, Module.Basis.constr_basis]
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun z ↦ ?_, fun g ↦ ?_⟩
  · induction z using _root_.TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a f =>
      rw [eq_sum_coeffM_smul_monomial f, _root_.TensorProduct.tmul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      have hscal : a ⊗ₜ[R] (coeffM α f • (monomial α : QuasisymmetricFunction R)) =
          (a * algebraMap R A (coeffM α f)) •
            ((1 : A) ⊗ₜ[R] (monomial α : QuasisymmetricFunction R)) := by
        rw [← _root_.TensorProduct.smul_tmul, Algebra.smul_def (R := R) (coeffM α f) a,
          mul_comm _ a, _root_.TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hscal, map_smul, map_smul, baseChangeFwd_one_tmul_monomial, hinv_mon α]
  · conv_rhs => rw [eq_sum_coeffM_smul_monomial g]
    conv_lhs => rw [eq_sum_coeffM_smul_monomial g, map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [map_smul, hinv_mon α, map_smul, baseChangeFwd_one_tmul_monomial]

/-- Canonical `A`-bialgebra equivalence $A \otimes_R \mathrm{QSym}(R) \simeq \mathrm{QSym}(A)$ for
any commutative `R`-algebra `A`. -/
noncomputable def baseChangeBialgEquiv :
    A ⊗[R] QuasisymmetricFunction R ≃ₐc[A] QuasisymmetricFunction A :=
  BialgEquiv.ofAlgEquiv
    (AlgEquiv.ofBijective (baseChangeFwd R A) (baseChangeAlgEquiv_bijective R A))
    (by
      refine AlgHom.toLinearMap_injective (ext_baseChange_linear R A fun α ↦ ?_)
      simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
        AlgEquiv.ofBijective_apply, baseChangeFwd_one_tmul_monomial,
        Bialgebra.counitAlgHom_apply, _root_.TensorProduct.counit_tmul,
        CommSemiring.counit_apply, counit_monomial]
      split_ifs <;> simp)
    (by
      refine AlgHom.toLinearMap_injective (ext_baseChange_linear R A fun α ↦ ?_)
      simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply,
        AlgEquiv.toAlgHom_apply, AlgEquiv.ofBijective_apply, baseChangeFwd_one_tmul_monomial,
        comul_monomial, TauCeti.Coalgebra.baseChange_comul_tmul, _root_.TensorProduct.tmul_sum,
        map_sum, _root_.TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
        Algebra.TensorProduct.map_tmul])

variable {R A}

/-- Action of `QuasisymmetricFunction.baseChangeBialgEquiv` on pure tensors `a ⊗ₜ[R] f`. -/
@[simp] theorem baseChangeBialgEquiv_tmul (a : A) (f : QuasisymmetricFunction R) :
    baseChangeBialgEquiv R A (a ⊗ₜ[R] f) = a • mapRingHom (algebraMap R A) f :=
  baseChangeFwd_tmul R A a f

/-- Action of `(QuasisymmetricFunction.baseChangeBialgEquiv R A).symm` on `monomial α`. -/
@[simp] theorem baseChangeBialgEquiv_symm_monomial (α : List ℕ+) :
    (baseChangeBialgEquiv R A).symm (monomial α) =
      (1 : A) ⊗ₜ[R] (monomial α : QuasisymmetricFunction R) := by
  apply EquivLike.injective (baseChangeBialgEquiv R A)
  rw [BialgEquiv.apply_symm_apply, baseChangeBialgEquiv_tmul, mapRingHom_monomial, one_smul]

/-- Compatibility of `QuasisymmetricFunction.evalFirstOne` with `baseChangeBialgEquiv`:
applying `evalFirstOne` over `A` after `baseChangeBialgEquiv` agrees with `id_A ⊗ evalFirstOne`.
-/
theorem evalFirstOne_baseChangeBialgEquiv (z : A ⊗[R] QuasisymmetricFunction R) :
    evalFirstOne (baseChangeBialgEquiv R A z) =
      (_root_.TensorProduct.rid R A).toLinearMap (evalFirstOne.toLinearMap.lTensor A z) := by
  induction z using _root_.TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a f =>
    rw [baseChangeBialgEquiv_tmul, map_smul, LinearMap.lTensor_tmul,
      AlgHom.toLinearMap_apply, LinearEquiv.coe_coe, _root_.TensorProduct.rid_tmul,
      smul_eq_mul, Algebra.smul_def, mul_comm (algebraMap R A (evalFirstOne f)) a]
    refine congrArg (a * ·) ?_
    rw [eq_sum_coeffM_smul_monomial f, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Algebra.smul_def (R := R) (coeffM α f) (monomial α), map_mul, mapRingHom_algebraMap,
      map_mul, mapRingHom_monomial, evalFirstOne_monomial, AlgHom.commutes,
      map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, evalFirstOne_monomial]
    split_ifs <;> simp

/-- Inverse form of `evalFirstOne_baseChangeBialgEquiv` for `g : QuasisymmetricFunction A`. -/
theorem evalFirstOne_baseChangeBialgEquiv_symm (g : QuasisymmetricFunction A) :
    (_root_.TensorProduct.rid R A).toLinearMap
        (evalFirstOne.toLinearMap.lTensor A ((baseChangeBialgEquiv R A).symm g)) =
      evalFirstOne g := by
  simpa using (evalFirstOne_baseChangeBialgEquiv ((baseChangeBialgEquiv R A).symm g)).symm

end ScalarExtension

end BaseChange

end PaperLib.QuasisymmetricFunction
