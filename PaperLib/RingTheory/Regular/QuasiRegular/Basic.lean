/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Filtration.NormalFlatness
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Regular.RegularSequence

import TauCeti.RingTheory.Ideal.Cotangent.Basic
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Quasi-Regular Sequences, Associated Graded Presentations, and Normal Flatness

For a finite sequence $r = (r_1, \dots, r_n)$ in a commutative ring $R$ generating
$I = (r_1, \dots, r_n)$ and an $R$-module $M$, this module defines weak quasi-regularity and
quasi-regularity (`RingTheory.Sequence.IsWeaklyQuasiRegular`, `RingTheory.Sequence.IsQuasiRegular`),
constructs the canonical $(R / I)$-algebra presentation `Ideal.AssociatedGraded.mvPolynomialEval`
of $\mathrm{gr}_I(R)$, and establishes the zero-relation criterion, associated graded polynomial
isomorphism, conormal freeness, and Hironaka normal flatness along $I$.

## Main declarations

- `RingTheory.Sequence.evalMonomial`, `RingTheory.Sequence.IsWeaklyQuasiRegular`,
  `RingTheory.Sequence.IsQuasiRegular`, `RingTheory.Sequence.isWeaklyQuasiRegular_iff_eq_zero`
- `Ideal.AssociatedGraded.mvPolynomialEval`, `Ideal.AssociatedGraded.mvPolynomialEval_surjective`,
  `RingTheory.Sequence.isWeaklyQuasiRegular_ring_iff_bijective_mvPolynomialEval`,
  `RingTheory.Sequence.IsWeaklyQuasiRegular.associatedGradedAlgEquiv`,
  `RingTheory.Sequence.IsWeaklyQuasiRegular.gradedPieceBasis`,
  `RingTheory.Sequence.IsWeaklyQuasiRegular.cotangentBasis`,
  `RingTheory.Sequence.IsWeaklyQuasiRegular.isNormallyFlat`
-/

public section

open scoped Pointwise DirectSum TensorProduct

universe u v w

namespace RingTheory.Sequence

/-! ### Multi-index monomial evaluation and quasi-regular sequence definitions -/

section MonomialAndDefs

variable {R : Type u} [CommRing R]

/-- Evaluation $r^\alpha = \prod_{i=1}^n r_i^{\alpha_i}$ of a multi-index
$\alpha : \mathrm{Fin}\,n \to_0 \mathbb{N}$ along $r = (r_1, \dots, r_n)$ in $R$. -/
noncomputable def evalMonomial (rs : List R) (α : Fin rs.length →₀ ℕ) : R :=
  α.prod fun i k ↦ rs[i] ^ k

lemma evalMonomial_def (rs : List R) (α : Fin rs.length →₀ ℕ) :
    evalMonomial rs α = α.prod fun i k ↦ rs[i] ^ k := by rfl

lemma evalMonomial_eq_prod (rs : List R) (α : Fin rs.length →₀ ℕ) :
    evalMonomial rs α = ∏ i : Fin rs.length, rs[i] ^ α i := Finsupp.prod_pow α fun i ↦ rs[i]

@[simp, grind =] lemma evalMonomial_zero (rs : List R) : evalMonomial rs 0 = 1 :=
  Finsupp.prod_zero_index

@[simp, grind =] lemma evalMonomial_single (rs : List R) (i : Fin rs.length) (k : ℕ) :
    evalMonomial rs (Finsupp.single i k) = rs[i] ^ k := Finsupp.prod_single_index (pow_zero _)

@[simp, grind =] lemma evalMonomial_add (rs : List R) (α β : Fin rs.length →₀ ℕ) :
    evalMonomial rs (α + β) = evalMonomial rs α * evalMonomial rs β := by
  classical exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

lemma aeval_monomial_one_eq_evalMonomial (rs : List R) (α : Fin rs.length →₀ ℕ) :
    MvPolynomial.aeval (fun i : Fin rs.length ↦ rs[i]) (MvPolynomial.monomial α (1 : R)) =
      evalMonomial rs α := by
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, evalMonomial_def]

/-- For every multi-index $\alpha$, the monomial $r^\alpha$ belongs to $(r)^{|\alpha|}$. -/
theorem evalMonomial_mem_pow (rs : List R) (α : Fin rs.length →₀ ℕ) :
    evalMonomial rs α ∈ Ideal.ofList rs ^ α.degree := by
  induction α using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, evalMonomial_add, pow_add]; exact Ideal.mul_mem_mul hf hg
  | single i k =>
    rw [Finsupp.degree_single, evalMonomial_single]
    exact Ideal.pow_mem_pow (Ideal.subset_span (List.getElem_mem _)) k

/-- `Ideal.ofList rs ^ d` is spanned by degree-$d$ monomials `evalMonomial rs α`. -/
theorem ofList_pow_eq_span_evalMonomial (rs : List R) (d : ℕ) :
    Ideal.ofList rs ^ d =
      Ideal.span (Set.range fun α : {α : Fin rs.length →₀ ℕ // α.degree = d} ↦
        evalMonomial rs α.1) := by
  rw [Ideal.ofList_eq_span_range_getElem, Ideal.span, Submodule.span_pow, ← Set.image_univ,
    Finsupp.image_pow_eq_finsuppProd_image]
  congr 1; ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.subset_univ, and_true, Set.mem_range,
    Subtype.exists, evalMonomial_def, exists_prop]

/-- Finiteness of the subtype of multi-indices of total degree $d$ on `Fin n`. -/
noncomputable instance instFintypeDegreeEq (n d : ℕ) :
    Fintype {α : Fin n →₀ ℕ // α.degree = d} :=
  (Finsupp.finite_of_degree_eq d).fintype

/-- Decomposition of elements of `(Ideal.ofList rs ^ d) • N` as degree-$d$ monomial combinations
with coefficients in `N`. -/
theorem mem_ofList_pow_smul_iff_exists_sum {M : Type v} [AddCommGroup M] [Module R M]
    (rs : List R) (d : ℕ) (N : Submodule R M) (x : M) :
    x ∈ (Ideal.ofList rs ^ d) • N ↔
      ∃ b : {α : Fin rs.length →₀ ℕ // α.degree = d} → M,
        (∀ α, b α ∈ N) ∧ ∑ α, evalMonomial rs α.1 • b α = x := by
  rw [ofList_pow_eq_span_evalMonomial, ← N.span_eq, Submodule.span_smul_span, N.span_eq]
  constructor
  · intro hx
    refine Submodule.span_induction ?_ ⟨0, fun _ ↦ N.zero_mem, by simp⟩ ?_ ?_ hx
    · rintro _ ⟨_, ⟨α, rfl⟩, n, hn, rfl⟩; classical
      refine ⟨fun β ↦ if β = α then n else 0, fun β ↦ ?_, by simp⟩
      by_cases hβ : β = α; · simpa [hβ] using hn
      · simp [hβ]
    · rintro _ _ _ _ ⟨b₁, hb₁, rfl⟩ ⟨b₂, hb₂, rfl⟩
      exact ⟨b₁ + b₂, fun α ↦ N.add_mem (hb₁ α) (hb₂ α),
        by simp [Pi.add_apply, smul_add, Finset.sum_add_distrib]⟩
    · rintro c _ _ ⟨b, hb, rfl⟩
      exact ⟨fun α ↦ c • b α, fun α ↦ N.smul_mem c (hb α),
        (Finset.smul_sum.trans (Finset.sum_congr rfl fun α _ ↦
          (smul_comm (evalMonomial rs α.1) c (b α)).symm)).symm⟩
  · rintro ⟨b, hb, rfl⟩
    exact Submodule.sum_mem _ fun α _ ↦
      Submodule.subset_span ⟨evalMonomial rs α.1, ⟨α, rfl⟩, b α, hb α, rfl⟩

variable (M : Type v) [AddCommGroup M] [Module R M]

/-- A finite sequence $r = (r_1, \dots, r_n)$ in $R$ is *weakly $M$-quasi-regular* if for every
degree $d \in \mathbb{N}$ and every finitely supported degree-$d$ family
$m : (\mathrm{Fin}\,n \to_0 \mathbb{N}) \to_0 M$,
$\sum_\alpha r^\alpha \cdot m_\alpha \in I^{d+1} M$ implies $m_\alpha \in I M$ for all $\alpha$ of
degree $d$, where $I = (r_1, \dots, r_n)$. -/
def IsWeaklyQuasiRegular (rs : List R) : Prop :=
  ∀ (d : ℕ) (m : (Fin rs.length →₀ ℕ) →₀ M),
    (∀ α ∈ m.support, α.degree = d) →
    m.sum (fun α x ↦ evalMonomial rs α • x) ∈
      (Ideal.ofList rs ^ (d + 1)) • (⊤ : Submodule R M) →
    ∀ α : Fin rs.length →₀ ℕ, α.degree = d → m α ∈ Ideal.ofList rs • (⊤ : Submodule R M)

/-- A finite sequence $r$ in $R$ is *$M$-quasi-regular* if it is weakly $M$-quasi-regular and
$(r) M \ne M$. -/
def IsQuasiRegular (rs : List R) : Prop :=
  IsWeaklyQuasiRegular M rs ∧ (⊤ : Submodule R M) ≠ Ideal.ofList rs • ⊤

variable {M}

lemma isWeaklyQuasiRegular_def {rs : List R} :
    IsWeaklyQuasiRegular M rs ↔
      ∀ (d : ℕ) (m : (Fin rs.length →₀ ℕ) →₀ M),
        (∀ α ∈ m.support, α.degree = d) →
        m.sum (fun α x ↦ evalMonomial rs α • x) ∈
          (Ideal.ofList rs ^ (d + 1)) • (⊤ : Submodule R M) →
        ∀ α : Fin rs.length →₀ ℕ, α.degree = d →
          m α ∈ Ideal.ofList rs • (⊤ : Submodule R M) := by rfl

@[simp, grind =] lemma isQuasiRegular_iff {rs : List R} :
    IsQuasiRegular M rs ↔
      IsWeaklyQuasiRegular M rs ∧ (⊤ : Submodule R M) ≠ Ideal.ofList rs • ⊤ := by rfl

/-- Projection from `IsQuasiRegular` to `IsWeaklyQuasiRegular`. -/
theorem IsQuasiRegular.toIsWeaklyQuasiRegular {rs : List R} (h : IsQuasiRegular M rs) :
    IsWeaklyQuasiRegular M rs := h.1

/-- Properness $(r) M \ne M$ for an $M$-quasi-regular sequence $r$. -/
theorem IsQuasiRegular.top_ne_smul {rs : List R} (h : IsQuasiRegular M rs) :
    (⊤ : Submodule R M) ≠ Ideal.ofList rs • ⊤ := h.2

/-- Characterization of `IsWeaklyQuasiRegular` indexed directly over
`{α : Fin rs.length →₀ ℕ // α.degree = d}`. -/
theorem isWeaklyQuasiRegular_iff {rs : List R} :
    IsWeaklyQuasiRegular M rs ↔
      ∀ (d : ℕ) (m : {α : Fin rs.length →₀ ℕ // α.degree = d} → M),
        ∑ α, evalMonomial rs α.1 • m α ∈ (Ideal.ofList rs ^ (d + 1)) • (⊤ : Submodule R M) →
        ∀ α : {α : Fin rs.length →₀ ℕ // α.degree = d},
          m α ∈ Ideal.ofList rs • (⊤ : Submodule R M) := by
  classical
  refine ⟨fun h d m hsum α ↦ ?_, fun h d mf hsupp hsum α hα ↦ ?_⟩
  · let emb : {β : Fin rs.length →₀ ℕ // β.degree = d} ↪ (Fin rs.length →₀ ℕ) :=
      Function.Embedding.subtype _
    let mf : (Fin rs.length →₀ ℕ) →₀ M := (Finsupp.equivFunOnFinite.symm m).embDomain emb
    have hsupp : ∀ β ∈ mf.support, β.degree = d := fun β hβ ↦ by
      rw [Finsupp.support_embDomain, Finset.mem_map] at hβ; obtain ⟨γ, -, rfl⟩ := hβ; exact γ.2
    have hsum_eq : mf.sum (fun β x ↦ evalMonomial rs β • x) = ∑ γ, evalMonomial rs γ.1 • m γ := by
      rw [Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (fun _ ↦ smul_zero _)]; rfl
    have happ : mf α.1 = m α := by change mf (emb α) = m α; simp [mf]
    exact happ ▸ h d mf hsupp (hsum_eq ▸ hsum) α.1 α.2
  · let m : {β : Fin rs.length →₀ ℕ // β.degree = d} → M := fun β ↦ mf β.1
    let f_emb : {x // x ∈ mf.support} ↪ {β : Fin rs.length →₀ ℕ // β.degree = d} :=
      ⟨fun x ↦ ⟨x.1, hsupp x.1 x.2⟩, fun _ _ hxy ↦ Subtype.ext (Subtype.mk.inj hxy)⟩
    let s : Finset {β : Fin rs.length →₀ ℕ // β.degree = d} := mf.support.attach.map f_emb
    have hsub : ∑ β ∈ s, evalMonomial rs β.1 • m β = ∑ β, evalMonomial rs β.1 • m β :=
      Finset.sum_subset (Finset.subset_univ s) fun β _ hβs ↦ by
        have hβ0 : mf β.1 = 0 := by
          by_contra hne
          exact hβs (Finset.mem_map.mpr
            ⟨⟨β.1, Finsupp.mem_support_iff.mpr hne⟩, Finset.mem_attach _ _, rfl⟩)
        simp [m, hβ0]
    have hsum_eq : ∑ β, evalMonomial rs β.1 • m β = mf.sum (fun β x ↦ evalMonomial rs β • x) := by
      rw [Finsupp.sum, ← hsub, Finset.sum_map]
      exact Finset.sum_attach mf.support fun x ↦ evalMonomial rs x • mf x
    exact h d m (hsum_eq.symm ▸ hsum) ⟨α, hα⟩

variable (R M) in
/-- Every empty sequence is weakly $M$-quasi-regular. -/
@[simp] theorem IsWeaklyQuasiRegular.nil : IsWeaklyQuasiRegular M ([] : List R) := by
  rw [isWeaklyQuasiRegular_iff]
  rintro (_ | d) m hsum α
  · have hα0 : α = ⟨0, rfl⟩ := Subtype.ext ((Finsupp.degree_eq_zero_iff _).mp α.2)
    let _ : Unique {β : Fin ([] : List R).length →₀ ℕ // β.degree = 0} :=
      { default := ⟨0, rfl⟩, uniq := fun β ↦ Subtype.ext ((Finsupp.degree_eq_zero_iff _).mp β.2) }
    rw [Finset.univ_unique, Finset.sum_singleton] at hsum
    change evalMonomial ([] : List R) 0 • m ⟨0, rfl⟩ ∈
      (Ideal.ofList ([] : List R) ^ (0 + 1)) • (⊤ : Submodule R M) at hsum
    rw [evalMonomial_zero, one_smul, zero_add, pow_one] at hsum
    exact hα0 ▸ hsum
  · exact False.elim (Nat.succ_ne_zero d (α.2.symm.trans
      (Finsupp.degree_eq_sum α.1 |>.trans Finset.sum_empty)))

variable (R M) in
/-- The empty sequence is $M$-quasi-regular on any nontrivial module $M$. -/
theorem IsQuasiRegular.nil [Nontrivial M] : IsQuasiRegular M ([] : List R) :=
  ⟨IsWeaklyQuasiRegular.nil R M, (IsRegular.nil R M).top_ne_smul⟩

/-- Any module admitting a quasi-regular sequence is nontrivial. -/
theorem IsQuasiRegular.nontrivial {rs : List R} (h : IsQuasiRegular M rs) : Nontrivial M :=
  have : Nontrivial (M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M)) :=
    Submodule.Quotient.nontrivial_iff.mpr h.top_ne_smul.symm
  (Submodule.mkQ_surjective (Ideal.ofList rs • ⊤ : Submodule R M)).nontrivial

/-- Every finite sequence is weakly quasi-regular on a subsingleton module. -/
theorem IsWeaklyQuasiRegular.of_subsingleton [Subsingleton M] (rs : List R) :
    IsWeaklyQuasiRegular M rs :=
  isWeaklyQuasiRegular_iff.mpr fun _ m _ α ↦ Subsingleton.elim (m α) 0 ▸ Submodule.zero_mem _

section LinearEquivCongr

variable {M₂ : Type w} [AddCommGroup M₂] [Module R M₂]

private lemma linearEquiv_mem_smul_top_iff {N₁ : Type v} {N₂ : Type w}
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    (I : Ideal R) (f : N₁ ≃ₗ[R] N₂) (x : N₁) :
    f x ∈ I • (⊤ : Submodule R N₂) ↔ x ∈ I • (⊤ : Submodule R N₁) :=
  ⟨fun hfx ↦ by
    simpa [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range] using
      (Submodule.mem_map_of_mem hfx : f.symm (f x) ∈ Submodule.map f.symm.toLinearMap _),
   fun hx ↦ by
    simpa [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range] using
      (Submodule.mem_map_of_mem hx : f x ∈ Submodule.map f.toLinearMap _)⟩

/-- Invariance of `IsWeaklyQuasiRegular` across an $R$-linear equivalence $M \simeq_R M_2$. -/
theorem _root_.LinearEquiv.isWeaklyQuasiRegular_congr (e : M ≃ₗ[R] M₂) (rs : List R) :
    IsWeaklyQuasiRegular M rs ↔ IsWeaklyQuasiRegular M₂ rs := by
  simp only [isWeaklyQuasiRegular_iff]
  refine ⟨fun h d m₂ hsum α ↦ ?_, fun h d m₁ hsum α ↦ ?_⟩
  · rw [← e.apply_symm_apply (m₂ α), linearEquiv_mem_smul_top_iff _ e]
    refine h d (fun β ↦ e.symm (m₂ β)) ?_ α
    rw [← linearEquiv_mem_smul_top_iff _ e, map_sum]; simpa [e.apply_symm_apply] using hsum
  · rw [← linearEquiv_mem_smul_top_iff _ e]
    refine h d (fun β ↦ e (m₁ β)) ?_ α
    simpa [map_sum] using (linearEquiv_mem_smul_top_iff _ e _).mpr hsum

/-- Invariance of `IsQuasiRegular` across an $R$-linear equivalence $M \simeq_R M_2$. -/
theorem _root_.LinearEquiv.isQuasiRegular_congr (e : M ≃ₗ[R] M₂) (rs : List R) :
    IsQuasiRegular M rs ↔ IsQuasiRegular M₂ rs := by
  rw [isQuasiRegular_iff, isQuasiRegular_iff, e.isWeaklyQuasiRegular_congr rs]
  exact and_congr_right' (not_congr
    ⟨fun h ↦ (Ideal.smul_top_eq_top_of_surjective _ e.toLinearMap e.surjective h.symm).symm,
     fun h ↦ (Ideal.smul_top_eq_top_of_surjective _
       e.symm.toLinearMap e.symm.surjective h.symm).symm⟩)

end LinearEquivCongr

/-- **Exact zero-relation characterization of weak quasi-regularity**: $r$ is weakly
$M$-quasi-regular if and only if every homogeneous degree-$d$ combination
$\sum_{|\alpha| = d} r^\alpha \cdot m_\alpha = 0$ in $M$ has all coefficients in $(r) M$. -/
theorem isWeaklyQuasiRegular_iff_eq_zero {rs : List R} :
    IsWeaklyQuasiRegular M rs ↔
      ∀ (d : ℕ) (m : {α : Fin rs.length →₀ ℕ // α.degree = d} → M),
        ∑ α, evalMonomial rs α.1 • m α = 0 →
        ∀ α : {α : Fin rs.length →₀ ℕ // α.degree = d},
          m α ∈ Ideal.ofList rs • (⊤ : Submodule R M) := by
  rw [isWeaklyQuasiRegular_iff]
  refine ⟨fun h d m h0 α ↦ h d m (h0.symm ▸ Submodule.zero_mem _) α, fun h d m hmem α ↦ ?_⟩
  obtain ⟨b, hb, hb_eq⟩ := (mem_ofList_pow_smul_iff_exists_sum rs d _ _).mp
    (by rwa [← mul_smul, ← pow_succ] :
      ∑ β, evalMonomial rs β.1 • m β ∈ (Ideal.ofList rs ^ d) • (Ideal.ofList rs • ⊤))
  have hdiff : ∑ β, evalMonomial rs β.1 • (m β - b β) = 0 := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, hb_eq, sub_self]
  simpa only [sub_add_cancel] using add_mem (h d (fun β ↦ m β - b β) hdiff α) (hb α)

end MonomialAndDefs

end RingTheory.Sequence

/-! ### Associated graded polynomial presentation, conormal basis, and normal flatness -/

namespace Ideal

section GradedPieceModule

variable {R : Type u} [CommRing R] (I : Ideal R) (d : ℕ)

/-- Canonical `Module (R ⧸ I) (I.GradedPiece d)` structure on the degree-$d$ graded piece. -/
noncomputable instance instModuleQuotientGradedPiece : Module (R ⧸ I) (I.GradedPiece d) :=
  ((Module.isTorsionBySet_quotient_iff (Submodule.comap (I ^ d).subtype (I ^ (d + 1))) I).mpr
    fun x r hr ↦ by
      rw [Submodule.mem_comap, Submodule.coe_subtype, SetLike.val_smul, smul_eq_mul, pow_succ']
      exact Ideal.mul_mem_mul hr x.2).module

/-- The `R`-module structure on `I.GradedPiece d` factors through `R ⧸ I`. -/
instance instIsScalarTowerQuotientGradedPiece : IsScalarTower R (R ⧸ I) (I.GradedPiece d) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

@[simp] lemma quotient_mk_smul_gradedPiece (r : R) (y : I.GradedPiece d) :
    (Ideal.Quotient.mk I r : R ⧸ I) • y = r • y := rfl

end GradedPieceModule

namespace AssociatedGraded

section MvPolynomialEval

variable {R : Type u} [CommRing R]

/-- Canonical $(R / I)$-algebra homomorphism $(R / I)[X_1, \dots, X_n] \to \mathrm{gr}_I(R)$
sending $X_i$ to $[r_i]_1$. -/
noncomputable def mvPolynomialEval (rs : List R) :
    MvPolynomial (Fin rs.length) (R ⧸ Ideal.ofList rs) →ₐ[R ⧸ Ideal.ofList rs]
      (Ideal.ofList rs).AssociatedGraded :=
  MvPolynomial.aeval fun i ↦
    Ideal.AssociatedGraded.mk (Ideal.ofList rs) 1
      ⟨rs[i], by rw [pow_one]; exact Ideal.subset_span (List.getElem_mem _)⟩

lemma mvPolynomialEval_def (rs : List R) :
    mvPolynomialEval rs =
      MvPolynomial.aeval fun i ↦
        Ideal.AssociatedGraded.mk (Ideal.ofList rs) 1
      ⟨rs[i], by rw [pow_one]; exact Ideal.subset_span (List.getElem_mem _)⟩ := by
  rfl

@[simp, grind =] lemma mvPolynomialEval_X (rs : List R) (i : Fin rs.length) :
    mvPolynomialEval rs (MvPolynomial.X i) =
      Ideal.AssociatedGraded.mk (Ideal.ofList rs) 1
      ⟨rs[i], by rw [pow_one]; exact Ideal.subset_span (List.getElem_mem _)⟩ :=
  MvPolynomial.aeval_X _ i

@[simp, grind =] lemma mvPolynomialEval_monomial (rs : List R) (α : Fin rs.length →₀ ℕ) (a : R) :
    mvPolynomialEval rs (MvPolynomial.monomial α (Ideal.Quotient.mk (Ideal.ofList rs) a)) =
      Ideal.AssociatedGraded.mk (Ideal.ofList rs) α.degree
        ⟨a * RingTheory.Sequence.evalMonomial rs α,
          (Ideal.ofList rs ^ α.degree).mul_mem_left a
            (RingTheory.Sequence.evalMonomial_mem_pow rs α)⟩ := by
  have h1 : ∀ β : Fin rs.length →₀ ℕ,
      mvPolynomialEval rs (MvPolynomial.monomial β 1) =
        Ideal.AssociatedGraded.mk (Ideal.ofList rs) β.degree
          ⟨RingTheory.Sequence.evalMonomial rs β,
            RingTheory.Sequence.evalMonomial_mem_pow rs β⟩ := fun β ↦ by
    induction β using Finsupp.induction_linear with
    | zero =>
      change mvPolynomialEval rs 1 = Ideal.AssociatedGraded.mk (Ideal.ofList rs) 0 ⟨1, _⟩
      rw [map_one, ← Ideal.AssociatedGraded.mk_zero_one]
    | add f g hf hg =>
      have hfg : MvPolynomial.monomial (f + g) (1 : R ⧸ Ideal.ofList rs) =
          MvPolynomial.monomial f 1 * MvPolynomial.monomial g 1 := by
        rw [MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hfg, map_mul, hf, hg, Ideal.AssociatedGraded.mk_mul_mk,
        Ideal.AssociatedGraded.mk_congr (map_add Finsupp.degree f g).symm]
      exact congrArg _ (Subtype.ext (RingTheory.Sequence.evalMonomial_add rs f g).symm)
    | single i k =>
      rw [← MvPolynomial.X_pow_eq_monomial, map_pow, mvPolynomialEval_X,
        Ideal.AssociatedGraded.mk_pow,
        Ideal.AssociatedGraded.mk_congr ((Nat.mul_one k).trans (Finsupp.degree_single i k).symm)]
      exact congrArg _ (Subtype.ext (RingTheory.Sequence.evalMonomial_single rs i k).symm)
  have hmul : MvPolynomial.monomial α (Ideal.Quotient.mk (Ideal.ofList rs) a) =
      MvPolynomial.C (Ideal.Quotient.mk (Ideal.ofList rs) a) * MvPolynomial.monomial α 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  have hC : mvPolynomialEval rs (MvPolynomial.C (Ideal.Quotient.mk (Ideal.ofList rs) a)) =
      algebraMap (R ⧸ Ideal.ofList rs) (Ideal.ofList rs).AssociatedGraded
        (Ideal.Quotient.mk (Ideal.ofList rs) a) := by
    rw [mvPolynomialEval_def, MvPolynomial.aeval_C]
  rw [hmul, map_mul, hC, Ideal.AssociatedGraded.algebraMap_quotient_mk,
    ← Ideal.AssociatedGraded.mk_zero ⟨a, (Ideal.ofList rs).mem_pow_zero a⟩, h1 α,
    Ideal.AssociatedGraded.mk_mul_mk, Ideal.AssociatedGraded.mk_congr (Nat.zero_add α.degree)]

/-- `Ideal.AssociatedGraded.mvPolynomialEval rs` maps homogeneous degree-$d$ polynomials into the
degree-$d$ summand of `(Ideal.ofList rs).AssociatedGraded`. -/
theorem mvPolynomialEval_mem_of_isHomogeneous {rs : List R} {d : ℕ}
    {P : MvPolynomial (Fin rs.length) (R ⧸ Ideal.ofList rs)} (hP : P.IsHomogeneous d) :
    ∃ y : (Ideal.ofList rs).GradedPiece d,
      mvPolynomialEval rs P = DirectSum.of (Ideal.ofList rs).GradedPiece d y := by
  induction hP using MvPolynomial.IsWeightedHomogeneous.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ hp hq =>
    rcases hp with ⟨yp, hyp⟩; rcases hq with ⟨yq, hyq⟩
    exact ⟨yp + yq, by rw [map_add, hyp, hyq, map_add]⟩
  | monomial α q hα =>
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hdeg : α.degree = d := by rwa [Finsupp.degree_eq_weight_one]
    have hm := mvPolynomialEval_monomial rs α a
    rw [Ideal.AssociatedGraded.mk_congr hdeg, Ideal.AssociatedGraded.mk_apply] at hm
    exact ⟨_, hm⟩

private lemma mvPolynomialEval_sum_monomial (rs : List R) (d : ℕ)
    (a : {α : Fin rs.length →₀ ℕ // α.degree = d} → R) :
    mvPolynomialEval rs
        (∑ α : {α : Fin rs.length →₀ ℕ // α.degree = d},
          MvPolynomial.monomial α.1 (Ideal.Quotient.mk (Ideal.ofList rs) (a α))) =
      Ideal.AssociatedGraded.mk (Ideal.ofList rs) d
        ⟨∑ α : {α : Fin rs.length →₀ ℕ // α.degree = d},
          a α * RingTheory.Sequence.evalMonomial rs α.1,
          Submodule.sum_mem _ fun α _ ↦ by
            have hm := (Ideal.ofList rs ^ α.1.degree).mul_mem_left (a α)
              (RingTheory.Sequence.evalMonomial_mem_pow rs α.1)
            rwa [α.2] at hm⟩ := by
  have hmem : ∀ α : {α : Fin rs.length →₀ ℕ // α.degree = d},
      a α * RingTheory.Sequence.evalMonomial rs α.1 ∈ Ideal.ofList rs ^ d := fun α ↦ by
    have hm := (Ideal.ofList rs ^ α.1.degree).mul_mem_left (a α)
      (RingTheory.Sequence.evalMonomial_mem_pow rs α.1)
    rwa [α.2] at hm
  have hsum : mvPolynomialEval rs
      (∑ α, MvPolynomial.monomial α.1 (Ideal.Quotient.mk (Ideal.ofList rs) (a α))) =
      Ideal.AssociatedGraded.mk (Ideal.ofList rs) d
        (∑ α, (⟨a α * RingTheory.Sequence.evalMonomial rs α.1, hmem α⟩ :
          ↥(Ideal.ofList rs ^ d))) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [mvPolynomialEval_monomial, Ideal.AssociatedGraded.mk_congr α.2]
  rw [hsum]; congr 1; apply Subtype.ext
  exact map_sum (Ideal.ofList rs ^ d).subtype _ _

/-- `Ideal.AssociatedGraded.mvPolynomialEval rs` is always surjective. -/
theorem mvPolynomialEval_surjective (rs : List R) :
    Function.Surjective (mvPolynomialEval rs) := fun z ↦ by
  induction z using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of d y =>
    induction y using Submodule.Quotient.induction_on with | _ x =>
    rcases x with ⟨xval, hxval⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_smul_top_iff_exists_fun).mp
      (RingTheory.Sequence.ofList_pow_eq_span_evalMonomial rs d ▸
        (by simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using hxval :
          xval ∈ (Ideal.ofList rs ^ d) • (⊤ : Submodule R R)))
    refine ⟨∑ α : {α : Fin rs.length →₀ ℕ // α.degree = d},
        MvPolynomial.monomial α.1 (Ideal.Quotient.mk (Ideal.ofList rs) (c α)), ?_⟩
    rw [mvPolynomialEval_sum_monomial, ← Ideal.AssociatedGraded.mk_apply]
    exact congrArg _ (Subtype.ext
      ((Finset.sum_congr rfl fun α _ ↦ mul_comm (c α) _).trans hc))
  | add _ _ hx hy =>
    rcases hx with ⟨px, rfl⟩; rcases hy with ⟨py, rfl⟩
    exact ⟨px + py, map_add _ px py⟩

end MvPolynomialEval

end AssociatedGraded

end Ideal

namespace RingTheory.Sequence

section AssociatedGradedAndNormalFlatness

variable {R : Type u} [CommRing R]

lemma evalMonomial_mem_pow_of_degree_eq (rs : List R) {α : Fin rs.length →₀ ℕ} {d : ℕ}
    (hα : α.degree = d) : evalMonomial rs α ∈ Ideal.ofList rs ^ d :=
  hα ▸ evalMonomial_mem_pow rs α

private lemma mvPolynomialEval_homogeneousComponent_eq_zero {rs : List R}
    {P : MvPolynomial (Fin rs.length) (R ⧸ Ideal.ofList rs)}
    (hP : Ideal.AssociatedGraded.mvPolynomialEval rs P = 0) (d : ℕ) :
    Ideal.AssociatedGraded.mvPolynomialEval rs (MvPolynomial.homogeneousComponent d P) = 0 := by
  classical
  by_cases hd : P.totalDegree < d
  · rw [MvPolynomial.homogeneousComponent_eq_zero d P hd, map_zero]
  · choose y hy using fun i : ℕ ↦
      Ideal.AssociatedGraded.mvPolynomialEval_mem_of_isHomogeneous
        (MvPolynomial.homogeneousComponent_isHomogeneous i P)
    have htot : ∑ i ∈ Finset.range (P.totalDegree + 1),
        DirectSum.of (Ideal.ofList rs).GradedPiece i (y i) = 0 := by
      refine (Finset.sum_congr rfl fun i _ ↦ (hy i).symm).trans ?_
      rw [← map_sum, MvPolynomial.sum_homogeneousComponent P, hP]
    let ev : (Ideal.ofList rs).AssociatedGraded →+ (Ideal.ofList rs).GradedPiece d :=
      AddMonoidHom.mk' (fun z ↦ z d) (fun x y ↦ DirectSum.add_apply x y d)
    have happ : ev (∑ i ∈ Finset.range (P.totalDegree + 1),
        DirectSum.of (Ideal.ofList rs).GradedPiece i (y i)) = 0 := by rw [htot, map_zero]
    rw [map_sum, Finset.sum_eq_single d
      (fun i _ hid ↦ DirectSum.of_eq_of_ne _ _ _ hid.symm)
      (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hd)))))]
      at happ
    have hyd : y d = 0 := by
      simpa only [ev, AddMonoidHom.mk'_apply, DirectSum.of_eq_same] using happ
    rw [hy d, hyd, map_zero]

/-- **Associated graded polynomial presentation criterion**: $r$ is weakly $R$-quasi-regular if and
only if `Ideal.AssociatedGraded.mvPolynomialEval rs` is bijective. -/
theorem isWeaklyQuasiRegular_ring_iff_bijective_mvPolynomialEval (rs : List R) :
    IsWeaklyQuasiRegular R rs ↔
      Function.Bijective (Ideal.AssociatedGraded.mvPolynomialEval rs) := by
  classical
  refine ⟨fun hqr ↦ ⟨?_, Ideal.AssociatedGraded.mvPolynomialEval_surjective rs⟩, fun hbij ↦ ?_⟩
  · rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro P hP; rw [Submodule.mem_bot, ← MvPolynomial.sum_homogeneousComponent P]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    have hd0 := mvPolynomialEval_homogeneousComponent_eq_zero hP d
    set Q := MvPolynomial.homogeneousComponent d P
    have hQ : Q.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d P
    choose a ha using fun α : {α : Fin rs.length →₀ ℕ // α.degree = d} ↦
      Ideal.Quotient.mk_surjective (Q.coeff α.1)
    have hQ_eq : Q = ∑ α,
        MvPolynomial.monomial α.1 (Ideal.Quotient.mk (Ideal.ofList rs) (a α)) := by
      ext β; rw [MvPolynomial.coeff_sum]
      by_cases hβ : β.degree = d
      · rw [Finset.sum_eq_single ⟨β, hβ⟩
          (fun γ _ hγ ↦ by
            simp [MvPolynomial.coeff_monomial, show γ.1 ≠ β from fun h ↦ hγ (Subtype.ext h)])
          (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))]
        simp [ha ⟨β, hβ⟩]
      · rw [hQ.coeff_eq_zero hβ, Finset.sum_eq_zero]
        intro γ _; simp [MvPolynomial.coeff_monomial, show γ.1 ≠ β from fun h ↦ hβ (h ▸ γ.2)]
    rw [hQ_eq, Ideal.AssociatedGraded.mvPolynomialEval_sum_monomial,
      Ideal.AssociatedGraded.mk_eq_zero_iff] at hd0
    have hsum_mem : ∑ α : {α : Fin rs.length →₀ ℕ // α.degree = d}, evalMonomial rs α.1 • a α ∈
        (Ideal.ofList rs ^ (d + 1)) • (⊤ : Submodule R R) := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top]; convert hd0 using 2; exact mul_comm _ _
    have ha_mem := isWeaklyQuasiRegular_iff.mp hqr d a hsum_mem
    rw [hQ_eq]; refine Finset.sum_eq_zero fun α _ ↦ ?_
    have hαI : a α ∈ Ideal.ofList rs := by
      simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using ha_mem α
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hαI, MvPolynomial.monomial_zero]
  · rw [isWeaklyQuasiRegular_iff]
    intro d a hsum α
    have hsum' : ∑ β : {β : Fin rs.length →₀ ℕ // β.degree = d},
        a β * evalMonomial rs β.1 ∈ Ideal.ofList rs ^ (d + 1) := by
      have h1 : ∑ β : {β : Fin rs.length →₀ ℕ // β.degree = d}, evalMonomial rs β.1 * a β ∈
          Ideal.ofList rs ^ (d + 1) := by
        simpa only [smul_eq_mul, Ideal.smul_eq_mul, Ideal.mul_top] using hsum
      convert h1 using 2; exact mul_comm _ _
    let P : MvPolynomial (Fin rs.length) (R ⧸ Ideal.ofList rs) :=
      ∑ β, MvPolynomial.monomial β.1 (Ideal.Quotient.mk (Ideal.ofList rs) (a β))
    have hP0 : Ideal.AssociatedGraded.mvPolynomialEval rs P = 0 := by
      rw [Ideal.AssociatedGraded.mvPolynomialEval_sum_monomial,
        Ideal.AssociatedGraded.mk_eq_zero_iff]
      exact hsum'
    have hcoeff : P.coeff α.1 = 0 := by simp [hbij.1 (hP0.trans (map_zero _).symm)]
    simp only [P, MvPolynomial.coeff_sum] at hcoeff
    rw [Finset.sum_eq_single α
      (fun β _ hβα ↦ by
        simp [MvPolynomial.coeff_monomial, show β.1 ≠ α.1 from fun h ↦ hβα (Subtype.ext h)])
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ α)))] at hcoeff
    simp only [MvPolynomial.coeff_monomial, ↓reduceIte, Ideal.Quotient.eq_zero_iff_mem] at hcoeff
    simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using hcoeff

/-- Canonical $(R / I)$-algebra isomorphism $(R / I)[X_1, \dots, X_n] \simeq_{\mathrm{alg}}
\mathrm{gr}_I(R)$ for a weakly $R$-quasi-regular sequence $r$. -/
noncomputable def IsWeaklyQuasiRegular.associatedGradedAlgEquiv {rs : List R}
    (h : IsWeaklyQuasiRegular R rs) :
    MvPolynomial (Fin rs.length) (R ⧸ Ideal.ofList rs) ≃ₐ[R ⧸ Ideal.ofList rs]
      (Ideal.ofList rs).AssociatedGraded :=
  AlgEquiv.ofBijective (Ideal.AssociatedGraded.mvPolynomialEval rs)
    ((isWeaklyQuasiRegular_ring_iff_bijective_mvPolynomialEval rs).mp h)

@[simp] lemma IsWeaklyQuasiRegular.associatedGradedAlgEquiv_apply {rs : List R}
    (h : IsWeaklyQuasiRegular R rs)
    (P : MvPolynomial (Fin rs.length) (R ⧸ Ideal.ofList rs)) :
    h.associatedGradedAlgEquiv P = Ideal.AssociatedGraded.mvPolynomialEval rs P := by rfl

lemma IsWeaklyQuasiRegular.associatedGradedAlgEquiv_X {rs : List R}
    (h : IsWeaklyQuasiRegular R rs) (i : Fin rs.length) :
    h.associatedGradedAlgEquiv (MvPolynomial.X i) =
      Ideal.AssociatedGraded.mk (Ideal.ofList rs) 1
        ⟨rs[i], (by rw [pow_one]; exact Ideal.subset_span (List.getElem_mem _))⟩ :=
  Ideal.AssociatedGraded.mvPolynomialEval_X rs i

/-- $(R / I)$-basis of `GradedPiece (Ideal.ofList rs) d` indexed by degree-$d$ multi-indices. -/
noncomputable def IsWeaklyQuasiRegular.gradedPieceBasis {rs : List R}
    (h : IsWeaklyQuasiRegular R rs) (d : ℕ) :
    Module.Basis {α : Fin rs.length →₀ ℕ // α.degree = d} (R ⧸ Ideal.ofList rs)
      ((Ideal.ofList rs).GradedPiece d) :=
  Module.Basis.mk
    (v := fun α : {α : Fin rs.length →₀ ℕ // α.degree = d} ↦
      (Submodule.Quotient.mk ⟨evalMonomial rs α.1, evalMonomial_mem_pow_of_degree_eq rs α.2⟩ :
        (Ideal.ofList rs).GradedPiece d))
    (by
      let K := Submodule.comap (Ideal.ofList rs ^ d).subtype (Ideal.ofList rs ^ (d + 1))
      rw [Fintype.linearIndependent_iff]; intro g hg α
      choose a ha using fun β ↦ Ideal.Quotient.mk_surjective (g β)
      have hmem_term : ∀ β : {β : Fin rs.length →₀ ℕ // β.degree = d},
          evalMonomial rs β.1 • a β ∈ Ideal.ofList rs ^ d := fun β ↦ by
        rw [smul_eq_mul, mul_comm]
        exact (Ideal.ofList rs ^ d).mul_mem_left _ (evalMonomial_mem_pow_of_degree_eq rs β.2)
      have hg' : K.mkQ (∑ β, (⟨evalMonomial rs β.1 • a β, hmem_term β⟩ : ↥(Ideal.ofList rs ^ d))) =
          (0 : (Ideal.ofList rs).GradedPiece d) := by
        rw [← hg, map_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [← ha β, Ideal.quotient_mk_smul_gradedPiece]; symm
        change a β • K.mkQ _ = K.mkQ _; rw [← map_smul]; congr 1; ext; exact mul_comm _ _
      change Submodule.Quotient.mk _ = 0 at hg'
      rw [Ideal.gradedPiece_mk_eq_zero_iff] at hg'
      change (Ideal.ofList rs ^ d).subtype _ ∈ Ideal.ofList rs ^ (d + 1) at hg'
      rw [map_sum] at hg'
      change ∑ β, evalMonomial rs β.1 • a β ∈ Ideal.ofList rs ^ (d + 1) at hg'
      have hmem : ∑ β, evalMonomial rs β.1 • a β ∈
          (Ideal.ofList rs ^ (d + 1)) • (⊤ : Submodule R R) := by
        simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using hg'
      have haI : a α ∈ Ideal.ofList rs := by
        simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using
          isWeaklyQuasiRegular_iff.mp h d a hmem α
      rw [← ha α, Ideal.Quotient.eq_zero_iff_mem]; exact haI)
    (by
      let K := Submodule.comap (Ideal.ofList rs ^ d).subtype (Ideal.ofList rs ^ (d + 1))
      rw [top_le_iff, eq_top_iff]; intro y _
      induction y using Submodule.Quotient.induction_on with | _ x =>
      rcases x with ⟨xval, hxval⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_smul_top_iff_exists_fun).mp
        (ofList_pow_eq_span_evalMonomial rs d ▸
          (by simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using hxval :
            xval ∈ (Ideal.ofList rs ^ d) • (⊤ : Submodule R R)))
      have hmem_term : ∀ α : {α : Fin rs.length →₀ ℕ // α.degree = d},
          evalMonomial rs α.1 • c α ∈ Ideal.ofList rs ^ d := fun α ↦ by
        rw [smul_eq_mul, mul_comm]
        exact (Ideal.ofList rs ^ d).mul_mem_left _ (evalMonomial_mem_pow_of_degree_eq rs α.2)
      have hy_eq : (Submodule.Quotient.mk (⟨xval, hxval⟩ : ↥(Ideal.ofList rs ^ d)) :
            (Ideal.ofList rs).GradedPiece d) =
          ∑ α : {α : Fin rs.length →₀ ℕ // α.degree = d},
            Ideal.Quotient.mk (Ideal.ofList rs) (c α) •
              (Submodule.Quotient.mk
                ⟨evalMonomial rs α.1, evalMonomial_mem_pow_of_degree_eq rs α.2⟩ :
                (Ideal.ofList rs).GradedPiece d) := by
        have hterm : ∀ α : {α : Fin rs.length →₀ ℕ // α.degree = d},
            Ideal.Quotient.mk (Ideal.ofList rs) (c α) •
              (Submodule.Quotient.mk
                ⟨evalMonomial rs α.1, evalMonomial_mem_pow_of_degree_eq rs α.2⟩ :
                (Ideal.ofList rs).GradedPiece d) =
            K.mkQ ⟨evalMonomial rs α.1 • c α, hmem_term α⟩ := fun α ↦ by
          rw [Ideal.quotient_mk_smul_gradedPiece]
          change c α • K.mkQ _ = K.mkQ _; rw [← map_smul]; congr 1; ext; exact mul_comm _ _
        simp_rw [hterm, ← map_sum]; change K.mkQ ⟨xval, hxval⟩ = K.mkQ _; congr 1
        apply Subtype.ext
        change xval = (Ideal.ofList rs ^ d).subtype _
        rw [map_sum]; exact hc.symm
      rw [hy_eq]
      exact Submodule.sum_mem _ fun α _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩))

@[simp] lemma IsWeaklyQuasiRegular.gradedPieceBasis_apply {rs : List R}
    (h : IsWeaklyQuasiRegular R rs) (d : ℕ)
    (α : {α : Fin rs.length →₀ ℕ // α.degree = d}) :
    h.gradedPieceBasis d α =
      Submodule.Quotient.mk ⟨evalMonomial rs α.1, evalMonomial_mem_pow_of_degree_eq rs α.2⟩ := by
  rw [IsWeaklyQuasiRegular.gradedPieceBasis, Module.Basis.mk_apply]

/-- **Conormal freeness**: for weakly $R$-quasi-regular $r$, the classes of $r_1, \dots, r_n$ form
an $(R / I)$-basis of `Ideal.Cotangent (Ideal.ofList rs)`. -/
noncomputable def IsWeaklyQuasiRegular.cotangentBasis {rs : List R}
    (h : IsWeaklyQuasiRegular R rs) :
    Module.Basis (Fin rs.length) (R ⧸ Ideal.ofList rs) (Ideal.ofList rs).Cotangent :=
  Module.Basis.mk (v := fun i : Fin rs.length ↦
      (Ideal.ofList rs).toCotangent ⟨rs[i], Ideal.subset_span (List.getElem_mem _)⟩)
    (by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      choose a ha using fun j : Fin rs.length ↦ Ideal.Quotient.mk_surjective (g j)
      have hg_zero : ∑ j : Fin rs.length, rs[j] • a j ∈
          (Ideal.ofList rs ^ (1 + 1)) • (⊤ : Submodule R R) := by
        have hg' := hg
        simp_rw [← ha, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul, ← map_smul, ← map_sum,
          Ideal.toCotangent_eq_zero] at hg'
        have hmul : ∑ j : Fin rs.length, a j * rs[j] ∈ Ideal.ofList rs ^ 2 := by
          simpa only [Submodule.coe_sum, SetLike.val_smul, smul_eq_mul] using hg'
        rw [Ideal.smul_eq_mul, Ideal.mul_top]; convert hmul using 2; exact mul_comm _ _
      classical
      let emb1 : Fin rs.length ↪ (Fin rs.length →₀ ℕ) :=
        ⟨fun j ↦ Finsupp.single j 1, fun j₁ j₂ h12 ↦ by
          by_contra hne
          have hval := DFunLike.congr_fun h12 j₁
          simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hval
          exact one_ne_zero hval⟩
      let mf : (Fin rs.length →₀ ℕ) →₀ R := (Finsupp.equivFunOnFinite.symm a).embDomain emb1
      have hsupp : ∀ α ∈ mf.support, α.degree = 1 := fun α hα ↦ by
        rw [Finsupp.support_embDomain, Finset.mem_map] at hα; obtain ⟨j, -, rfl⟩ := hα
        exact Finsupp.degree_single j 1
      have hsum_mf : mf.sum (fun α x ↦ evalMonomial rs α • x) = ∑ j, rs[j] • a j := by
        rw [Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (fun _ ↦ smul_zero _)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change evalMonomial rs (Finsupp.single j 1) • a j = rs[j] • a j
        rw [evalMonomial_single, pow_one]
      have happ : mf (Finsupp.single i 1) = a i := by change mf (emb1 i) = a i; simp [mf]
      have ha_mem := isWeaklyQuasiRegular_def.mp h 1 mf hsupp (hsum_mf ▸ hg_zero)
        (Finsupp.single i 1) (Finsupp.degree_single i 1)
      rw [happ, Ideal.smul_eq_mul, Ideal.mul_top] at ha_mem
      rw [← ha i, Ideal.Quotient.eq_zero_iff_mem]; exact ha_mem)
    (Ideal.span_range_toCotangent_eq_top
      (f := fun i : Fin rs.length ↦
        (⟨rs[i], Ideal.subset_span (List.getElem_mem _)⟩ : ↥(Ideal.ofList rs)))
      (Ideal.ofList_eq_span_range_getElem rs).symm).ge

@[simp] lemma IsWeaklyQuasiRegular.cotangentBasis_apply {rs : List R}
    (h : IsWeaklyQuasiRegular R rs) (i : Fin rs.length) :
    h.cotangentBasis i =
      (Ideal.ofList rs).toCotangent ⟨rs[i], Ideal.subset_span (List.getElem_mem _)⟩ := by
  rw [IsWeaklyQuasiRegular.cotangentBasis, Module.Basis.mk_apply]

/-- **Hironaka normal flatness**: if $r$ is weakly $R$-quasi-regular, then `Ideal.ofList rs` is
normally flat in $R$ (`Ideal.IsNormallyFlat`). -/
theorem IsWeaklyQuasiRegular.isNormallyFlat {rs : List R} (h : IsWeaklyQuasiRegular R rs) :
    (Ideal.ofList rs).IsNormallyFlat := by
  rw [Ideal.isNormallyFlat_iff]; intro d
  let I := Ideal.ofList rs
  have _ : Module.Free (R ⧸ I) (I.GradedPiece d) := Module.Free.of_basis (h.gradedPieceBasis d)
  exact Module.Flat.of_linearEquiv <| LinearEquiv.ofBijective
    { toFun := I.quotientTensorPowEquivGradedPiece d
      map_add' := map_add (I.quotientTensorPowEquivGradedPiece d)
      map_smul' := fun q z ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        change I.quotientTensorPowEquivGradedPiece d (Ideal.Quotient.mk I r • z) =
          Ideal.Quotient.mk I r • I.quotientTensorPowEquivGradedPiece d z
        rw [← Ideal.Quotient.algebraMap_eq, algebraMap_smul,
          LinearEquiv.map_smul (I.quotientTensorPowEquivGradedPiece d),
          Ideal.Quotient.algebraMap_eq, Ideal.quotient_mk_smul_gradedPiece] }
    (I.quotientTensorPowEquivGradedPiece d).bijective

end AssociatedGradedAndNormalFlatness

end RingTheory.Sequence
