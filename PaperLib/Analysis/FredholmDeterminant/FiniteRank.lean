module

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.Module.Complement

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Normed.Module.Complemented
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Algebra.Module.LinearMap.FiniteRank
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.Trace.Exact

/-!
# Finite-Rank Trace and Determinant Theory on Complex Banach Spaces

This module develops the algebraic trace and determinant theory for bounded finite-rank linear
operators on a complex normed or Banach space `B` under standard Lean axioms (following
Gohberg–Goldberg–Krupnik, *Traces and Determinants of Linear Operators*, Birkhäuser 2000, Ch. I).

Every bounded finite-rank operator `F : B →L[ℂ] B` on a complex Banach space admits a
topological direct-sum decomposition `B = M ⊕ N` with `M` finite-dimensional and `F`-invariant
and `N ≤ ker F`. The trace `ContinuousLinearMap.finiteRankTrace F` and determinant
`ContinuousLinearMap.finiteRankDet F` (representing $\det(I + F)$) are defined canonically via
restriction to the finite-dimensional range of `F`, proved independent of the choice of any
finite-dimensional subspace containing `range F` (and of any `F`-invariant complement
decomposition), expressed through the roots of the characteristic polynomial, and equipped with
invertibility, commutativity, multiplicativity, Sylvester, conjugation, and rank-one identities.

## Main declarations

- `ContinuousLinearMap.range_le_of_isCompl_ker`,
  `ContinuousLinearMap.exists_isTopCompl_invariant_ker_of_hasFiniteRange`: topological
  direct-sum decomposition `B = M ⊕ N` for a bounded finite-rank operator on a complex Banach
  space.
- `ContinuousLinearMap.finiteRankTrace`, `ContinuousLinearMap.finiteRankTrace_def`,
  `ContinuousLinearMap.finiteRankDet`, `ContinuousLinearMap.finiteRankDet_def`: canonical trace
  $\mathrm{tr}(F)$ and determinant $\det(I + F)$ for bounded finite-rank operators (totalized to
  `0` off finite-rank operators).
- `ContinuousLinearMap.finiteRankTrace_eq_trace_restrict`,
  `ContinuousLinearMap.finiteRankDet_eq_det_restrict`,
  `ContinuousLinearMap.finiteRankTrace_eq_trace_of_isCompl`,
  `ContinuousLinearMap.finiteRankDet_eq_det_of_isCompl`: independence of the invariant
  finite-dimensional subspace and direct-sum decomposition.
- `ContinuousLinearMap.finiteRankTrace_eq_sum_charpoly_roots`,
  `ContinuousLinearMap.finiteRankTrace_pow_eq_sum_charpoly_roots_pow`,
  `ContinuousLinearMap.finiteRankDet_eq_prod_one_add_charpoly_roots`: eigenvalue-root formulas
  counted with algebraic multiplicity via `LinearMap.charpoly`.
- `ContinuousLinearMap.isUnit_one_add_iff_finiteRankDet_ne_zero`: Fredholm invertibility
  criterion `IsUnit (1 + F) ↔ finiteRankDet F ≠ 0`.
- `ContinuousLinearMap.finiteRankTrace_zero`, `ContinuousLinearMap.finiteRankTrace_add`,
  `ContinuousLinearMap.finiteRankTrace_smul`, `ContinuousLinearMap.finiteRankTrace_neg`,
  `ContinuousLinearMap.finiteRankTrace_sub`, `ContinuousLinearMap.finiteRankTrace_mul_comm`,
  `ContinuousLinearMap.finiteRankDet_zero`, `ContinuousLinearMap.finiteRankDet_mul_formula`,
  `ContinuousLinearMap.finiteRankDet_mul_comm`, `ContinuousLinearMap.finiteRankTrace_conj`,
  `ContinuousLinearMap.finiteRankDet_conj`, `ContinuousLinearMap.finiteRankTrace_smulRight`,
  `ContinuousLinearMap.finiteRankDet_smulRight`,
  `ContinuousLinearMap.finiteRankTrace_sum_smulRight`: algebraic, conjugation, and rank-one
  identities.
-/

public section

open Filter Finset Polynomial Topology

/-! ### Private finite-dimensional linear algebra helpers -/

section PrivateLinearHelpers

private lemma trace_restrict_eq_of_range_le {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : V →ₗ[ℂ] V} {W₁ W₂ : Submodule ℂ V}
    [FiniteDimensional ℂ W₂]
    (h₁ : LinearMap.range T ≤ W₁) (hle : W₁ ≤ W₂) :
    LinearMap.trace ℂ W₁ (T.restrict (p := W₁) fun x _ ↦ h₁ ⟨x, rfl⟩) =
      LinearMap.trace ℂ W₂ (T.restrict (p := W₂) fun x _ ↦ hle (h₁ ⟨x, rfl⟩)) := by
  let W₁' : Submodule ℂ W₂ := W₁.comap W₂.subtype
  let T₂ : W₂ →ₗ[ℂ] W₂ := T.restrict (p := W₂) fun x _ ↦ hle (h₁ ⟨x, rfl⟩)
  have hinv : W₁' ≤ W₁'.comap T₂ := fun ⟨x, _⟩ _ ↦ h₁ ⟨x, rfl⟩
  have hQ : W₁'.mapQ W₁' T₂ hinv = 0 := by
    ext ⟨x, _⟩
    exact (Submodule.Quotient.mk_eq_zero W₁').2 (h₁ ⟨x, rfl⟩)
  let e : W₁ ≃ₗ[ℂ] W₁' :=
    { toFun := fun x ↦ ⟨⟨x.1, hle x.2⟩, x.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hex : Function.Exact W₁'.subtype W₁'.mkQ := LinearMap.exact_subtype_mkQ W₁'
  have htr := LinearMap.trace_eq_add_of_exact W₁'.injective_subtype
    (Submodule.mkQ_surjective W₁') hex (f := T₂) (fN := T₂.restrict hinv)
    (fQ := W₁'.mapQ W₁' T₂ hinv) (by ext; rfl) (by ext; rfl)
  rw [hQ, map_zero, add_zero] at htr
  have hconj : e.conj (T.restrict (p := W₁) fun x _ ↦ h₁ ⟨x, rfl⟩) = T₂.restrict hinv := by
    ext ⟨⟨x, _⟩, _⟩; rfl
  rw [htr, ← hconj, LinearMap.trace_conj']

private lemma det_one_add_restrict_eq_of_range_le {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : V →ₗ[ℂ] V} {W₁ W₂ : Submodule ℂ V}
    [FiniteDimensional ℂ W₁] [FiniteDimensional ℂ W₂]
    (h₁ : LinearMap.range T ≤ W₁) (hle : W₁ ≤ W₂) :
    LinearMap.det ((1 + T).restrict (p := W₁) fun x hx ↦ W₁.add_mem hx (h₁ ⟨x, rfl⟩)) =
      LinearMap.det ((1 + T).restrict (p := W₂) fun x hx ↦ W₂.add_mem hx (hle (h₁ ⟨x, rfl⟩))) := by
  let W₁' : Submodule ℂ W₂ := W₁.comap W₂.subtype
  let T₂ : W₂ →ₗ[ℂ] W₂ := (1 + T).restrict (p := W₂) fun x hx ↦ W₂.add_mem hx (hle (h₁ ⟨x, rfl⟩))
  have hinv : W₁' ≤ W₁'.comap T₂ := fun ⟨x, _⟩ hx₁ ↦ by
    change x + T x ∈ W₁
    exact W₁.add_mem hx₁ (h₁ ⟨x, rfl⟩)
  have hQ : W₁'.mapQ W₁' T₂ hinv = 1 := by
    ext ⟨x, _⟩
    apply (Submodule.Quotient.eq W₁').2
    change (x + T x) - x ∈ W₁
    simpa using h₁ ⟨x, rfl⟩
  let e : W₁ ≃ₗ[ℂ] W₁' :=
    { toFun := fun x ↦ ⟨⟨x.1, hle x.2⟩, x.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [LinearMap.det_eq_det_mul_det W₁' T₂ hinv, hQ, map_one, mul_one,
    ← LinearMap.det_conj _ e.symm]
  rfl

private lemma trace_pow_eq_sum_charpoly_roots_pow_aux :
    ∀ n : ℕ, ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n → ∀ (T : V →ₗ[ℂ] V) (k : ℕ),
        LinearMap.trace ℂ V (T ^ k) = (T.charpoly.roots.map (· ^ k)).sum := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ hfin T k
    have : Subsingleton V := Module.finrank_zero_iff.1 hfin
    have htr : LinearMap.trace ℂ V (T ^ k) = 0 := by
      have : T ^ k = 0 := Subsingleton.elim _ _
      rw [this, map_zero]
    have hdeg : T.charpoly.natDegree = 0 := by
      rw [LinearMap.charpoly_natDegree, hfin]
    have hcp : T.charpoly = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero T.charpoly_monic hdeg
    simp [htr, hcp]
  | succ n ih =>
    intro V _ _ _ hfin T k
    have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hfin]; exact Nat.succ_pos n)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue T
    obtain ⟨v, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).1 hμ
    have hTv : T v = μ • v := Module.End.mem_eigenspace_iff.1 hv_mem
    let L : Submodule ℂ V := Submodule.span ℂ {v}
    have hL_inv : ∀ x ∈ L, T x ∈ L := fun x hx ↦ by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [map_smul, hTv, smul_smul]
      exact Submodule.smul_mem L _ (Submodule.mem_span_singleton_self v)
    have hL_inv_pow (m : ℕ) : ∀ x ∈ L, (T ^ m) x ∈ L := by
      induction m with
      | zero => exact fun x hx ↦ hx
      | succ m ihm =>
        intro x hx
        rw [pow_succ', mul_apply_eq_comp]
        exact hL_inv _ (ihm x hx)
    have hfinL : Module.finrank ℂ L = 1 := finrank_span_singleton hv_ne
    have hfinQ : Module.finrank ℂ (V ⧸ L) = n := by
      have hadd := Submodule.finrank_quotient_add_finrank L
      omega
    have hres_eq : T.restrict hL_inv = μ • LinearMap.id := by
      ext ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      change T (c • v) = μ • (c • v)
      rw [map_smul, hTv, smul_comm]
    have hres_pow : (T ^ k).restrict (hL_inv_pow k) = (T.restrict hL_inv) ^ k := by
      induction k with
      | zero => ext ⟨x, _⟩; rfl
      | succ k ihk =>
        ext ⟨x, hx⟩
        change (T ^ (k + 1)) x = (((T.restrict hL_inv) ^ (k + 1)) ⟨x, hx⟩ : V)
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        change T ((T ^ k) x) = T (((T.restrict hL_inv) ^ k) ⟨x, hx⟩ : V)
        rw [← ihk]; rfl
    have hmapQ_pow : ∀ m : ℕ, L.mapQ L (T ^ m) (hL_inv_pow m) = (L.mapQ L T hL_inv) ^ m := by
      intro m
      induction m with
      | zero => ext; rfl
      | succ m ihm =>
        ext x
        simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ihm]
        rfl
    have htr_exact := LinearMap.trace_eq_add_of_exact L.injective_subtype
      (Submodule.mkQ_surjective L) (LinearMap.exact_subtype_mkQ L)
      (f := T ^ k) (fN := (T ^ k).restrict (hL_inv_pow k))
      (fQ := L.mapQ L (T ^ k) (hL_inv_pow k)) (by ext; rfl) (by ext; rfl)
    have htr_L : LinearMap.trace ℂ L ((T ^ k).restrict (hL_inv_pow k)) = μ ^ k := by
      have hid1 : (LinearMap.id : L →ₗ[ℂ] L) = 1 := rfl
      rw [hres_pow, hres_eq, hid1, smul_pow, one_pow, map_smul, LinearMap.trace_one, hfinL]
      simp
    have htr_Q : LinearMap.trace ℂ (V ⧸ L) (L.mapQ L (T ^ k) (hL_inv_pow k)) =
        ((L.mapQ L T hL_inv).charpoly.roots.map (· ^ k)).sum := by
      rw [hmapQ_pow k]
      exact ih hfinQ (L.mapQ L T hL_inv) k
    have hcp_L : (T.restrict hL_inv).charpoly = X - C μ := by
      rw [hres_eq]
      let e : ℂ ≃ₗ[ℂ] L := LinearEquiv.toSpanNonzeroSingleton ℂ V v hv_ne
      let b : Module.Basis Unit ℂ L := (Module.Basis.singleton Unit ℂ).map e
      rw [← LinearMap.charpoly_toMatrix _ b]
      have hmat : LinearMap.toMatrix b b (μ • (LinearMap.id : L →ₗ[ℂ] L)) =
          Matrix.of fun _ _ ↦ μ := by
        ext i j; simp [b, LinearMap.toMatrix_apply]
      rw [hmat, Matrix.charpoly, Matrix.det_unique]
      simp [Matrix.charmatrix]
    have hcp := LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ L T hL_inv
    have hne : (T.restrict hL_inv).charpoly * (L.mapQ L T hL_inv).charpoly ≠ 0 :=
      mul_ne_zero (LinearMap.charpoly_monic _).ne_zero (LinearMap.charpoly_monic _).ne_zero
    rw [htr_exact, htr_L, htr_Q, hcp, Polynomial.roots_mul hne, hcp_L,
      Polynomial.roots_X_sub_C, Multiset.map_add, Multiset.sum_add,
      Multiset.map_singleton, Multiset.sum_singleton]

private lemma det_one_add_eq_prod_one_add_charpoly_roots {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V) :
    LinearMap.det (1 + T) = (T.charpoly.roots.map (1 + ·)).prod := by
  have h1 : (1 + T : V →ₗ[ℂ] V) = (-1 : ℂ) • (algebraMap ℂ (Module.End ℂ V) (-1) - T) := by
    ext x
    simp [Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]
  have hdet : LinearMap.det (1 + T) = (-1 : ℂ) ^ Module.finrank ℂ V * T.charpoly.eval (-1) := by
    rw [h1, LinearMap.det_smul, ← LinearMap.eval_charpoly]
  have hsplit : T.charpoly.Splits := IsAlgClosed.splits T.charpoly
  have hprod := hsplit.eq_prod_roots_of_monic T.charpoly_monic
  have hcard : T.charpoly.roots.card = Module.finrank ℂ V := by
    rw [← LinearMap.charpoly_natDegree T]
    exact hsplit.natDegree_eq_card_roots.symm
  rw [hdet]
  conv_lhs => rw [hprod]
  rw [Polynomial.eval_multiset_prod, Multiset.map_map, ← hcard, ← Multiset.prod_replicate,
    ← Multiset.map_const' T.charpoly.roots (-1 : ℂ), ← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun μ _ ↦ ?_
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  ring

end PrivateLinearHelpers

namespace ContinuousLinearMap

/-! ### Direct-sum decomposition of a complex Banach space for a finite-rank operator -/

section DirectSumDecomposition

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- If `B = M ⊕ N` with `M` invariant under `F` and `N ≤ ker F`, then `range F ≤ M`. -/
theorem range_le_of_isCompl_ker {F : B →L[ℂ] B} {M N : Submodule ℂ B}
    (hMN : IsCompl M N) (hM : ∀ x ∈ M, F x ∈ M)
    (hN : N ≤ LinearMap.ker (F : B →ₗ[ℂ] B)) :
    LinearMap.range (F : B →ₗ[ℂ] B) ≤ M := by
  rintro _ ⟨x, rfl⟩
  have htop : x ∈ M ⊔ N := by rw [hMN.sup_eq_top]; trivial
  obtain ⟨m, hm, n, hn, rfl⟩ := Submodule.mem_sup.1 htop
  have hFn : F n = 0 := LinearMap.mem_ker.1 (hN hn)
  simpa [map_add, hFn] using hM m hm

/-- **Banach-space direct-sum decomposition for finite-rank operators.** Every bounded finite-rank
operator `F : B →L[ℂ] B` on a complex Banach space admits a topological direct-sum decomposition
`B = M ⊕ N` with `M` finite-dimensional and `F`-invariant and `N ≤ ker F`. -/
theorem exists_isTopCompl_invariant_ker_of_hasFiniteRange [CompleteSpace B]
    {F : B →L[ℂ] B} (hF : (F : B →ₗ[ℂ] B).HasFiniteRange) :
    ∃ M N : Submodule ℂ B,
      FiniteDimensional ℂ M ∧ M.IsTopCompl N ∧
        (∀ x ∈ M, F x ∈ M) ∧ N ≤ LinearMap.ker (F : B →ₗ[ℂ] B) := by
  let R : Submodule ℂ B := LinearMap.range (F : B →ₗ[ℂ] B)
  let K : Submodule ℂ B := LinearMap.ker (F : B →ₗ[ℂ] B)
  have hR_fd : FiniteDimensional ℂ R := Module.Finite.iff_fg.2 hF
  have hQ_fd : FiniteDimensional ℂ (B ⧸ K) :=
    (F : B →ₗ[ℂ] B).quotKerEquivRange.symm.finiteDimensional
  have hK_closed : IsClosed (K : Set B) := F.isClosed_ker
  have hK_compl : K.ClosedComplemented :=
    Submodule.ClosedComplemented.of_finiteDimensional_quotient hK_closed
  obtain ⟨W, hKW⟩ := hK_compl.exists_isTopCompl
  have hW_fd : FiniteDimensional ℂ W :=
    (K.quotientEquivOfIsCompl W hKW.isCompl).finiteDimensional
  let M : Submodule ℂ B := R ⊔ W
  have hM_fd : FiniteDimensional ℂ M := Submodule.finiteDimensional_sup R W
  have hMK_sup : M ⊔ K = ⊤ := by
    rw [sup_assoc, sup_comm W K, hKW.isCompl.sup_eq_top, sup_top_eq]
  -- Complement `M ⊓ K` inside `K` via Hahn–Banach.
  let I : Submodule ℂ K := M.comap K.subtype
  have hI_fd : FiniteDimensional ℂ I := by
    have hinj : Function.Injective
        ((K.subtype.domRestrict I).codRestrict M fun ⟨x, hx⟩ ↦ hx) :=
      fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : M ↦ (z : B)) h))
    exact FiniteDimensional.of_injective _ hinj
  have hI_compl : I.ClosedComplemented := Submodule.ClosedComplemented.of_finiteDimensional I
  obtain ⟨N', hIN'⟩ := hI_compl.exists_isTopCompl
  let N : Submodule ℂ B := N'.map K.subtype
  have hNK : N ≤ K := by
    rintro _ ⟨⟨x, hx⟩, _, rfl⟩
    exact hx
  have hN_closed : IsClosed (N : Set B) := by
    have hK_complete : CompleteSpace K := hK_closed.completeSpace_coe
    have hN'_closed : IsClosed (N' : Set K) := hIN'.isClosed'
    have heq : (N : Set B) = Subtype.val '' (N' : Set K) := rfl
    rw [heq]
    exact (Isometry.isClosedEmbedding
      (isometry_subtype_coe : Isometry (Subtype.val : K → B))).isClosedMap _ hN'_closed
  have hMN_disj : Disjoint M N := by
    rw [Submodule.disjoint_def]
    rintro x hxM ⟨⟨y, hyK⟩, hyN', rfl⟩
    have hyI : (⟨y, hyK⟩ : K) ∈ I := hxM
    have h0 : (⟨y, hyK⟩ : K) = 0 := Submodule.disjoint_def.1 hIN'.isCompl.disjoint _ hyI hyN'
    exact congrArg Subtype.val h0
  have hMN_codisj : Codisjoint M N := by
    rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hxMK : x ∈ M ⊔ K := by rw [hMK_sup]; trivial
    obtain ⟨m, hm, k, hk, rfl⟩ := Submodule.mem_sup.1 hxMK
    have hk_mem : (⟨k, hk⟩ : K) ∈ I ⊔ N' := by rw [hIN'.isCompl.sup_eq_top]; trivial
    obtain ⟨⟨a, haK⟩, haI, ⟨b, hbK⟩, hbN', hab⟩ := Submodule.mem_sup.1 hk_mem
    have hk_eq : k = a + b := (congrArg Subtype.val hab).symm
    rw [hk_eq, ← add_assoc]
    exact Submodule.add_mem_sup (M.add_mem hm haI) ⟨⟨b, hbK⟩, hbN', rfl⟩
  have hMN_compl : IsCompl M N := ⟨hMN_disj, hMN_codisj⟩
  have hM_closed : IsClosed (M : Set B) := M.isClosed_of_finiteDimensional
  have hMN_top : M.IsTopCompl N :=
    Submodule.IsCompl.isTopCompl_of_isClosed hMN_compl hM_closed hN_closed
  refine ⟨M, N, hM_fd, hMN_top, fun x _ ↦ Submodule.mem_sup_left ⟨x, rfl⟩, hNK⟩

end DirectSumDecomposition

/-! ### Canonical finite-rank trace and determinant and subspace independence -/

section TraceAndDetDefs

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- **Finite-rank trace on a complex normed space.** For `F : B →L[ℂ] B` with finite-dimensional
range (`(F : B →ₗ[ℂ] B).HasFiniteRange`), `finiteRankTrace F` is the trace of `F` restricted to
`LinearMap.range (F : B →ₗ[ℂ] B)`; otherwise it takes the totalized value `0`. -/
noncomputable def finiteRankTrace (F : B →L[ℂ] B) : ℂ := by
  classical
  exact if (F : B →ₗ[ℂ] B).HasFiniteRange then
    LinearMap.trace ℂ (LinearMap.range (F : B →ₗ[ℂ] B))
      ((F : B →ₗ[ℂ] B).restrict (p := LinearMap.range (F : B →ₗ[ℂ] B)) fun x _ ↦ ⟨x, rfl⟩)
  else 0

/-- Definitional unfolding of `ContinuousLinearMap.finiteRankTrace`. -/
theorem finiteRankTrace_def (F : B →L[ℂ] B) :
    finiteRankTrace F =
      @dite ℂ ((F : B →ₗ[ℂ] B).HasFiniteRange) (Classical.propDecidable _)
        (fun _ ↦ LinearMap.trace ℂ (LinearMap.range (F : B →ₗ[ℂ] B))
          ((F : B →ₗ[ℂ] B).restrict (p := LinearMap.range (F : B →ₗ[ℂ] B)) fun x _ ↦ ⟨x, rfl⟩))
        (fun _ ↦ 0) := by
  classical
  unfold finiteRankTrace
  split_ifs <;> rfl

/-- **Finite-rank determinant $\det(I + F)$ on a complex normed space.** For `F : B →L[ℂ] B` with
finite-dimensional range (`(F : B →ₗ[ℂ] B).HasFiniteRange`), `finiteRankDet F` is the determinant
of `1 + F` restricted to `LinearMap.range (F : B →ₗ[ℂ] B)`; otherwise it takes the totalized
value `0`. -/
noncomputable def finiteRankDet (F : B →L[ℂ] B) : ℂ := by
  classical
  exact if (F : B →ₗ[ℂ] B).HasFiniteRange then
    LinearMap.det ((1 + F : B →L[ℂ] B).toLinearMap.restrict
      (p := LinearMap.range (F : B →ₗ[ℂ] B)) fun x hx ↦ by
        simpa using Submodule.add_mem _ hx ⟨x, rfl⟩)
  else 0

/-- Definitional unfolding of `ContinuousLinearMap.finiteRankDet`. -/
theorem finiteRankDet_def (F : B →L[ℂ] B) :
    finiteRankDet F =
      @dite ℂ ((F : B →ₗ[ℂ] B).HasFiniteRange) (Classical.propDecidable _)
        (fun _ ↦ LinearMap.det ((1 + F : B →L[ℂ] B).toLinearMap.restrict
          (p := LinearMap.range (F : B →ₗ[ℂ] B)) fun x hx ↦ by
            simpa using Submodule.add_mem _ hx ⟨x, rfl⟩))
        (fun _ ↦ 0) := by
  classical
  unfold finiteRankDet
  split_ifs <;> rfl

/-- Subspace independence of `finiteRankTrace`: for any finite-dimensional subspace `M` containing
`range F`, `finiteRankTrace F` equals the trace of `F` restricted to `M`. -/
theorem finiteRankTrace_eq_trace_restrict {F : B →L[ℂ] B} {M : Submodule ℂ B}
    [FiniteDimensional ℂ M] (hM : LinearMap.range (F : B →ₗ[ℂ] B) ≤ M) :
    finiteRankTrace F =
      LinearMap.trace ℂ M ((F : B →ₗ[ℂ] B).restrict (p := M) fun x _ ↦ hM ⟨x, rfl⟩) := by
  have hR_fd : FiniteDimensional ℂ (LinearMap.range (F : B →ₗ[ℂ] B)) :=
    FiniteDimensional.of_injective (Submodule.inclusion hM) (Submodule.inclusion_injective hM)
  have hF : (F : B →ₗ[ℂ] B).HasFiniteRange := Module.Finite.iff_fg.1 hR_fd
  rw [finiteRankTrace_def, dite_eq_left hF]
  exact trace_restrict_eq_of_range_le le_rfl hM

/-- Subspace independence of `finiteRankDet`: for any finite-dimensional subspace `M` containing
`range F`, `finiteRankDet F` equals the determinant of `1 + F` restricted to `M`. -/
theorem finiteRankDet_eq_det_restrict {F : B →L[ℂ] B} {M : Submodule ℂ B}
    [FiniteDimensional ℂ M] (hM : LinearMap.range (F : B →ₗ[ℂ] B) ≤ M) :
    finiteRankDet F =
      LinearMap.det ((1 + F : B →L[ℂ] B).toLinearMap.restrict
        (p := M) fun x hx ↦ by simpa using M.add_mem hx (hM ⟨x, rfl⟩)) := by
  have hR_fd : FiniteDimensional ℂ (LinearMap.range (F : B →ₗ[ℂ] B)) :=
    FiniteDimensional.of_injective (Submodule.inclusion hM) (Submodule.inclusion_injective hM)
  have hF : (F : B →ₗ[ℂ] B).HasFiniteRange := Module.Finite.iff_fg.1 hR_fd
  rw [finiteRankDet_def, dite_eq_left hF]
  exact det_one_add_restrict_eq_of_range_le (T := (F : B →ₗ[ℂ] B)) le_rfl hM

/-- Decomposition independence of `finiteRankTrace`: for any algebraic direct-sum decomposition
`B = M ⊕ N` with `M` finite-dimensional and `F`-invariant and `N ≤ ker F`, `finiteRankTrace F`
equals the trace of `F|_M`. -/
theorem finiteRankTrace_eq_trace_of_isCompl {F : B →L[ℂ] B} {M N : Submodule ℂ B}
    [FiniteDimensional ℂ M] (hMN : IsCompl M N)
    (hM : ∀ x ∈ M, F x ∈ M) (hN : N ≤ LinearMap.ker (F : B →ₗ[ℂ] B)) :
    finiteRankTrace F = LinearMap.trace ℂ M ((F : B →ₗ[ℂ] B).restrict (p := M) hM) := by
  have hrange : LinearMap.range (F : B →ₗ[ℂ] B) ≤ M := range_le_of_isCompl_ker hMN hM hN
  exact finiteRankTrace_eq_trace_restrict hrange

/-- Decomposition independence of `finiteRankDet`: for any algebraic direct-sum decomposition
`B = M ⊕ N` with `M` finite-dimensional and `F`-invariant and `N ≤ ker F`, `finiteRankDet F`
equals the determinant of `(1 + F)|_M`. -/
theorem finiteRankDet_eq_det_of_isCompl {F : B →L[ℂ] B} {M N : Submodule ℂ B}
    [FiniteDimensional ℂ M] (hMN : IsCompl M N)
    (hM : ∀ x ∈ M, F x ∈ M) (hN : N ≤ LinearMap.ker (F : B →ₗ[ℂ] B)) :
    finiteRankDet F =
      LinearMap.det ((1 + F : B →L[ℂ] B).toLinearMap.restrict
        (p := M) fun x hx ↦ by simpa using M.add_mem hx (hM x hx)) := by
  have hrange : LinearMap.range (F : B →ₗ[ℂ] B) ≤ M := range_le_of_isCompl_ker hMN hM hN
  exact finiteRankDet_eq_det_restrict hrange

end TraceAndDetDefs

/-! ### Eigenvalue-root formulas via characteristic polynomials -/

section EigenvalueFormulas

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]

/-- `finiteRankTrace F` equals the sum of the roots of the characteristic polynomial of `F|_M`
for any finite-dimensional subspace `M` containing `range F`. -/
theorem finiteRankTrace_eq_sum_charpoly_roots {F : B →L[ℂ] B} {M : Submodule ℂ B}
    [FiniteDimensional ℂ M] (hM : LinearMap.range (F : B →ₗ[ℂ] B) ≤ M) :
    finiteRankTrace F =
      ((F : B →ₗ[ℂ] B).restrict (p := M) fun x _ ↦ hM ⟨x, rfl⟩).charpoly.roots.sum := by
  rw [finiteRankTrace_eq_trace_restrict hM]
  exact Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)

/-- Power-trace eigenvalue formula: for any `k : ℕ` and any finite-dimensional subspace `M`
containing `range F`, `finiteRankTrace (F ^ (k + 1))` equals the sum of `(k + 1)`-th powers of
the roots of the characteristic polynomial of `F|_M`. -/
theorem finiteRankTrace_pow_eq_sum_charpoly_roots_pow {F : B →L[ℂ] B} {M : Submodule ℂ B}
    [FiniteDimensional ℂ M] (hM : LinearMap.range (F : B →ₗ[ℂ] B) ≤ M) (k : ℕ) :
    finiteRankTrace (F ^ (k + 1)) =
      ((((F : B →ₗ[ℂ] B).restrict (p := M) fun x _ ↦ hM ⟨x, rfl⟩).charpoly.roots).map
        (· ^ (k + 1))).sum := by
  have hMpow : LinearMap.range ((F ^ (k + 1) : B →L[ℂ] B) : B →ₗ[ℂ] B) ≤ M := by
    rintro _ ⟨x, rfl⟩
    change (F ^ (k + 1)) x ∈ M
    rw [pow_succ', mul_apply_eq_comp]
    exact hM ⟨(F ^ k) x, rfl⟩
  rw [finiteRankTrace_eq_trace_restrict hMpow]
  have hres : (((F ^ (k + 1) : B →L[ℂ] B) : B →ₗ[ℂ] B).restrict (p := M)
      fun x _ ↦ hMpow ⟨x, rfl⟩) =
      ((F : B →ₗ[ℂ] B).restrict (p := M) fun x _ ↦ hM ⟨x, rfl⟩) ^ (k + 1) := by
    have hstep : ∀ m : ℕ, ∀ (hm : ∀ x ∈ M, ((F ^ m : B →L[ℂ] B) : B →ₗ[ℂ] B) x ∈ M),
        ((F ^ m : B →L[ℂ] B) : B →ₗ[ℂ] B).restrict (p := M) hm =
          ((F : B →ₗ[ℂ] B).restrict (p := M) fun x _ ↦ hM ⟨x, rfl⟩) ^ m := by
      intro m
      induction m with
      | zero => intro hm; ext ⟨x, _⟩; rfl
      | succ m ihm =>
        intro hm
        have hm' : ∀ x ∈ M, ((F ^ m : B →L[ℂ] B) : B →ₗ[ℂ] B) x ∈ M := by
          cases m with
          | zero => intro x hx; exact hx
          | succ m =>
            intro x _
            change (F ^ (m + 1)) x ∈ M
            rw [pow_succ', mul_apply_eq_comp]
            exact hM ⟨(F ^ m) x, rfl⟩
        ext ⟨x, hx⟩
        change (F ^ (m + 1)) x =
          ((((F : B →ₗ[ℂ] B).restrict (p := M) fun y _ ↦ hM ⟨y, rfl⟩) ^ (m + 1)) ⟨x, hx⟩ : B)
        rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
        change F ((F ^ m) x) = F ((((F : B →ₗ[ℂ] B).restrict (p := M) _) ^ m) ⟨x, hx⟩ : B)
        rw [← ihm hm']; rfl
    exact hstep (k + 1) _
  rw [hres]
  exact trace_pow_eq_sum_charpoly_roots_pow_aux (Module.finrank ℂ M) rfl _ (k + 1)

/-- Eigenvalue product formula for the finite-rank determinant: for any finite-dimensional
subspace `M` containing `range F`, `finiteRankDet F` equals the product of `1 + μ` over the
roots `μ` of the characteristic polynomial of `F|_M`. -/
theorem finiteRankDet_eq_prod_one_add_charpoly_roots {F : B →L[ℂ] B} {M : Submodule ℂ B}
    [FiniteDimensional ℂ M] (hM : LinearMap.range (F : B →ₗ[ℂ] B) ≤ M) :
    finiteRankDet F =
      ((((F : B →ₗ[ℂ] B).restrict (p := M) fun x _ ↦ hM ⟨x, rfl⟩).charpoly.roots).map
        (1 + ·)).prod := by
  rw [finiteRankDet_eq_det_restrict hM]
  have heq : ((1 + F : B →L[ℂ] B).toLinearMap.restrict (p := M) fun x hx ↦ by
      simpa using M.add_mem hx (hM ⟨x, rfl⟩)) =
      1 + ((F : B →ₗ[ℂ] B).restrict (p := M) fun x _ ↦ hM ⟨x, rfl⟩) := by
    ext ⟨x, _⟩; rfl
  rw [heq]
  exact det_one_add_eq_prod_one_add_charpoly_roots _

end EigenvalueFormulas

/-! ### Invertibility and fundamental algebraic properties -/

section AlgebraicProperties

variable {B B₁ B₂ : Type*}
  [NormedAddCommGroup B] [NormedSpace ℂ B]
  [NormedAddCommGroup B₁] [NormedSpace ℂ B₁]
  [NormedAddCommGroup B₂] [NormedSpace ℂ B₂]

/-- **Invertibility criterion for finite-rank perturbations.** On a complex Banach space, for a
bounded finite-rank operator `F`, `1 + F` is invertible in `B →L[ℂ] B` if and only if
`finiteRankDet F ≠ 0`. -/
theorem isUnit_one_add_iff_finiteRankDet_ne_zero [CompleteSpace B]
    {F : B →L[ℂ] B} (hF : (F : B →ₗ[ℂ] B).HasFiniteRange) :
    IsUnit (1 + F) ↔ finiteRankDet F ≠ 0 := by
  have hR_fd : FiniteDimensional ℂ (LinearMap.range (F : B →ₗ[ℂ] B)) :=
    Module.Finite.iff_fg.2 hF
  let R : Submodule ℂ B := LinearMap.range (F : B →ₗ[ℂ] B)
  let T : R →ₗ[ℂ] R := (1 + F : B →L[ℂ] B).toLinearMap.restrict
    (p := R) fun x hx ↦ by simpa using R.add_mem hx ⟨x, rfl⟩
  have hdet : finiteRankDet F = LinearMap.det T := finiteRankDet_eq_det_restrict le_rfl
  rw [hdet]
  constructor
  · rintro ⟨u, hu⟩ h0
    have hker_ne : LinearMap.ker T ≠ ⊥ := LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0
    obtain ⟨⟨v, hvR⟩, hv_mem, hv_ne⟩ := (Submodule.ne_bot_iff _).1 hker_ne
    have h1Fv : (1 + F) v = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hv_mem)
    have hv0 : v = 0 := by
      have hmul : (u.inv * (1 + F)) v = 0 := by
        rw [mul_apply_eq_comp, h1Fv, map_zero]
      rw [← hu] at hmul
      change (u.inv * u.val) v = 0 at hmul
      rw [u.inv_val, one_apply_eq_self] at hmul
      exact hmul
    exact hv_ne (Subtype.ext hv0)
  · intro hne
    have hT_inj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot]
      by_contra hker
      exact hne (LinearMap.det_eq_zero_iff_ker_ne_bot.2 hker)
    have hinj_lm : Function.Injective ((1 + F : B →L[ℂ] B) : B →ₗ[ℂ] B) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      have hx1 : x + F x = 0 := by simpa using hx
      have hxR : x ∈ R := by
        have : x = -F x := eq_neg_of_add_eq_zero_left hx1
        rw [this]
        exact R.neg_mem ⟨x, rfl⟩
      have hTx : T ⟨x, hxR⟩ = T 0 := Subtype.ext (by simpa [T] using hx1)
      exact congrArg Subtype.val (hT_inj hTx)
    have hsurj_lm : Function.Surjective ((1 + F : B →L[ℂ] B) : B →ₗ[ℂ] B) :=
      hF.injective_one_add_iff_surjective.1 hinj_lm
    let e : B ≃L[ℂ] B := ContinuousLinearEquiv.ofBijective (1 + F)
      (LinearMap.ker_eq_bot.2 hinj_lm) (LinearMap.range_eq_top.2 hsurj_lm)
    refine ⟨⟨e.toContinuousLinearMap, e.symm.toContinuousLinearMap, ?_, ?_⟩, rfl⟩
    · ext x; exact e.apply_symm_apply x
    · ext x; exact e.symm_apply_apply x

/-- The finite-rank trace of the zero operator is `0`. -/
@[simp]
theorem finiteRankTrace_zero : finiteRankTrace (0 : B →L[ℂ] B) = 0 := by
  have hle : LinearMap.range ((0 : B →L[ℂ] B) : B →ₗ[ℂ] B) ≤ (⊥ : Submodule ℂ B) := by simp
  rw [finiteRankTrace_eq_trace_restrict hle]
  have h0 : (((0 : B →L[ℂ] B) : B →ₗ[ℂ] B).restrict (p := (⊥ : Submodule ℂ B))
      fun x _ ↦ hle ⟨x, rfl⟩) = 0 := by
    ext ⟨x, _⟩
  rw [h0, map_zero]

/-- Linearity of `finiteRankTrace`: additivity on finite-rank operators. -/
theorem finiteRankTrace_add {A C : B →L[ℂ] B}
    (hA : (A : B →ₗ[ℂ] B).HasFiniteRange) (hC : (C : B →ₗ[ℂ] B).HasFiniteRange) :
    finiteRankTrace (A + C) = finiteRankTrace A + finiteRankTrace C := by
  have : FiniteDimensional ℂ (LinearMap.range (A : B →ₗ[ℂ] B)) := Module.Finite.iff_fg.2 hA
  have : FiniteDimensional ℂ (LinearMap.range (C : B →ₗ[ℂ] B)) := Module.Finite.iff_fg.2 hC
  let M : Submodule ℂ B := LinearMap.range (A : B →ₗ[ℂ] B) ⊔ LinearMap.range (C : B →ₗ[ℂ] B)
  have : FiniteDimensional ℂ M := Submodule.finiteDimensional_sup _ _
  have hAM : LinearMap.range (A : B →ₗ[ℂ] B) ≤ M := le_sup_left
  have hCM : LinearMap.range (C : B →ₗ[ℂ] B) ≤ M := le_sup_right
  have hACM : LinearMap.range ((A + C : B →L[ℂ] B) : B →ₗ[ℂ] B) ≤ M := by
    rintro _ ⟨x, rfl⟩
    exact M.add_mem (hAM ⟨x, rfl⟩) (hCM ⟨x, rfl⟩)
  rw [finiteRankTrace_eq_trace_restrict hACM, finiteRankTrace_eq_trace_restrict hAM,
    finiteRankTrace_eq_trace_restrict hCM, ← map_add]
  congr 1

/-- Linearity of `finiteRankTrace`: scalar multiplication on finite-rank operators. -/
theorem finiteRankTrace_smul (c : ℂ) {F : B →L[ℂ] B}
    (hF : (F : B →ₗ[ℂ] B).HasFiniteRange) :
    finiteRankTrace (c • F) = c * finiteRankTrace F := by
  let R : Submodule ℂ B := LinearMap.range (F : B →ₗ[ℂ] B)
  have : FiniteDimensional ℂ R := Module.Finite.iff_fg.2 hF
  have hcM : LinearMap.range ((c • F : B →L[ℂ] B) : B →ₗ[ℂ] B) ≤ R := by
    rintro _ ⟨x, rfl⟩
    exact R.smul_mem c ⟨x, rfl⟩
  rw [finiteRankTrace_eq_trace_restrict hcM, finiteRankTrace_eq_trace_restrict (M := R) le_rfl]
  have hres : (((c • F : B →L[ℂ] B) : B →ₗ[ℂ] B).restrict (p := R) fun x _ ↦ hcM ⟨x, rfl⟩) =
      c • ((F : B →ₗ[ℂ] B).restrict (p := R) fun x _ ↦ LinearMap.mem_range_self _ x) := by
    ext ⟨x, _⟩; rfl
  rw [hres, map_smul, smul_eq_mul]

/-- Negation formula for `finiteRankTrace`. -/
theorem finiteRankTrace_neg {F : B →L[ℂ] B} (hF : (F : B →ₗ[ℂ] B).HasFiniteRange) :
    finiteRankTrace (-F) = -finiteRankTrace F := by
  simpa using finiteRankTrace_smul (-1 : ℂ) hF

/-- Subtraction formula for `finiteRankTrace`. -/
theorem finiteRankTrace_sub {A C : B →L[ℂ] B}
    (hA : (A : B →ₗ[ℂ] B).HasFiniteRange) (hC : (C : B →ₗ[ℂ] B).HasFiniteRange) :
    finiteRankTrace (A - C) = finiteRankTrace A - finiteRankTrace C := by
  have hCn : ((-C : B →L[ℂ] B) : B →ₗ[ℂ] B).HasFiniteRange :=
    (LinearMap.isFiniteRank_iff_hasFiniteRange.1
      (LinearMap.HasFiniteRange.isFiniteRank hC).neg)
  rw [sub_eq_add_neg, finiteRankTrace_add hA hCn, finiteRankTrace_neg hC, sub_eq_add_neg]

private lemma finiteRankTrace_mul_comm_of_left {A C : B →L[ℂ] B}
    (hA : (A : B →ₗ[ℂ] B).HasFiniteRange) :
    finiteRankTrace (A * C) = finiteRankTrace (C * A) := by
  let R₁ : Submodule ℂ B := LinearMap.range (A : B →ₗ[ℂ] B)
  have : FiniteDimensional ℂ R₁ := Module.Finite.iff_fg.2 hA
  let R₂ : Submodule ℂ B := R₁.map (C : B →ₗ[ℂ] B)
  have : FiniteDimensional ℂ R₂ :=
    Module.Finite.of_surjective
      (((C : B →ₗ[ℂ] B).comp R₁.subtype).codRestrict R₂ fun x ↦ ⟨x.1, x.2, rfl⟩)
      (fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩)
  let M : Submodule ℂ B := R₁ ⊔ R₂
  have : FiniteDimensional ℂ M := Submodule.finiteDimensional_sup R₁ R₂
  have hAC_R₁ : LinearMap.range ((A * C : B →L[ℂ] B) : B →ₗ[ℂ] B) ≤ R₁ := by
    rintro _ ⟨x, rfl⟩; exact ⟨C x, rfl⟩
  have hCA : LinearMap.range ((C * A : B →L[ℂ] B) : B →ₗ[ℂ] B) ≤ M := by
    rintro _ ⟨x, rfl⟩
    exact le_sup_right (a := R₁) (b := R₂) ⟨A x, ⟨x, rfl⟩, rfl⟩
  rw [finiteRankTrace_eq_trace_restrict hAC_R₁, finiteRankTrace_eq_trace_restrict hCA]
  let f : M →ₗ[ℂ] R₁ := ((A : B →ₗ[ℂ] B).comp M.subtype).codRestrict R₁ fun x ↦ ⟨x.1, rfl⟩
  let g : R₁ →ₗ[ℂ] M := ((C : B →ₗ[ℂ] B).comp R₁.subtype).codRestrict M fun x ↦
    le_sup_right (a := R₁) (b := R₂) ⟨x.1, x.2, rfl⟩
  have hCA_eq : (((C * A : B →L[ℂ] B) : B →ₗ[ℂ] B).restrict (p := M)
      fun x _ ↦ hCA ⟨x, rfl⟩) = g ∘ₗ f := by
    ext ⟨x, _⟩; rfl
  have hAC_eq : (((A * C : B →L[ℂ] B) : B →ₗ[ℂ] B).restrict (p := R₁)
      fun x _ ↦ hAC_R₁ ⟨x, rfl⟩) = f ∘ₗ g := by
    ext ⟨x, _⟩; rfl
  rw [hAC_eq, hCA_eq]
  exact LinearMap.trace_comp_comm' g f

/-- Cyclicity of `finiteRankTrace`: if either `A` or `C` has finite-dimensional range, then
`finiteRankTrace (A * C) = finiteRankTrace (C * A)`. -/
theorem finiteRankTrace_mul_comm {A C : B →L[ℂ] B}
    (h : (A : B →ₗ[ℂ] B).HasFiniteRange ∨ (C : B →ₗ[ℂ] B).HasFiniteRange) :
    finiteRankTrace (A * C) = finiteRankTrace (C * A) := by
  rcases h with hA | hC
  · exact finiteRankTrace_mul_comm_of_left hA
  · exact (finiteRankTrace_mul_comm_of_left hC).symm

/-- The finite-rank determinant of the zero operator is `1`. -/
@[simp]
theorem finiteRankDet_zero : finiteRankDet (0 : B →L[ℂ] B) = 1 := by
  have hle : LinearMap.range ((0 : B →L[ℂ] B) : B →ₗ[ℂ] B) ≤ (⊥ : Submodule ℂ B) := by simp
  rw [finiteRankDet_eq_det_restrict hle]
  have h1 : ((1 + (0 : B →L[ℂ] B) : B →L[ℂ] B).toLinearMap.restrict (p := (⊥ : Submodule ℂ B))
      fun x hx ↦ by
        change x + (0 : B →L[ℂ] B) x ∈ (⊥ : Submodule ℂ B)
        simpa using hx) = 1 := by
    ext ⟨x, hx⟩
  rw [h1, map_one]

/-- Multiplicativity of `finiteRankDet`: for bounded finite-rank operators `A, C`,
`det((I + A)(I + C)) = det(I + A) det(I + C)`. -/
theorem finiteRankDet_mul_formula {A C : B →L[ℂ] B}
    (hA : (A : B →ₗ[ℂ] B).HasFiniteRange) (hC : (C : B →ₗ[ℂ] B).HasFiniteRange) :
    finiteRankDet (A + C + A * C) = finiteRankDet A * finiteRankDet C := by
  have : FiniteDimensional ℂ (LinearMap.range (A : B →ₗ[ℂ] B)) := Module.Finite.iff_fg.2 hA
  have : FiniteDimensional ℂ (LinearMap.range (C : B →ₗ[ℂ] B)) := Module.Finite.iff_fg.2 hC
  let M : Submodule ℂ B := LinearMap.range (A : B →ₗ[ℂ] B) ⊔ LinearMap.range (C : B →ₗ[ℂ] B)
  have : FiniteDimensional ℂ M := Submodule.finiteDimensional_sup _ _
  have hAM : LinearMap.range (A : B →ₗ[ℂ] B) ≤ M := le_sup_left
  have hCM : LinearMap.range (C : B →ₗ[ℂ] B) ≤ M := le_sup_right
  have hACM : LinearMap.range ((A + C + A * C : B →L[ℂ] B) : B →ₗ[ℂ] B) ≤ M := by
    rintro _ ⟨x, rfl⟩
    exact M.add_mem (M.add_mem (hAM ⟨x, rfl⟩) (hCM ⟨x, rfl⟩)) (hAM ⟨C x, rfl⟩)
  rw [finiteRankDet_eq_det_restrict hACM, finiteRankDet_eq_det_restrict hAM,
    finiteRankDet_eq_det_restrict hCM, ← LinearMap.det_comp]
  congr 1
  ext ⟨x, hx⟩
  change x + (A x + C x + A (C x)) = (x + C x) + A (x + C x)
  rw [map_add]
  abel

private lemma finiteRankDet_mul_comm_of_left {A C : B →L[ℂ] B}
    (hA : (A : B →ₗ[ℂ] B).HasFiniteRange) :
    finiteRankDet (A * C) = finiteRankDet (C * A) := by
  let R₁ : Submodule ℂ B := LinearMap.range (A : B →ₗ[ℂ] B)
  have : FiniteDimensional ℂ R₁ := Module.Finite.iff_fg.2 hA
  let R₂ : Submodule ℂ B := R₁.map (C : B →ₗ[ℂ] B)
  have : FiniteDimensional ℂ R₂ :=
    Module.Finite.of_surjective
      (((C : B →ₗ[ℂ] B).comp R₁.subtype).codRestrict R₂ fun x ↦ ⟨x.1, x.2, rfl⟩)
      (fun ⟨_, x, hx, hy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hy⟩)
  let M : Submodule ℂ B := R₁ ⊔ R₂
  have : FiniteDimensional ℂ M := Submodule.finiteDimensional_sup R₁ R₂
  have hAC_R₁ : LinearMap.range ((A * C : B →L[ℂ] B) : B →ₗ[ℂ] B) ≤ R₁ := by
    rintro _ ⟨x, rfl⟩; exact ⟨C x, rfl⟩
  have hCA_M : LinearMap.range ((C * A : B →L[ℂ] B) : B →ₗ[ℂ] B) ≤ M := by
    rintro _ ⟨x, rfl⟩; exact le_sup_right (a := R₁) (b := R₂) ⟨A x, ⟨x, rfl⟩, rfl⟩
  rw [finiteRankDet_eq_det_restrict hAC_R₁, finiteRankDet_eq_det_restrict hCA_M]
  let f : M →ₗ[ℂ] R₁ := ((A : B →ₗ[ℂ] B).comp M.subtype).codRestrict R₁ fun x ↦ ⟨x.1, rfl⟩
  let g : R₁ →ₗ[ℂ] M := ((C : B →ₗ[ℂ] B).comp R₁.subtype).codRestrict M fun x ↦
    le_sup_right (a := R₁) (b := R₂) ⟨x.1, x.2, rfl⟩
  let b₁ := Module.finBasis ℂ R₁
  let bM := Module.finBasis ℂ M
  let Xmat := LinearMap.toMatrix bM b₁ f
  let Ymat := LinearMap.toMatrix b₁ bM g
  have h1 : ((1 + A * C : B →L[ℂ] B).toLinearMap.restrict (p := R₁) fun x hx ↦ by
      simpa using R₁.add_mem hx (hAC_R₁ ⟨x, rfl⟩)) = 1 + f ∘ₗ g := by
    ext ⟨x, _⟩; rfl
  have h2 : ((1 + C * A : B →L[ℂ] B).toLinearMap.restrict (p := M) fun x hx ↦ by
      simpa using M.add_mem hx (hCA_M ⟨x, rfl⟩)) = 1 + g ∘ₗ f := by
    ext ⟨x, _⟩; rfl
  rw [h1, h2, ← LinearMap.det_toMatrix b₁, ← LinearMap.det_toMatrix bM,
    map_add, map_add, LinearMap.toMatrix_one, LinearMap.toMatrix_one,
    LinearMap.toMatrix_comp b₁ bM b₁ f g, LinearMap.toMatrix_comp bM b₁ bM g f]
  exact Matrix.det_one_add_mul_comm Xmat Ymat

/-- Sylvester–Weinstein–Aronszajn commutativity for `finiteRankDet`: if either `A` or `C` has
finite-dimensional range, then `finiteRankDet (A * C) = finiteRankDet (C * A)`. -/
theorem finiteRankDet_mul_comm {A C : B →L[ℂ] B}
    (h : (A : B →ₗ[ℂ] B).HasFiniteRange ∨ (C : B →ₗ[ℂ] B).HasFiniteRange) :
    finiteRankDet (A * C) = finiteRankDet (C * A) := by
  rcases h with hA | hC
  · exact finiteRankDet_mul_comm_of_left hA
  · exact (finiteRankDet_mul_comm_of_left hC).symm

/-- Conjugation invariance of `finiteRankTrace` under a continuous linear equivalence
`e : B₁ ≃L[ℂ] B₂`. -/
theorem finiteRankTrace_conj (e : B₁ ≃L[ℂ] B₂) (F : B₁ →L[ℂ] B₁) :
    finiteRankTrace ((e : B₁ →L[ℂ] B₂).comp (F.comp (e.symm : B₂ →L[ℂ] B₁))) =
      finiteRankTrace F := by
  let G : B₂ →L[ℂ] B₂ := (e : B₁ →L[ℂ] B₂).comp (F.comp (e.symm : B₂ →L[ℂ] B₁))
  let RF : Submodule ℂ B₁ := LinearMap.range (F : B₁ →ₗ[ℂ] B₁)
  let RG : Submodule ℂ B₂ := LinearMap.range (G : B₂ →ₗ[ℂ] B₂)
  have hrange : RG = RF.map e.toLinearMap := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨F (e.symm x), ⟨e.symm x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, by simp [G]⟩
  let eR : RF ≃ₗ[ℂ] RG := (e.toLinearEquiv.submoduleMap RF).trans (LinearEquiv.ofEq _ _ hrange.symm)
  by_cases hF : (F : B₁ →ₗ[ℂ] B₁).HasFiniteRange
  · have : FiniteDimensional ℂ RF := Module.Finite.iff_fg.2 hF
    have : FiniteDimensional ℂ RG := eR.finiteDimensional
    rw [finiteRankTrace_eq_trace_restrict (M := RG) le_rfl,
      finiteRankTrace_eq_trace_restrict (M := RF) le_rfl]
    have hconj : eR.conj ((F : B₁ →ₗ[ℂ] B₁).restrict (p := RF)
        fun x _ ↦ LinearMap.mem_range_self _ x) =
        ((G : B₂ →ₗ[ℂ] B₂).restrict (p := RG) fun x _ ↦ LinearMap.mem_range_self _ x) := by
      ext ⟨y, hy⟩
      change e (F (e.symm y)) = G y
      rfl
    rw [← hconj, LinearMap.trace_conj']
  · have hG : ¬(G : B₂ →ₗ[ℂ] B₂).HasFiniteRange := by
      intro hG
      have : FiniteDimensional ℂ RG := Module.Finite.iff_fg.2 hG
      exact hF (Module.Finite.iff_fg.1 eR.symm.finiteDimensional)
    rw [finiteRankTrace_def, dite_eq_right hG, finiteRankTrace_def, dite_eq_right hF]

/-- Conjugation invariance of `finiteRankDet` under a continuous linear equivalence
`e : B₁ ≃L[ℂ] B₂`. -/
theorem finiteRankDet_conj (e : B₁ ≃L[ℂ] B₂) (F : B₁ →L[ℂ] B₁) :
    finiteRankDet ((e : B₁ →L[ℂ] B₂).comp (F.comp (e.symm : B₂ →L[ℂ] B₁))) =
      finiteRankDet F := by
  let G : B₂ →L[ℂ] B₂ := (e : B₁ →L[ℂ] B₂).comp (F.comp (e.symm : B₂ →L[ℂ] B₁))
  let RF : Submodule ℂ B₁ := LinearMap.range (F : B₁ →ₗ[ℂ] B₁)
  let RG : Submodule ℂ B₂ := LinearMap.range (G : B₂ →ₗ[ℂ] B₂)
  have hrange : RG = RF.map e.toLinearMap := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨F (e.symm x), ⟨e.symm x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, by simp [G]⟩
  let eR : RF ≃ₗ[ℂ] RG := (e.toLinearEquiv.submoduleMap RF).trans (LinearEquiv.ofEq _ _ hrange.symm)
  by_cases hF : (F : B₁ →ₗ[ℂ] B₁).HasFiniteRange
  · have : FiniteDimensional ℂ RF := Module.Finite.iff_fg.2 hF
    have : FiniteDimensional ℂ RG := eR.finiteDimensional
    rw [finiteRankDet_eq_det_restrict (M := RG) le_rfl,
      finiteRankDet_eq_det_restrict (M := RF) le_rfl]
    have hinvF : ∀ x ∈ RF, (1 + F : B₁ →L[ℂ] B₁).toLinearMap x ∈ RF := fun x hx ↦ by
      change x + F x ∈ RF; exact RF.add_mem hx ⟨x, rfl⟩
    have hinvG : ∀ x ∈ RG, (1 + G : B₂ →L[ℂ] B₂).toLinearMap x ∈ RG := fun x hx ↦ by
      change x + G x ∈ RG; exact RG.add_mem hx ⟨x, rfl⟩
    have hconj : ((eR : RF →ₗ[ℂ] RG) ∘ₗ ((1 + F : B₁ →L[ℂ] B₁).toLinearMap.restrict hinvF) ∘ₗ
        (eR.symm : RG →ₗ[ℂ] RF)) = ((1 + G : B₂ →L[ℂ] B₂).toLinearMap.restrict hinvG) := by
      ext ⟨y, hy⟩
      change e (e.symm y + F (e.symm y)) = y + G y
      rw [map_add, e.apply_symm_apply]; rfl
    rw [← hconj, LinearMap.det_conj]
  · have hG : ¬(G : B₂ →ₗ[ℂ] B₂).HasFiniteRange := by
      intro hG
      have : FiniteDimensional ℂ RG := Module.Finite.iff_fg.2 hG
      exact hF (Module.Finite.iff_fg.1 eR.symm.finiteDimensional)
    rw [finiteRankDet_def, dite_eq_right hG, finiteRankDet_def, dite_eq_right hF]

/-- Trace of a rank-one operator `φ.smulRight v` (`x ↦ φ x • v`) equals `φ v`. -/
@[simp]
theorem finiteRankTrace_smulRight (φ : StrongDual ℂ B) (v : B) :
    finiteRankTrace (φ.smulRight v) = φ v := by
  let M : Submodule ℂ B := Submodule.span ℂ {v}
  have : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton v)
  have hM : LinearMap.range ((φ.smulRight v : B →L[ℂ] B) : B →ₗ[ℂ] B) ≤ M := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.smul_mem M (φ x) (Submodule.mem_span_singleton_self v)
  rw [finiteRankTrace_eq_trace_restrict hM]
  have hres : (((φ.smulRight v : B →L[ℂ] B) : B →ₗ[ℂ] B).restrict (p := M)
      fun x _ ↦ hM ⟨x, rfl⟩) =
      ((φ : B →ₗ[ℂ] ℂ).comp M.subtype).smulRight ⟨v, Submodule.mem_span_singleton_self v⟩ := by
    ext ⟨x, _⟩; rfl
  rw [hres, LinearMap.trace_smulRight]
  rfl

/-- Determinant of `1 + φ.smulRight v` equals `1 + φ v`. -/
@[simp]
theorem finiteRankDet_smulRight (φ : StrongDual ℂ B) (v : B) :
    finiteRankDet (φ.smulRight v) = 1 + φ v := by
  by_cases hv : v = 0
  · subst hv
    have h0 : φ.smulRight (0 : B) = 0 := by ext x; simp
    rw [h0, finiteRankDet_zero, map_zero, add_zero]
  · let M : Submodule ℂ B := Submodule.span ℂ {v}
    have : FiniteDimensional ℂ M := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton v)
    have hM : LinearMap.range ((φ.smulRight v : B →L[ℂ] B) : B →ₗ[ℂ] B) ≤ M := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.smul_mem M (φ x) (Submodule.mem_span_singleton_self v)
    rw [finiteRankDet_eq_det_restrict hM]
    let e : ℂ ≃ₗ[ℂ] M := LinearEquiv.toSpanNonzeroSingleton ℂ B v hv
    have hconj : ((e : ℂ →ₗ[ℂ] M) ∘ₗ LinearMap.mulLeft ℂ (1 + φ v) ∘ₗ (e.symm : M →ₗ[ℂ] ℂ)) =
        ((1 + φ.smulRight v : B →L[ℂ] B).toLinearMap.restrict (p := M) fun x hx ↦ by
          simpa using M.add_mem hx (hM ⟨x, rfl⟩)) := by
      ext ⟨x, hx⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have hsymm : e.symm ⟨c • v, hx⟩ = c := by
        apply e.injective
        rw [e.apply_symm_apply]
        rfl
      change ((1 + φ v) * e.symm ⟨c • v, hx⟩) • v = c • v + φ (c • v) • v
      rw [hsymm, map_smul, smul_eq_mul, add_mul, one_mul, add_smul, mul_comm (φ v) c]
    rw [← hconj, LinearMap.det_conj, LinearMap.det_mulLeft]

/-- Trace of a finite sum of rank-one operators `∑ i ∈ s, (φ i).smulRight (v i)` equals
`∑ i ∈ s, φ i (v i)`. -/
theorem finiteRankTrace_sum_smulRight {ι : Type*} (s : Finset ι)
    (φ : ι → StrongDual ℂ B) (v : ι → B) :
    finiteRankTrace (∑ i ∈ s, (φ i).smulRight (v i)) = ∑ i ∈ s, φ i (v i) := by
  classical
  have hFR (i : ι) : (((φ i).smulRight (v i) : B →L[ℂ] B) : B →ₗ[ℂ] B).HasFiniteRange := by
    have : FiniteDimensional ℂ (Submodule.span ℂ {v i}) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_singleton (v i))
    have hle : LinearMap.range (((φ i).smulRight (v i) : B →L[ℂ] B) : B →ₗ[ℂ] B) ≤
        Submodule.span ℂ {v i} := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.smul_mem _ (φ i x) (Submodule.mem_span_singleton_self (v i))
    exact Module.Finite.iff_fg.1
      (FiniteDimensional.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle))
  have hFR_sum : ∀ t : Finset ι,
      (((∑ i ∈ t, (φ i).smulRight (v i) : B →L[ℂ] B) : B →ₗ[ℂ] B)).HasFiniteRange := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, ContinuousLinearMap.toLinearMap_zero]
      exact LinearMap.HasFiniteRange.zero
    | insert a t hat iht =>
      rw [Finset.sum_insert hat, ContinuousLinearMap.toLinearMap_add]
      exact LinearMap.isFiniteRank_iff_hasFiniteRange.1
        ((LinearMap.HasFiniteRange.isFiniteRank (hFR a)).add
          (LinearMap.HasFiniteRange.isFiniteRank iht))
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat iht =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat,
      finiteRankTrace_add (hFR a) (hFR_sum t), finiteRankTrace_smulRight, iht]

end AlgebraicProperties

end ContinuousLinearMap
