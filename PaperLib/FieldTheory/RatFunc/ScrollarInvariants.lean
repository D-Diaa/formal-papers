module

public import PaperLib.FieldTheory.RatFunc.ReducedBasis

import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree

/-!
# Reduced-Basis Recognition, Scrollar Invariants, Sum Formula, and Maroni Bound

Recognition criteria for Hess reduced bases, function-field scrollar invariants for finite
separable extensions $L / k(X)$ over an exact constant field, the Riemann–Roch sum formula
$\sum e_i = g + d - 1$, Maroni's bound $d \cdot e_i \le 2 g + 2 d - 2$, and non-vacuity and
non-tautology witnesses on $k(X) / k(X)$.

## Main declarations

- `RatFunc.isReducedBasis_of_sum_eq_neg_degree`,
  `RatFunc.isReducedBasis_of_linearIndependent_mod_invX`: recognition criteria for Hess reduced
  bases via degree sums and modulo-$X^{-1}$ linear independence.
- `RatFunc.scrollarInvariants`, `RatFunc.scrollarInvariants_def`,
  `RatFunc.count_zero_subspaceScrollarInvariants_top`, `RatFunc.cons_zero_scrollarInvariants`,
  `RatFunc.card_scrollarInvariants`, `RatFunc.one_le_of_mem_scrollarInvariants`: function-field
  scrollar invariants over an exact constant field and positivity.
- `RatFunc.exists_isReducedBasis_top_apply_zero_eq_one`,
  `RatFunc.sum_scrollarInvariants`, `RatFunc.maroni_bound`: normalized Hess reduced basis with
  first vector $1$, Riemann–Roch sum formula $\sum e_i = g + d - 1$, and Maroni's bound
  $d \cdot e_i \le 2 g + 2 d - 2$.
- `RatFunc.exists_isReducedBasis_ratFunc_self`,
  `RatFunc.exists_not_isReducedBasis_ratFunc_self`: positive non-vacuity and negative
  non-tautology witnesses on $k(X) / k(X)$.
-/

@[expose] public section

namespace RatFunc

open scoped Polynomial
open TauCeti

private lemma inftyValuation_subring_eq_integers (k : Type*) [Field k]
    [DecidableEq (RatFunc k)] :
    (RatFunc.inftyValuation k).valuationSubring = (Place.infty k).integers := by
  ext f; rw [Place.mem_integers_iff, Valuation.mem_valuationSubring_iff, Place.valuation_infty]

private lemma mem_inftyValuation_subring_iff {k : Type*} [Field k] [DecidableEq (RatFunc k)]
    (f : RatFunc k) :
    f ∈ (RatFunc.inftyValuation k).valuationSubring ↔ f.intDegree ≤ 0 := by
  rw [Valuation.mem_valuationSubring_iff, RatFunc.inftyValuation_apply]
  rcases eq_or_ne f 0 with rfl | hf
  · simp [RatFunc.inftyValuationDef]
  · rw [RatFunc.inftyValuation_of_ne_zero k hf, ← WithZero.exp_zero, WithZero.exp_le_exp]

private lemma isFunctionField_of_finite (k L : Type*) [Field k] [Field L]
    [Algebra k L] [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L]
    [FiniteDimensional (RatFunc k) L] : IsFunctionField k L :=
  (IsFunctionField.ratFunc k).finite_extension

private lemma degree_conorm_infty_eq (k L : Type*) [Field k] [Field L]
    [Algebra k L] [Algebra (RatFunc k) L] [IsScalarTower k (RatFunc k) L]
    [FiniteDimensional (RatFunc k) L] :
    Divisor.degree (Divisor.conorm k L
      (AlgebraicGeometry.WeilDivisor.ofPoint (Place.infty k))) =
      (Module.finrank (RatFunc k) L : ℤ) := by
  have h := Divisor.finrank_mul_degree_conorm k L (IsFunctionField.ratFunc k)
    (AlgebraicGeometry.WeilDivisor.ofPoint (Place.infty k))
  rw [Module.finrank_self, Nat.cast_one, one_mul, Divisor.degree_ofPoint, Place.degree_infty,
    Nat.cast_one, mul_one] at h; exact h

section RecognitionCriteria

private lemma span_range_eq_of_matrix_isUnit_det {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {n : ℕ} {u u' : Fin n → V} {A : Matrix (Fin n) (Fin n) R}
    (hA : ∀ j, u' j = ∑ i, A i j • u i) (hdet : IsUnit A.det) :
    Submodule.span R (Set.range u') = Submodule.span R (Set.range u) := by
  classical
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j, rfl⟩; rw [hA j]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨d, hd⟩ := hdet
    let B : Matrix (Fin n) (Fin n) R := (↑d⁻¹ : R) • A.adjugate
    have hAB : A * B = 1 := by
      dsimp only [B]; rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, ← hd, Units.inv_mul,
        one_smul]
    rintro _ ⟨i, rfl⟩
    have hsum : ∑ j, B j i • u' j = u i := by
      simp_rw [hA, Finset.smul_sum, smul_smul, mul_comm (B _ i)]; rw [Finset.sum_comm]
      have hinner (l) : ∑ j, (A l j * B j i) • u l =
          (1 : Matrix (Fin n) (Fin n) R) l i • u l := by
        rw [← Finset.sum_smul, ← Matrix.mul_apply, hAB]
      simp [hinner, Matrix.one_apply]
    exact hsum ▸ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private lemma isUnit_polynomial_of_natDegree_eq_zero {k : Type*} [Field k] {p : k[X]}
    (hp0 : p ≠ 0) (hdeg : p.natDegree = 0) : IsUnit p := by
  have heq := Polynomial.eq_C_of_natDegree_eq_zero hdeg
  have hc0 : p.coeff 0 ≠ 0 := fun h ↦ hp0 (by rw [heq, h, map_zero])
  rw [heq]; exact (IsUnit.mk0 (p.coeff 0) hc0).map Polynomial.C

private lemma isUnit_inftySubring_of_intDegree_eq_zero_aux {k : Type*} [Field k]
    [DecidableEq (RatFunc k)] {x : (RatFunc.inftyValuation k).valuationSubring}
    (hx0 : (x : RatFunc k) ≠ 0) (hdeg : (x : RatFunc k).intDegree = 0) : IsUnit x :=
  isUnit_iff_exists_inv.mpr ⟨⟨(x : RatFunc k)⁻¹, by
    rw [mem_inftyValuation_subring_iff, RatFunc.intDegree_inv, hdeg, neg_zero]⟩,
    Subtype.ext (mul_inv_cancel₀ hx0)⟩

private noncomputable def evalInfty (k : Type*) [Field k] [DecidableEq (RatFunc k)] :
    (RatFunc.inftyValuation k).valuationSubring →+* k :=
  ((Place.inftyResidueFieldEquiv k).symm.toRingHom.comp
    (IsLocalRing.residue (Place.infty k).integers)).comp
      (RingEquiv.subringCongr (congrArg ValuationSubring.toSubring
        (inftyValuation_subring_eq_integers k))).toRingHom

private lemma evalInfty_algebraMap {k : Type*} [Field k] [DecidableEq (RatFunc k)] (c : k) :
    evalInfty k (algebraMap k (RatFunc.inftyValuation k).valuationSubring c) = c := by
  change (Place.inftyResidueFieldEquiv k).symm (algebraMap k (Place.infty k).ResidueField c) = c
  rw [← Place.inftyResidueFieldEquiv_apply, AlgEquiv.symm_apply_apply]

private lemma evalInfty_eq_zero_iff {k : Type*} [Field k] [DecidableEq (RatFunc k)]
    (x : (RatFunc.inftyValuation k).valuationSubring) :
    evalInfty k x = 0 ↔
      (RatFunc.X : RatFunc k) * (x : RatFunc k) ∈ (RatFunc.inftyValuation k).valuationSubring := by
  let e : (RatFunc.inftyValuation k).valuationSubring ≃+* (Place.infty k).integers :=
    RingEquiv.subringCongr (congrArg ValuationSubring.toSubring
      (inftyValuation_subring_eq_integers k))
  have h1 : evalInfty k x = 0 ↔ IsLocalRing.residue (Place.infty k).integers (e x) = 0 :=
    (Place.inftyResidueFieldEquiv k).symm.toRingEquiv.map_eq_zero_iff
  rw [h1, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff, mem_inftyValuation_subring_iff]
  rcases eq_or_ne (x : RatFunc k) 0 with hx0 | hx0
  · simp [show e x = 0 from Subtype.ext hx0, hx0]
  · rw [RatFunc.intDegree_mul (RatFunc.X_ne_zero (K := k)) hx0, RatFunc.intDegree_X]
    have hx_le := (mem_inftyValuation_subring_iff _).mp x.2
    refine ⟨fun hnu ↦ by
      by_contra hgt
      exact hnu ((isUnit_inftySubring_of_intDegree_eq_zero_aux hx0 (by omega)).map e.toRingHom),
      fun hle ⟨v, hv⟩ ↦ ?_⟩
    have hvx : (↑v⁻¹ : (Place.infty k).integers) * e x = 1 := by rw [← hv, Units.inv_mul]
    have hcoe : ((↑v⁻¹ : (Place.infty k).integers) : RatFunc k) * (x : RatFunc k) = 1 :=
      congrArg Subtype.val hvx
    have hv_ne : ((↑v⁻¹ : (Place.infty k).integers) : RatFunc k) ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hcoe; exact zero_ne_one hcoe
    have hv_le : ((↑v⁻¹ : (Place.infty k).integers) : RatFunc k).intDegree ≤ 0 := by
      rw [← mem_inftyValuation_subring_iff, inftyValuation_subring_eq_integers]
      exact (↑v⁻¹ : (Place.infty k).integers).2
    have hmul := congrArg RatFunc.intDegree hcoe
    rw [RatFunc.intDegree_mul hv_ne hx0, RatFunc.intDegree_one] at hmul; omega

private lemma zpow_smul_eq_sum_inftyMatrix {k L : Type*} [Field k] [DecidableEq (RatFunc k)]
    [Field L] [Algebra (RatFunc k) L] {V : Submodule (RatFunc k) L} {n : ℕ}
    (b b' : Module.Basis (Fin n) (RatFunc k) V) (e e' : Fin n → ℤ)
    (N : Matrix (Fin n) (Fin n) (RatFunc.inftyValuation k).valuationSubring)
    (hN : ∀ i j, (N i j : RatFunc k) =
      (RatFunc.X : RatFunc k) ^ (e i) * b.repr (b' j) i * (RatFunc.X : RatFunc k) ^ (-e' j))
    (j : Fin n) :
    ((RatFunc.X : RatFunc k) ^ (-e' j)) • b' j =
      ∑ i : Fin n, N i j • (((RatFunc.X : RatFunc k) ^ (-e i)) • b i) := by
  conv_lhs => rw [← b.sum_repr (b' j), Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RatFunc.smul_inftyValuationSubring_smul, smul_smul, hN i j]; congr 1
  calc (RatFunc.X : RatFunc k) ^ (-e' j) * b.repr (b' j) i =
        ((RatFunc.X : RatFunc k) ^ (e i) * (RatFunc.X : RatFunc k) ^ (-e i)) *
          (b.repr (b' j) i * (RatFunc.X : RatFunc k) ^ (-e' j)) := by
            rw [← zpow_add₀ (RatFunc.X_ne_zero (K := k)), add_neg_cancel, zpow_zero, one_mul,
              mul_comm]
    _ = _ := by ring

private lemma mem_inftySubring_of_isReducedBasis_neg {k L : Type*} [Field k]
    [DecidableEq (RatFunc k)] [Field L] [Algebra k[X] L] [Algebra (RatFunc k) L]
    [IsScalarTower k[X] (RatFunc k) L] {V : Submodule (RatFunc k) L} {n : ℕ}
    {b b' : Module.Basis (Fin n) (RatFunc k) V} {e e' : Fin n → ℤ} (hb : IsReducedBasis V b e)
    (hb'_neg : ∀ j, ((RatFunc.X : RatFunc k) ^ (-e' j)) • b' j ∈
      (subspaceIntegralLatticePair V).neg) (i j : Fin n) :
    (RatFunc.X : RatFunc k) ^ (e i) * b.repr (b' j) i * (RatFunc.X : RatFunc k) ^ (-e' j) ∈
      (RatFunc.inftyValuation k).valuationSubring := by
  have h := (ProjectiveLatticePair.mem_ofBasis_neg_iff b (fun l ↦ -e l) _).mp
    ((isReducedBasis_def V b e).mp hb ▸ hb'_neg j) i
  rw [neg_neg, map_smul, Finsupp.smul_apply, smul_eq_mul] at h; convert h using 1; ring

variable {k L : Type*} [Field k] [DecidableEq (RatFunc k)] [Field L]
  [Algebra k L] [Algebra k[X] L] [Algebra (RatFunc k) L]
  [IsScalarTower k k[X] L] [IsScalarTower k[X] (RatFunc k) L] [IsScalarTower k (RatFunc k) L]
  [FiniteDimensional (RatFunc k) L] [Algebra.IsSeparable (RatFunc k) L]

/-- **Reduced basis recognition by sum of invariants**: if $b'$ is a $k(X)$-basis of $V$ with
$b'_i \in \mathcal{O}_V$ and $X^{-e'_i} b'_i \in \mathcal{O}_{V,\infty}$ whose exponents satisfy
$\sum_i e'_i = -\deg(\mathcal{O}_V, \mathcal{O}_{V,\infty})$, then $(b', e')$ is a Hess reduced
basis of $V$. -/
theorem isReducedBasis_of_sum_eq_neg_degree (V : Submodule (RatFunc k) L) {ι : Type*} [Fintype ι]
    (b' : Module.Basis ι (RatFunc k) V) (e' : ι → ℤ)
    (hb'_pos : ∀ i, b' i ∈ (subspaceIntegralLatticePair V).pos)
    (hb'_neg : ∀ i, ((RatFunc.X : RatFunc k) ^ (-e' i)) • b' i ∈
      (subspaceIntegralLatticePair V).neg)
    (hsum : ∑ i, e' i = -(subspaceIntegralLatticePair V).degree) :
    IsReducedBasis V b' e' := by
  classical
  let τ : ι ≃ Fin (Module.finrank (RatFunc k) V) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b').symm
  suffices hred : IsReducedBasis V (b'.reindex τ) (e' ∘ τ.symm) by
    simpa [Function.comp_def] using hred.reindex τ.symm
  let b'' := b'.reindex τ; let e'' := e' ∘ τ.symm
  have hb''_pos (j) : b'' j ∈ (subspaceIntegralLatticePair V).pos := by
    simpa only [b'', Module.Basis.reindex_apply] using hb'_pos (τ.symm j)
  have hb''_neg (j) :
      ((RatFunc.X : RatFunc k) ^ (-e'' j)) • b'' j ∈ (subspaceIntegralLatticePair V).neg := by
    simpa only [b'', e'', Module.Basis.reindex_apply, Function.comp_apply] using hb'_neg (τ.symm j)
  obtain ⟨b, hb⟩ := exists_isReducedBasis V
  let e := subspaceScrollarTuple V
  choose P hP using fun i j ↦ (ProjectiveLatticePair.mem_ofBasis_pos_iff b (fun l ↦ -e l)
    (b'' j)).mp ((isReducedBasis_def V b e).mp hb ▸ hb''_pos j) i
  let Pmat : Matrix _ _ k[X] := Matrix.of P
  let M : Matrix _ _ (RatFunc k) := Matrix.of fun i j ↦ b.repr (b'' j) i
  let N : Matrix _ _ (RatFunc.inftyValuation k).valuationSubring :=
    Matrix.of fun i j ↦ ⟨_, mem_inftySubring_of_isReducedBasis_neg hb hb''_neg i j⟩
  have hM_det_ne : M.det ≠ 0 := fun h0 ↦ by
    obtain ⟨c, hc_ne, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hzero : ∑ j, c j • b'' j = 0 := by
      rw [← b.sum_repr (∑ j, c j • b'' j)]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : b.coord i (∑ j, c j • b'' j) = 0 := by
        rw [map_sum]; simp only [map_smul, Module.Basis.coord_apply, smul_eq_mul]
        simpa only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, mul_comm] using
          congrFun hMc i
      rw [← Module.Basis.coord_apply, hi, zero_smul]
    exact hc_ne (funext (Fintype.linearIndependent_iff.mp b''.linearIndependent c hzero))
  have hdet_P : algebraMap k[X] (RatFunc k) Pmat.det = M.det := by
    rw [RingHom.map_det]; congr 1; ext i j; simp [Pmat, M, hP i j]
  have hdet_N : (N.det : RatFunc k) = M.det := by
    have hN_eq : (RatFunc.inftyValuation k).valuationSubring.subtype.mapMatrix N =
        Matrix.diagonal (fun i ↦ (RatFunc.X : RatFunc k) ^ (e i)) * M *
          Matrix.diagonal (fun j ↦ (RatFunc.X : RatFunc k) ^ (-e'' j)) := by
      ext i j; simp [N, M, e, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [show (N.det : RatFunc k) =
          (RatFunc.inftyValuation k).valuationSubring.subtype N.det from rfl,
      RingHom.map_det, hN_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Matrix.det_diagonal]
    have hprod : (∏ i, (RatFunc.X : RatFunc k) ^ (e i)) *
        (∏ j, (RatFunc.X : RatFunc k) ^ (-e'' j)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      have h1 : ∑ i, e i = -(subspaceIntegralLatticePair V).degree := by
        rw [← sum_subspaceScrollarInvariants, subspaceScrollarInvariants_def]; rfl
      have h2 : ∑ i, e'' i = -(subspaceIntegralLatticePair V).degree := by
        rw [← hsum]; exact Equiv.sum_comp τ.symm e'
      have hexp : ∑ i, (e i + -e'' i) = 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]; omega
      have hpow (s : Finset (Fin (Module.finrank (RatFunc k) V))) :
          ∏ i ∈ s, ((RatFunc.X : RatFunc k) ^ (e i) * (RatFunc.X : RatFunc k) ^ (-e'' i)) =
            (RatFunc.X : RatFunc k) ^ (∑ i ∈ s, (e i + -e'' i)) := by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons _ _ _ ih =>
          rw [Finset.prod_cons, Finset.sum_cons, ih,
            ← zpow_add₀ (RatFunc.X_ne_zero (K := k)), ← zpow_add₀ (RatFunc.X_ne_zero (K := k))]
      rw [hpow Finset.univ, hexp, zpow_zero]
    rw [mul_right_comm, hprod, one_mul]
  have hPdet0 : Pmat.det ≠ 0 := fun h0 ↦ hM_det_ne (by rw [← hdet_P, h0, map_zero])
  have hdeg0 : Pmat.det.natDegree = 0 := by
    have hle : M.det.intDegree ≤ 0 := by
      rw [← hdet_N]; exact (mem_inftyValuation_subring_iff _).mp N.det.2
    rw [← hdet_P, RatFunc.intDegree_polynomial] at hle; omega
  rw [isReducedBasis_iff]
  refine ⟨?_, ?_⟩
  · rw [span_range_eq_of_matrix_isUnit_det (A := Pmat) (fun j ↦ by
        conv_lhs => rw [← b.sum_repr (b'' j)]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [hP i j, IsScalarTower.algebraMap_smul]; rfl)
        (isUnit_polynomial_of_natDegree_eq_zero hPdet0 hdeg0),
      (isReducedBasis_iff V b e).mp hb |>.1]
  · rw [span_range_eq_of_matrix_isUnit_det (A := N)
        (zpow_smul_eq_sum_inftyMatrix b b'' e e'' N fun _ _ ↦ rfl)
        (isUnit_inftySubring_of_intDegree_eq_zero_aux (hdet_N.symm ▸ hM_det_ne)
          (by rw [hdet_N, ← hdet_P, RatFunc.intDegree_polynomial, hdeg0]; rfl)),
      (isReducedBasis_iff V b e).mp hb |>.2]

/-- **Reduced basis recognition by modulo-$X^{-1}$ independence**: if $b'$ is a $k[X]$-basis of
$\mathcal{O}_V$ with $X^{-e'_i} b'_i \in \mathcal{O}_{V,\infty}$ whose classes modulo
$X^{-1} \mathcal{O}_{V,\infty}$ are $k$-linearly independent, then $(b', e')$ is a Hess reduced
basis of $V$. -/
theorem isReducedBasis_of_linearIndependent_mod_invX (V : Submodule (RatFunc k) L) {ι : Type*}
    [Fintype ι] (b' : Module.Basis ι (RatFunc k) V) (e' : ι → ℤ)
    (hb'_pos : Submodule.span k[X] (Set.range b') = (subspaceIntegralLatticePair V).pos)
    (hb'_neg : ∀ i, ((RatFunc.X : RatFunc k) ^ (-e' i)) • b' i ∈
      (subspaceIntegralLatticePair V).neg)
    (hmod : ∀ c : ι → k,
      (∑ i, c i • (((RatFunc.X : RatFunc k) ^ (-e' i)) • b' i)) ∈
        ((subspaceIntegralLatticePair V).twist (-1)).neg → ∀ i, c i = 0) :
    IsReducedBasis V b' e' := by
  classical
  let τ : ι ≃ Fin (Module.finrank (RatFunc k) V) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b').symm
  suffices hred : IsReducedBasis V (b'.reindex τ) (e' ∘ τ.symm) by
    simpa [Function.comp_def] using hred.reindex τ.symm
  let b'' := b'.reindex τ; let e'' := e' ∘ τ.symm
  have hb''_neg (j) :
      ((RatFunc.X : RatFunc k) ^ (-e'' j)) • b'' j ∈ (subspaceIntegralLatticePair V).neg := by
    simpa only [b'', e'', Module.Basis.reindex_apply, Function.comp_apply] using hb'_neg (τ.symm j)
  obtain ⟨b, hb⟩ := exists_isReducedBasis V
  let e := subspaceScrollarTuple V
  let N : Matrix _ _ (RatFunc.inftyValuation k).valuationSubring :=
    Matrix.of fun i j ↦ ⟨_, mem_inftySubring_of_isReducedBasis_neg hb hb''_neg i j⟩
  have hdet_ne : evalInfty k N.det ≠ 0 := by
    rw [RingHom.map_det]; intro h0
    obtain ⟨c, hc_ne, hNc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hmem : (∑ j, c j • (((RatFunc.X : RatFunc k) ^ (-e'' j)) • b'' j)) ∈
        ((subspaceIntegralLatticePair V).twist (-1)).neg := by
      rw [ProjectiveLatticePair.mem_twist_neg_iff, neg_neg, zpow_one,
        (isReducedBasis_def V b e).mp hb, ProjectiveLatticePair.mem_ofBasis_neg_iff]
      intro i
      change (RatFunc.X : RatFunc k) ^ (- -e i) * b.coord i
        ((RatFunc.X : RatFunc k) • ∑ j, c j • (((RatFunc.X : RatFunc k) ^ (-e'' j)) • b'' j)) ∈ _
      rw [neg_neg, map_smul, map_sum, smul_eq_mul]
      have hcoord : (RatFunc.X : RatFunc k) ^ (e i) * ((RatFunc.X : RatFunc k) *
            ∑ j, b.coord i (c j • (((RatFunc.X : RatFunc k) ^ (-e'' j)) • b'' j))) =
          (RatFunc.X : RatFunc k) *
            ((∑ j, N i j * algebraMap k (RatFunc.inftyValuation k).valuationSubring (c j) :
              (RatFunc.inftyValuation k).valuationSubring) : RatFunc k) := by
        rw [mul_left_comm, Finset.mul_sum]; congr 1; rw [AddSubmonoidClass.coe_finsetSum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← IsScalarTower.algebraMap_smul (RatFunc k) (c j), map_smul, map_smul,
          Module.Basis.coord_apply, smul_eq_mul, smul_eq_mul, Subring.coe_mul,
          RatFunc.coe_algebraMap_inftyValuationSubring, ← RatFunc.algebraMap_eq_C]
        dsimp only [N, Matrix.of_apply]; ring
      rw [hcoord, ← evalInfty_eq_zero_iff, map_sum]
      simpa only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, map_mul,
        evalInfty_algebraMap, Pi.zero_apply] using congrFun hNc i
    have hsum_eq : ∑ i : ι, (c (τ i)) • (((RatFunc.X : RatFunc k) ^ (-e' i)) • b' i) =
        ∑ j, c j • (((RatFunc.X : RatFunc k) ^ (-e'' j)) • b'' j) :=
      Fintype.sum_equiv τ _ _ fun i ↦ by simp [b'', e'']
    exact hc_ne (funext fun j ↦ by simpa using hmod (c ∘ τ) (hsum_eq ▸ hmem) (τ.symm j))
  have hNunit : IsUnit N.det := by
    have hnot : (RatFunc.X : RatFunc k) * (N.det : RatFunc k) ∉
        (RatFunc.inftyValuation k).valuationSubring := fun h ↦
      hdet_ne ((evalInfty_eq_zero_iff N.det).mpr h)
    have hne : (N.det : RatFunc k) ≠ 0 := fun h0 ↦
      hnot (by rw [h0, mul_zero]; exact zero_mem _)
    have hdeg0 : (N.det : RatFunc k).intDegree = 0 := by
      have := (mem_inftyValuation_subring_iff _).mp N.det.2
      rw [mem_inftyValuation_subring_iff, RatFunc.intDegree_mul (RatFunc.X_ne_zero (K := k)) hne,
        RatFunc.intDegree_X] at hnot; omega
    exact isUnit_inftySubring_of_intDegree_eq_zero_aux hne hdeg0
  rw [isReducedBasis_iff]; refine ⟨?_, ?_⟩
  · convert hb'_pos using 2; ext x; simp only [Module.Basis.coe_reindex, Set.mem_range]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨τ.symm j, hj⟩, fun ⟨i, hi⟩ ↦ ⟨τ i, by simpa using hi⟩⟩
  · rw [span_range_eq_of_matrix_isUnit_det (A := N)
        (zpow_smul_eq_sum_inftyMatrix b b'' e e'' N fun _ _ ↦ rfl) hNunit,
      (isReducedBasis_iff V b e).mp hb |>.2]

end RecognitionCriteria

section FunctionFieldScrollarAndMaroni

/-- The multiset of scrollar invariants of $L / k(X)$, obtained from `subspaceScrollarInvariants ⊤`
by removing one copy of $0$ corresponding to the constants. -/
noncomputable def scrollarInvariants (k L : Type*) [Field k] [DecidableEq (RatFunc k)]
    [Field L] [Algebra k L] [Algebra k[X] L] [Algebra (RatFunc k) L]
    [IsScalarTower k k[X] L] [IsScalarTower k[X] (RatFunc k) L] [IsScalarTower k (RatFunc k) L] :
    Multiset ℤ :=
  (subspaceScrollarInvariants (k := k) (L := L) (⊤ : Submodule (RatFunc k) L)).erase 0

/-- Definitional unfolding of `scrollarInvariants`. -/
lemma scrollarInvariants_def (k L : Type*) [Field k] [DecidableEq (RatFunc k)]
    [Field L] [Algebra k L] [Algebra k[X] L] [Algebra (RatFunc k) L]
    [IsScalarTower k k[X] L] [IsScalarTower k[X] (RatFunc k) L] [IsScalarTower k (RatFunc k) L] :
    scrollarInvariants k L =
      (subspaceScrollarInvariants (k := k) (L := L) (⊤ : Submodule (RatFunc k) L)).erase 0 := rfl

variable {k L : Type*} [Field k] [DecidableEq (RatFunc k)] [Field L]
  [Algebra k L] [Algebra k[X] L] [Algebra (RatFunc k) L]
  [IsScalarTower k k[X] L] [IsScalarTower k[X] (RatFunc k) L] [IsScalarTower k (RatFunc k) L]
  [FiniteDimensional (RatFunc k) L] [Algebra.IsSeparable (RatFunc k) L]

private lemma finrank_globalSection_top_eq_dim (m : ℤ) :
    Module.finrank k
        ((subspaceIntegralLatticePair (⊤ : Submodule (RatFunc k) L)).globalSection m) =
      Divisor.dim (m • Divisor.conorm k L
        (AlgebraicGeometry.WeilDivisor.ofPoint (Place.infty k))) := by
  rw [subspaceIntegralLatticePair_top_eq_map,
    LinearEquiv.finrank_eq
      (ProjectiveLatticePair.globalSectionMapEquiv Submodule.topEquiv.symm
        (integralLatticePair k L) m).symm,
    globalSection_integralLatticePair_eq_riemannRochSpace, Divisor.dim_def]

/-- Over an exact constant field ($k$ integrally closed in $L$), the scrollar invariant $0$ occurs
in $L$ with exact multiplicity $1$. -/
theorem count_zero_subspaceScrollarInvariants_top (hex : IsIntegrallyClosedIn k L) :
    (subspaceScrollarInvariants (k := k) (L := L) (⊤ : Submodule (RatFunc k) L)).count 0 = 1 := by
  have hdim0 : Module.finrank k
      ((subspaceIntegralLatticePair (⊤ : Submodule (RatFunc k) L)).globalSection 0) = 1 := by
    rw [finrank_globalSection_top_eq_dim, zero_smul]
    exact Divisor.dim_zero_of_isIntegrallyClosedIn (isFunctionField_of_finite k L) hex
  have hsum := finrank_globalSection_subspaceIntegralLatticePair (⊤ : Submodule (RatFunc k) L) 0
  rw [hdim0, Nat.cast_one] at hsum
  have hcount : ((subspaceScrollarInvariants (k := k) (L := L)
      (⊤ : Submodule (RatFunc k) L)).count 0 : ℤ) =
      ∑ i : Fin (Module.finrank (RatFunc k) (⊤ : Submodule (RatFunc k) L)),
        max (0 : ℤ) (0 - subspaceScrollarTuple (⊤ : Submodule (RatFunc k) L) i + 1) := by
    rw [subspaceScrollarInvariants_def, Multiset.count_map]
    change ((Finset.univ.filter fun i : Fin (Module.finrank (RatFunc k)
      (⊤ : Submodule (RatFunc k) L)) ↦
        0 = subspaceScrollarTuple (⊤ : Submodule (RatFunc k) L) i).card : ℤ) = _
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have := subspaceScrollarTuple_nonneg (⊤ : Submodule (RatFunc k) L) i; split_ifs <;> omega
  exact Nat.cast_injective (hcount.trans hsum.symm)

/-- Over an exact constant field, adjoining $0$ to `scrollarInvariants k L` recovers
`subspaceScrollarInvariants (⊤ : Submodule (RatFunc k) L)`. -/
theorem cons_zero_scrollarInvariants (hex : IsIntegrallyClosedIn k L) :
    0 ::ₘ scrollarInvariants k L =
      subspaceScrollarInvariants (k := k) (L := L) (⊤ : Submodule (RatFunc k) L) :=
  Multiset.cons_erase <| Multiset.count_pos.mp <| by
    rw [count_zero_subspaceScrollarInvariants_top hex]; omega

/-- Over an exact constant field, `scrollarInvariants k L` has cardinality $[L : k(X)] - 1$. -/
theorem card_scrollarInvariants (hex : IsIntegrallyClosedIn k L) :
    (scrollarInvariants k L).card = Module.finrank (RatFunc k) L - 1 := by
  have h := congrArg Multiset.card (cons_zero_scrollarInvariants (k := k) (L := L) hex)
  rw [Multiset.card_cons, card_subspaceScrollarInvariants, finrank_top] at h; omega

/-- Over an exact constant field, every scrollar invariant of $L / k(X)$ is at least $1$. -/
theorem one_le_of_mem_scrollarInvariants (hex : IsIntegrallyClosedIn k L) {e : ℤ}
    (he : e ∈ scrollarInvariants k L) : 1 ≤ e := by
  have := zero_le_of_mem_subspaceScrollarInvariants
    (cons_zero_scrollarInvariants (k := k) (L := L) hex ▸ Multiset.mem_cons_of_mem he)
  have hne : e ≠ 0 := by
    rintro rfl
    have : (0 : ℤ) ∉ scrollarInvariants k L := by
      rw [← Multiset.count_eq_zero, scrollarInvariants_def, Multiset.count_erase_self,
        count_zero_subspaceScrollarInvariants_top hex]
    exact this he
  omega

/-- **Hess Reduced Basis Theorem for a function field**: over an exact constant field, $L$ admits a
Hess reduced basis $1, \alpha_1, \dots, \alpha_{d-1}$ with scrollar invariants
$0 = e_0 < 1 \le e_1 \le \dots \le e_{d-1}$. -/
theorem exists_isReducedBasis_top_apply_zero_eq_one (hex : IsIntegrallyClosedIn k L) :
    ∃ (b : Module.Basis (Fin (Module.finrank (RatFunc k) (⊤ : Submodule (RatFunc k) L)))
        (RatFunc k) (⊤ : Submodule (RatFunc k) L))
      (e : Fin (Module.finrank (RatFunc k) (⊤ : Submodule (RatFunc k) L)) → ℤ),
      IsReducedBasis (⊤ : Submodule (RatFunc k) L) b e ∧ Monotone e ∧
        (b ⟨0, by rw [finrank_top]; exact Module.finrank_pos⟩ : L) = 1 ∧
        e ⟨0, by rw [finrank_top]; exact Module.finrank_pos⟩ = 0 ∧
        ∀ i, i.val ≠ 0 → 1 ≤ e i := by
  have hL : IsFunctionField k L := isFunctionField_of_finite k L
  have hd_pos : 0 < Module.finrank (RatFunc k) (⊤ : Submodule (RatFunc k) L) := by
    rw [finrank_top]; exact Module.finrank_pos
  obtain ⟨b, hb⟩ := exists_isReducedBasis (⊤ : Submodule (RatFunc k) L)
  set e := subspaceScrollarTuple (⊤ : Submodule (RatFunc k) L)
  have hmono : Monotone e := monotone_subspaceScrollarTuple _
  obtain ⟨i₀, _, hi₀⟩ := Multiset.mem_map.mp (Multiset.count_pos.mp
    (by rw [count_zero_subspaceScrollarInvariants_top (k := k) (L := L) hex]; omega) :
    (0 : ℤ) ∈ subspaceScrollarInvariants (k := k) (L := L) (⊤ : Submodule (RatFunc k) L))
  have he0 : e ⟨0, hd_pos⟩ = 0 := le_antisymm
    ((hmono (Nat.zero_le i₀.val)).trans hi₀.le) (subspaceScrollarTuple_nonneg _ _)
  have he_pos : ∀ i, i.val ≠ 0 → 1 ≤ e i := fun i hi ↦ by
    have hnn : 0 ≤ e i := subspaceScrollarTuple_nonneg (⊤ : Submodule (RatFunc k) L) i
    by_contra hlt; have hei0 : e i = 0 := by omega
    have hne : (⟨0, hd_pos⟩ : Fin _) ≠ i := fun h ↦ hi (congrArg Fin.val h).symm
    have hsub : ({⟨0, hd_pos⟩, i} : Finset _) ⊆ Finset.univ.filter (fun j ↦ 0 = e j) := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hj with rfl | rfl <;> simp [he0, hei0]
    have hc2 := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc2
    have hc1 := count_zero_subspaceScrollarInvariants_top (k := k) (L := L) hex
    rw [subspaceScrollarInvariants_def, Multiset.count_map] at hc1
    change (Finset.univ.filter (fun j ↦ 0 = e j)).card = 1 at hc1; omega
  have hb0_sec : (b ⟨0, hd_pos⟩ : L) ∈ (integralLatticePair k L).globalSection 0 := by
    change b ⟨0, hd_pos⟩ ∈
      (subspaceIntegralLatticePair (⊤ : Submodule (RatFunc k) L)).globalSection 0
    rw [(isReducedBasis_def _ b e).mp hb, ProjectiveLatticePair.mem_globalSection_iff]
    refine ⟨Submodule.subset_span ⟨⟨0, hd_pos⟩, rfl⟩, ?_⟩
    have hneg : ((RatFunc.X : RatFunc k) ^ (-e ⟨0, hd_pos⟩)) • b ⟨0, hd_pos⟩ ∈
        (ProjectiveLatticePair.ofBasis (F := k) b (fun i ↦ -e i)).neg :=
      Submodule.subset_span ⟨⟨0, hd_pos⟩, rfl⟩
    simpa [he0] using hneg
  rw [globalSection_integralLatticePair_eq_riemannRochSpace, zero_smul,
    riemannRochSpace_zero_of_isIntegrallyClosedIn hL hex] at hb0_sec
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hb0_sec
  have hc0 : c ≠ 0 := fun h0 ↦
    b.ne_zero ⟨0, hd_pos⟩ (Subtype.ext (by rw [← hc, h0, map_zero]; rfl))
  let u : Fin (Module.finrank (RatFunc k) (⊤ : Submodule (RatFunc k) L)) → (RatFunc k)ˣ :=
    fun i ↦ if i.val = 0 then Units.mk0 (algebraMap k (RatFunc k) c⁻¹)
      ((map_ne_zero _).mpr (inv_ne_zero hc0)) else 1
  let b' := b.unitsSMul u
  have hb'0 : (b' ⟨0, hd_pos⟩ : L) = 1 := by
    simp only [b', Module.Basis.unitsSMul_apply, u, ↓reduceIte, Units.smul_def, Units.val_mk0,
      Submodule.coe_smul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply k (RatFunc k) L,
      ← hc, ← map_mul, inv_mul_cancel₀ hc0, map_one]
  refine ⟨b', e, isReducedBasis_of_sum_eq_neg_degree _ b' e (fun i ↦ ?_) (fun i ↦ ?_)
    (by rw [← sum_subspaceScrollarInvariants, subspaceScrollarInvariants_def]; rfl),
    hmono, hb'0, he0, he_pos⟩
  · by_cases hi : i.val = 0
    · have hi' : i = ⟨0, hd_pos⟩ := Fin.ext hi
      rw [hi', mem_subspaceIntegralLatticePair_pos_iff, hb'0, mem_integralLatticePair_pos_iff]
      exact isIntegral_one
    · simp only [b', Module.Basis.unitsSMul_apply, u, hi, ↓reduceIte, one_smul]
      rw [(isReducedBasis_def _ b e).mp hb]; exact Submodule.subset_span ⟨i, rfl⟩
  · by_cases hi : i.val = 0
    · have hi' : i = ⟨0, hd_pos⟩ := Fin.ext hi
      rw [hi', he0, neg_zero, zpow_zero, one_smul, mem_subspaceIntegralLatticePair_neg_iff, hb'0]
      exact isIntegral_one
    · simp only [b', Module.Basis.unitsSMul_apply, u, hi, ↓reduceIte, one_smul]
      rw [(isReducedBasis_def _ b e).mp hb]; exact Submodule.subset_span ⟨i, rfl⟩

/-- **Riemann–Roch Sum Formula for Scrollar Invariants**: for a finite separable extension
$L / k(X)$ of degree $d$ with exact constant field $k$ and genus $g$,
$\sum_{e \in \mathrm{scrollarInvariants}(k, L)} e = g + d - 1$. -/
theorem sum_scrollarInvariants (hex : IsIntegrallyClosedIn k L) :
    (scrollarInvariants k L).sum =
      (TauCeti.genus k L : ℤ) + (Module.finrank (RatFunc k) L : ℤ) - 1 := by
  have hL : IsFunctionField k L := isFunctionField_of_finite k L
  obtain ⟨m₁, hm₁⟩ := (isFullLattice_subspaceIntegralLatticePair (k := k) (L := L)
    (⊤ : Submodule (RatFunc k) L)).exists_finrank_globalSection_eq
  let m : ℤ := max m₁ (2 * (TauCeti.genus k L : ℤ))
  have hbg := hm₁ m (le_max_left _ _)
  rw [ProjectiveLatticePair.eulerChar_eq_rank_add_degree, finrank_top,
    finrank_globalSection_top_eq_dim] at hbg
  have hd_pos : (1 : ℤ) ≤ Module.finrank (RatFunc k) L := by
    exact_mod_cast (Module.finrank_pos (R := RatFunc k) (M := L))
  have hhigh : 2 * (TauCeti.genus k L : ℤ) - 1 ≤
      Divisor.degree (m • Divisor.conorm k L
        (AlgebraicGeometry.WeilDivisor.ofPoint (Place.infty k))) := by
    rw [Divisor.degree_zsmul, degree_conorm_infty_eq]
    have : 2 * (TauCeti.genus k L : ℤ) ≤ m := le_max_right _ _
    have : (0 : ℤ) ≤ m := by omega
    nlinarith
  have hrr := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
    hL hex hhigh
  rw [Divisor.degree_zsmul, degree_conorm_infty_eq] at hrr
  have hsum := congrArg Multiset.sum (cons_zero_scrollarInvariants (k := k) (L := L) hex)
  rw [Multiset.sum_cons, zero_add, sum_subspaceScrollarInvariants] at hsum; linarith

/-- **Maroni's Bound**: for a finite separable extension $L / k(X)$ of degree $d$ with exact
constant field $k$ and genus $g$, every $e \in \mathrm{scrollarInvariants}(k, L)$ satisfies
$d \cdot e \le 2 g + 2 d - 2$. -/
theorem maroni_bound (hex : IsIntegrallyClosedIn k L)
    {e : ℤ} (he : e ∈ scrollarInvariants k L) :
    (Module.finrank (RatFunc k) L : ℤ) * e ≤
      2 * (TauCeti.genus k L : ℤ) + 2 * (Module.finrank (RatFunc k) L : ℤ) - 2 := by
  have hL : IsFunctionField k L := isFunctionField_of_finite k L
  set d : ℤ := (Module.finrank (RatFunc k) L : ℤ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  set a : ℤ := 2 * (TauCeti.genus k L : ℤ) + d - 2
  set q : ℤ := a / d
  have := Int.emod_lt_of_pos a hd_pos; have := Int.emod_nonneg a hd_pos.ne'
  have : d * q + a % d = a := Int.mul_ediv_add_emod a d
  have hhigh : 2 * (TauCeti.genus k L : ℤ) - 1 ≤
      Divisor.degree (q • Divisor.conorm k L
        (AlgebraicGeometry.WeilDivisor.ofPoint (Place.infty k))) := by
    rw [Divisor.degree_zsmul, degree_conorm_infty_eq,
      show (Module.finrank (RatFunc k) L : ℤ) = d from rfl]
    have : q * d = d * q := mul_comm q d; omega
  have hrr := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
    hL hex hhigh
  rw [Divisor.degree_zsmul, degree_conorm_infty_eq, ← finrank_globalSection_top_eq_dim,
    finrank_globalSection_subspaceIntegralLatticePair] at hrr
  have hsum_top : (∑ i : Fin (Module.finrank (RatFunc k) (⊤ : Submodule (RatFunc k) L)),
      subspaceScrollarTuple (⊤ : Submodule (RatFunc k) L) i) = (TauCeti.genus k L : ℤ) + d - 1 := by
    have h1 := congrArg Multiset.sum (cons_zero_scrollarInvariants (k := k) (L := L) hex)
    rw [Multiset.sum_cons, zero_add, sum_scrollarInvariants hex] at h1; exact h1.symm
  have hsum_lin : ∑ i : Fin (Module.finrank (RatFunc k) (⊤ : Submodule (RatFunc k) L)),
      (q - subspaceScrollarTuple (⊤ : Submodule (RatFunc k) L) i + 1) =
      q * d + 1 - (TauCeti.genus k L : ℤ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      finrank_top, nsmul_eq_mul, mul_one, hsum_top]; ring
  obtain ⟨i₀, _, rfl⟩ := Multiset.mem_map.mp
    (cons_zero_scrollarInvariants (k := k) (L := L) hex ▸ Multiset.mem_cons_of_mem he)
  have := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦
    le_max_right (0 : ℤ) (q - subspaceScrollarTuple (⊤ : Submodule (RatFunc k) L) i + 1))).mp
      (hsum_lin.trans hrr.symm) i₀ (Finset.mem_univ i₀)
  have := mul_le_mul_of_nonneg_left (show subspaceScrollarTuple (⊤ : Submodule (RatFunc k) L) i₀ ≤
    q + 1 by omega) hd_pos.le
  linarith

end FunctionFieldScrollarAndMaroni

section Witnesses

variable (k : Type*) [Field k] [DecidableEq (RatFunc k)]

/-- Positive non-vacuity witness: $k(X) / k(X)$ has a Hess reduced basis with scrollar invariant
tuple $(0)$ and empty `scrollarInvariants`. -/
theorem exists_isReducedBasis_ratFunc_self :
    ∃ (b : Module.Basis (Fin 1) (RatFunc k) (⊤ : Submodule (RatFunc k) (RatFunc k))),
      IsReducedBasis (⊤ : Submodule (RatFunc k) (RatFunc k)) b (fun _ ↦ 0) ∧
        scrollarInvariants k (RatFunc k) = 0 := by
  have hfr : Module.finrank (RatFunc k) (⊤ : Submodule (RatFunc k) (RatFunc k)) = 1 := by
    rw [finrank_top, Module.finrank_self]
  obtain ⟨b, hb⟩ := exists_isReducedBasis (k := k) (L := RatFunc k)
    (⊤ : Submodule (RatFunc k) (RatFunc k))
  have hex : IsIntegrallyClosedIn k (RatFunc k) :=
    algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mp (algebraicClosure_ratFunc k)
  have hscr0 : scrollarInvariants k (RatFunc k) = 0 :=
    Multiset.card_eq_zero.mp (by rw [card_scrollarInvariants hex, Module.finrank_self])
  have htop : subspaceScrollarInvariants (k := k) (L := RatFunc k)
      (⊤ : Submodule (RatFunc k) (RatFunc k)) = {0} := by
    rw [← cons_zero_scrollarInvariants hex, hscr0]; rfl
  let σ := finCongr hfr
  refine ⟨b.reindex σ, ?_, hscr0⟩
  have he : subspaceScrollarTuple (k := k) (L := RatFunc k)
      (⊤ : Submodule (RatFunc k) (RatFunc k)) ∘ σ.symm = fun _ ↦ 0 := funext fun i ↦ by
    have hmem : subspaceScrollarTuple (k := k) (L := RatFunc k)
        (⊤ : Submodule (RatFunc k) (RatFunc k)) (σ.symm i) ∈
        subspaceScrollarInvariants (k := k) (L := RatFunc k)
          (⊤ : Submodule (RatFunc k) (RatFunc k)) :=
      Multiset.mem_map.mpr ⟨σ.symm i, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    rwa [htop, Multiset.mem_singleton] at hmem
  simpa [he] using hb.reindex σ

/-- Negative non-tautology witness: on $k(X) / k(X)$, assigning slope $1$ to the basis $(1)$ is not
a Hess reduced basis. -/
theorem exists_not_isReducedBasis_ratFunc_self :
    ∃ (b : Module.Basis (Fin 1) (RatFunc k) (⊤ : Submodule (RatFunc k) (RatFunc k))),
      ¬ IsReducedBasis (⊤ : Submodule (RatFunc k) (RatFunc k)) b (fun _ ↦ 1) := by
  obtain ⟨b, hb, _⟩ := exists_isReducedBasis_ratFunc_self k
  refine ⟨b, fun h1 ↦ ?_⟩
  have heq := h1.map_val_eq_subspaceScrollarInvariants.trans
    hb.map_val_eq_subspaceScrollarInvariants.symm
  simp at heq

end Witnesses

end RatFunc
