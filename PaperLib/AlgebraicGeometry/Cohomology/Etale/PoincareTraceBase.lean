/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.EtaleCohomology.EtalePoincareTrace
public import PaperLib.AlgebraicGeometry.EtaleCohomology.SmoothPurityPair

/-!
# $\ell$-Adic Poincaré Duality, Diagonal Lefschetz Trace, Specialization, and Excision

Characteristic-zero graded-cup Poincaré duality, Frobenius similitude eigenvalue reciprocity,
upper-bound-to-exact-purity upgrade, middle-degree parity, basis-independent canonical diagonal
Lefschetz trace formula, good-reduction specialization on `ellAdicCohom`, excision
alternating-trace additivity, and unconditional `Spec k`, `ℙ¹_k`, and `(ℙ¹_k)^d` models
(under standard Lean axioms).

## References
* P. Deligne, *Cohomologie étale (SGA 4½)*, LNM **569**, Springer, 1977.
* P. Deligne, *La conjecture de Weil. I*, Publ. Math. IHÉS **43** (1974), 273–307.
* M. Artin, A. Grothendieck, J.-L. Verdier, *SGA 4, Tome 3*, LNM **305**, Springer, 1973.
* J. S. Milne, *Étale Cohomology*, Princeton Math. Ser. **33**, Princeton Univ. Press, 1980.
-/

public noncomputable section

open TensorProduct Polynomial
open Module (finrank finBasis)
open Finset (mem_filter mem_range mem_Icc mem_powerset mem_powersetCard sum_congr prod_congr
  range Icc sum_range_succ sum_eq_zero sum_eq_single prod_pair prod_singleton prod_union
  mem_union mem_sigma subset_univ sdiff_subset card_sdiff_add_card_eq_card
  sum_mul mul_sum sum_add_distrib sum_sub_distrib)
open LinearMap (trace det toMatrix mem_ker mem_range range_zero ker_zero)
open Multiset (map_cons prod_cons mem_cons_self mem_cons_of_mem)
open Submodule (range_subtype ker_mkQ mem_span_singleton)
open IsLocalRing (ResidueField residue maximalIdeal residue_surjective residue_eq_zero_iff
  mem_maximalIdeal)
open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.EtaleCohomology
open scoped BigOperators Matrix FiniteEtaleCohomMod ProjCohomMod

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.PoincareTraceBase

universe u v w

section AuxLinear
variable {K : Type*} [Field K]
private lemma linearMap_pow_comp {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (g : V →ₗ[K] W) (T₁ : V →ₗ[K] V) (T₂ : W →ₗ[K] W)
    (hc : T₂.comp g = g.comp T₁) (m : ℕ) : (T₂ ^ m).comp g = g.comp (T₁ ^ m) := by
  induction m with
  | zero => ext _; rfl
  | succ k ih =>
    ext x; simp only [pow_succ', mul_apply_eq_comp, LinearMap.comp_apply]
    rw [show (T₂ ^ k) (g x) = g ((T₁ ^ k) x) from congr($ih x), ← LinearMap.comp_apply, hc]; rfl
private lemma trace_subsingleton {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (hsub : Subsingleton W) (T : W →ₗ[K] W) : trace K W T = 0 := by
  let b := finBasis K W; rw [LinearMap.trace_eq_matrix_trace K b T, Matrix.trace]
  exact sum_eq_zero fun i _ ↦ by simp [LinearMap.toMatrix_apply, hsub.elim (T (b i)) 0]
private lemma charpoly_subsingleton {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] (hfr : finrank K W = 0) (T : W →ₗ[K] W) : T.charpoly = 1 := by
  rw [← LinearMap.charpoly_toMatrix T (finBasis K W)]
  exact @Matrix.charpoly_isEmpty _ _ _ _ _ (isEmpty_iff.mpr fun x ↦ by have := x.2; omega) _
private lemma det_sign_charpoly_eval_zero {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (T : V →ₗ[K] V) :
    det T = (-1 : K) ^ finrank K V * T.charpoly.eval 0 := by
  let b := finBasis K V; have h := Matrix.det_eq_sign_charpoly_coeff (toMatrix b b T)
  rwa [LinearMap.charpoly_toMatrix _ b, LinearMap.det_toMatrix b, Fintype.card_fin,
    coeff_zero_eq_eval_zero] at h
private lemma trace_smul_id_pow {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (c : K) (m : ℕ) : trace K W ((c • (LinearMap.id : W →ₗ[K] W)) ^ m) = c ^ m * finrank K W := by
  change trace K W ((c • (1 : Module.End K W)) ^ m) = _
  rw [_root_.smul_pow, one_pow, map_smul, smul_eq_mul, LinearMap.trace_one]
private lemma charpoly_smul_id_one {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (hfr : finrank K W = 1) (c : K) : (c • (LinearMap.id : W →ₗ[K] W)).charpoly = X - C c := by
  let b := (finBasis K W).reindex (finCongr hfr)
  rw [← LinearMap.charpoly_toMatrix _ b, Matrix.charpoly, Matrix.charmatrix]; simp [map_smul]
private lemma charpoly_dualMap {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : V →ₗ[K] V) : T.dualMap.charpoly = T.charpoly := by
  let b := finBasis K V
  have hm : toMatrix b.dualBasis b.dualBasis T.dualMap = (toMatrix b b T)ᵀ := by
    ext i j; simp [Matrix.transpose_apply, LinearMap.toMatrix_apply, LinearMap.dualMap_apply]
  rw [← LinearMap.charpoly_toMatrix T.dualMap b.dualBasis, hm, Matrix.charpoly_transpose,
    LinearMap.charpoly_toMatrix T b]

section ShortExact
variable {A B C : Type v} [AddCommGroup A] [Module K A] [FiniteDimensional K A]
  [AddCommGroup B] [Module K B] [FiniteDimensional K B]
  [AddCommGroup C] [Module K C] [FiniteDimensional K C]
  (ι : A →ₗ[K] B) (π : B →ₗ[K] C) (hι : Function.Injective ι) (hπ : Function.Surjective π)
  (hex : LinearMap.range ι = LinearMap.ker π)
  (fA : A →ₗ[K] A) (fB : B →ₗ[K] B) (fC : C →ₗ[K] C)
  (h1 : fB.comp ι = ι.comp fA) (h2 : fC.comp π = π.comp fB)
include ι π hι hπ hex fA fB fC h1 h2
omit [FiniteDimensional K B] in
private lemma exists_blockTriangular_of_shortExact :
    ∃ (e : (A × C) ≃ₗ[K] B) (M₁₂ : Matrix (Fin (finrank K A)) (Fin (finrank K C)) K),
      toMatrix ((finBasis K A).prod (finBasis K C)) ((finBasis K A).prod (finBasis K C))
          (e.symm.conj fB) = Matrix.fromBlocks (toMatrix (finBasis K A) (finBasis K A) fA) M₁₂ 0
          (toMatrix (finBasis K C) (finBasis K C) fC) := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range ι)
  have hπW : Function.Bijective (π.comp W.subtype) := ⟨
    LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun ⟨w, hw⟩ h0 ↦ Subtype.ext
      ((Submodule.mem_bot K).mp (hW.inf_eq_bot ▸ ⟨hex ▸ mem_ker.mp h0, hw⟩))), fun c ↦ by
    obtain ⟨b, rfl⟩ := hπ c
    obtain ⟨⟨⟨x, hx⟩, ⟨w, hw⟩⟩, rfl⟩ := (Submodule.prodEquivOfIsCompl _ W hW).surjective b
    exact ⟨⟨w, hw⟩, by
      change π w = π (x + w); rw [hex, mem_ker] at hx; rw [map_add, hx, zero_add]⟩⟩
  let eW := LinearEquiv.ofBijective (π.comp W.subtype) hπW
  let e : (A × C) ≃ₗ[K] B :=
    ((LinearEquiv.ofInjective ι hι).prodCongr eW.symm).trans (Submodule.prodEquivOfIsCompl _ W hW)
  have hπ_e (p : A × C) : π (e p) = p.2 := by
    change π (ι p.1 + (eW.symm p.2 : B)) = p.2
    rw [map_add, mem_ker.mp (hex ▸ LinearMap.mem_range_self ι p.1), zero_add]
    exact eW.apply_symm_apply p.2
  have hcomp j : fB (e (finBasis K A j, 0)) = e (fA (finBasis K A j), 0) := by
    have he (a : A) : e (a, 0) = ι a := by simp [e]
    rw [he, he]; exact congr($h1 (finBasis K A j))
  have hsnd j : (e.symm (fB (e (0, finBasis K C j)))).2 = fC (finBasis K C j) := by
    rw [← hπ_e _, LinearEquiv.apply_symm_apply, ← LinearMap.comp_apply, ← h2,
      LinearMap.comp_apply, hπ_e]
  refine ⟨e, fun i j ↦ (finBasis K A).repr (e.symm (fB (e (0, finBasis K C j)))).1 i, ?_⟩
  ext (i | i) (j | j) <;> simp only [LinearMap.toMatrix_apply, LinearEquiv.conj_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm, Module.Basis.prod_apply,
    Matrix.fromBlocks, Matrix.of_apply]
  · simp only [Sum.elim_inl, LinearMap.coe_inl, Module.Basis.prod_repr_inl]
    change (finBasis K A).repr (e.symm (fB (e (finBasis K A j, 0)))).1 i = _
    rw [hcomp, LinearEquiv.symm_apply_apply, LinearMap.toMatrix_apply]
  · simp [Module.Basis.prod_repr_inl]
  · simp only [Sum.elim_inl, LinearMap.coe_inl, Module.Basis.prod_repr_inr]
    change (finBasis K C).repr (e.symm (fB (e (finBasis K A j, 0)))).2 i = 0
    rw [hcomp, LinearEquiv.symm_apply_apply, map_zero, Finsupp.zero_apply]
  · simp only [Sum.elim_inr, LinearMap.coe_inr, Module.Basis.prod_repr_inr]
    change (finBasis K C).repr (e.symm (fB (e (0, finBasis K C j)))).2 i = _
    rw [hsnd, LinearMap.toMatrix_apply]
omit [FiniteDimensional K B] in
/-- Trace additivity across any equivariant short exact sequence `0 → A → B → C → 0`. -/
theorem trace_eq_add_of_shortExact : trace K B fB = trace K A fA + trace K C fC := by
  obtain ⟨e, _, hmat⟩ := exists_blockTriangular_of_shortExact ι π hι hπ hex fA fB fC h1 h2
  rw [← LinearMap.trace_conj' fB e.symm,
    LinearMap.trace_eq_matrix_trace K ((finBasis K A).prod (finBasis K C)), hmat,
    LinearMap.trace_eq_matrix_trace K (finBasis K A),
    LinearMap.trace_eq_matrix_trace K (finBasis K C), Matrix.trace, Matrix.trace, Matrix.trace,
    Fintype.sum_sum_type]; simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]
/-- Characteristic polynomial multiplicativity across any equivariant short exact sequence. -/
theorem charpoly_eq_mul_of_shortExact : fB.charpoly = fA.charpoly * fC.charpoly := by
  obtain ⟨e, _, hmat⟩ := exists_blockTriangular_of_shortExact ι π hι hπ hex fA fB fC h1 h2
  rw [← LinearEquiv.charpoly_conj e.symm fB,
    ← LinearMap.charpoly_toMatrix _ ((finBasis K A).prod (finBasis K C)), hmat,
    Matrix.charpoly_fromBlocks_zero₂₁, LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix]
end ShortExact
end AuxLinear

/-! ### 1. Characteristic-Zero Graded-Cup Poincaré Duality, Reciprocity, and Diagonal Trace -/

section PoincareDuality
/-- Finite-dimensional graded cup-product space of dimension `d` with Poincaré pairing. -/
structure PoincareCupSpace (K : Type u) [Field K] (d : ℕ) (H : ℕ → Type v)
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, FiniteDimensional K (H i)] :
    Type (max u v) where
  /-- Graded Koszul-commutative cup-product algebra on `H`. -/
  alg : GradedCupAlgebra K H
  /-- Cohomological dimension bound `H i = 0` for `i > 2 * d`. -/
  vanish : ∀ i : ℕ, 2 * d < i → Subsingleton (H i)
  /-- Top-degree fundamental trace equivalence `tr : H (2 * d) ≃ₗ[K] K`. -/
  traceForm : FundamentalTraceForm K alg.toCompactCupModule d
  /-- Left nondegeneracy of the cup-trace pairing `⟨x, y⟩ = tr(x ⌣ y)`. -/
  nondegLeft : ∀ {i j : ℕ} (h : i + j = 2 * d) (x : H i),
    (∀ y : H j, traceForm.trace (alg.cup i j (2 * d) h x y) = 0) → x = 0

namespace PoincareCupSpace
variable {K : Type u} [Field K] {d : ℕ} {H : ℕ → Type v}
  [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, FiniteDimensional K (H i)]
/-- Bilinear Poincaré cup-trace pairing `⟨x, y⟩ = tr(x ⌣ y) ∈ K` for `i + j = 2 * d`. -/
@[expose] def pairing (P : PoincareCupSpace K d H) {i j : ℕ} (h : i + j = 2 * d) :
    H i →ₗ[K] H j →ₗ[K] K where
  toFun x := P.traceForm.trace.comp (P.alg.cup i j (2 * d) h x)
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp
/-- Evaluation formula for `PoincareCupSpace.pairing`. -/
@[simp] theorem pairing_apply (P : PoincareCupSpace K d H) {i j : ℕ} (h : i + j = 2 * d)
    (x : H i) (y : H j) : P.pairing h x y = P.traceForm.trace (P.alg.cup i j (2 * d) h x y) := rfl
/-- Koszul graded-commutativity `⟨x, y⟩ = (-1)^i * ⟨y, x⟩` for `i + j = 2 * d`. -/
theorem pairing_comm (P : PoincareCupSpace K d H) {i j : ℕ} (h₁ : i + j = 2 * d)
    (h₂ : j + i = 2 * d) (x : H i) (y : H j) :
    P.pairing h₁ x y = ((-1 : K) ^ i) * P.pairing h₂ y x := by
  simp only [pairing_apply]; rw [P.alg.cup_comm h₁ h₂ x y, map_zsmul,
    koszulSign_eq_neg_one_pow_of_add_eq_two_mul h₁, zsmul_eq_mul]; push_cast; rfl
/-- Right nondegeneracy of the Poincaré pairing from left nondegeneracy and Koszul symmetry. -/
theorem nondegRight (P : PoincareCupSpace K d H) {i j : ℕ} (h : i + j = 2 * d) (y : H j)
    (hy : ∀ x : H i, P.pairing h x y = 0) : y = 0 :=
  P.nondegLeft (add_comm i j ▸ h) y fun x ↦ by
    have h0 := hy x; rw [P.pairing_comm h (add_comm i j ▸ h) x y] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
/-- Left and right injectivity of the Poincaré cup-trace pairing. -/
theorem pairing_injective (P : PoincareCupSpace K d H) {i j : ℕ} (h : i + j = 2 * d) :
    Function.Injective (P.pairing h) ∧ Function.Injective (P.pairing h).flip :=
  ⟨LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx ↦
      P.nondegLeft h x fun y ↦ congr($hx y)),
   LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun y hy ↦
      P.nondegRight h y fun x ↦ congr($hy x))⟩
/-- Betti-number Poincaré symmetry `dim_K H^i = dim_K H^j` whenever `i + j = 2 * d`. -/
theorem finrank_eq_of_add (P : PoincareCupSpace K d H) {i j : ℕ} (h : i + j = 2 * d) :
    finrank K (H i) = finrank K (H j) :=
  le_antisymm
    ((Subspace.dual_finrank_eq (K := K) (V := H j)) ▸
      LinearMap.finrank_le_finrank_of_injective (P.pairing_injective h).1)
    ((Subspace.dual_finrank_eq (K := K) (V := H i)) ▸
      LinearMap.finrank_le_finrank_of_injective (P.pairing_injective h).2)
/-- Left Poincaré duality isomorphism `H i ≃ₗ[K] Module.Dual K (H j)` for `i + j = 2 * d`. -/
@[expose] def leftDualityEquiv (P : PoincareCupSpace K d H) {i j : ℕ} (h : i + j = 2 * d) :
    H i ≃ₗ[K] Module.Dual K (H j) :=
  LinearEquiv.ofBijective (P.pairing h) ⟨(P.pairing_injective h).1,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ((P.finrank_eq_of_add h).trans
      (Subspace.dual_finrank_eq (K := K) (V := H j)).symm)).mp (P.pairing_injective h).1⟩
/-- Right Poincaré duality isomorphism `H j ≃ₗ[K] Module.Dual K (H i)` for `i + j = 2 * d`. -/
@[expose] def rightDualityEquiv (P : PoincareCupSpace K d H) {i j : ℕ} (h : i + j = 2 * d) :
    H j ≃ₗ[K] Module.Dual K (H i) :=
  LinearEquiv.ofBijective (P.pairing h).flip ⟨(P.pairing_injective h).2,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ((P.finrank_eq_of_add h).symm.trans
      (Subspace.dual_finrank_eq (K := K) (V := H i)).symm)).mp (P.pairing_injective h).2⟩
/-- Evaluation of `rightDualityEquiv`. -/
@[simp] theorem rightDualityEquiv_apply (P : PoincareCupSpace K d H) {i j : ℕ} (h : i + j = 2 * d)
    (y : H j) (x : H i) : P.rightDualityEquiv h y x = P.pairing h x y := rfl
/-- Skew-symmetry of the middle-degree Poincaré pairing in odd dimension `d`. -/
theorem pairing_middle_skew_of_odd (P : PoincareCupSpace K d H) (hd : Odd d) (x y : H d) :
    P.pairing (two_mul d).symm x y = -P.pairing (two_mul d).symm y x := by
  rw [P.pairing_comm (two_mul d).symm (two_mul d).symm x y, Odd.neg_one_pow hd, neg_one_mul]
/-- Alternation `⟨x, x⟩ = 0` of the middle-degree pairing in odd dimension over `CharZero K`. -/
theorem pairing_middle_self_eq_zero_of_odd (P : PoincareCupSpace K d H) [CharZero K] (hd : Odd d)
    (x : H d) : P.pairing (two_mul d).symm x x = 0 :=
  (mul_eq_zero.mp (show (2 : K) * P.pairing (two_mul d).symm x x = 0 by
    rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr
      (P.pairing_middle_skew_of_odd hd x x))).resolve_left two_ne_zero
/-- Symmetry of the middle-degree Poincaré pairing in even dimension `d`. -/
theorem pairing_middle_symm_of_even (P : PoincareCupSpace K d H) (hd : Even d) (x y : H d) :
    P.pairing (two_mul d).symm x y = P.pairing (two_mul d).symm y x := by
  rw [P.pairing_comm (two_mul d).symm (two_mul d).symm x y, Even.neg_one_pow hd, one_mul]
end PoincareCupSpace

section RevCharpoly
variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
/-- Reversed characteristic polynomial `det(1 - t · T) ∈ K[t]` defined as `T.charpoly.reverse`. -/
@[expose] def revCharpoly (T : V →ₗ[K] V) : Polynomial K := T.charpoly.reverse
/-- Constant coefficient of `revCharpoly T` is `1`. -/
@[simp] theorem revCharpoly_coeff_zero (T : V →ₗ[K] V) : (revCharpoly T).coeff 0 = 1 := by
  rw [revCharpoly, coeff_zero_reverse]; exact T.charpoly_monic.leadingCoeff
/-- `revCharpoly T = 1` on any zero-dimensional vector space. -/
theorem revCharpoly_of_finrank_zero (hfr : finrank K V = 0) (T : V →ₗ[K] V) :
    revCharpoly T = 1 := by
  rw [revCharpoly, charpoly_subsingleton hfr T, reverse, natDegree_one, reflect_one, pow_zero]
/-- Matrix determinant formula `revCharpoly T = det(1 - X • A_T)` in any finite basis `b`. -/
theorem revCharpoly_eq_det_one_sub {n : ℕ} (b : Module.Basis (Fin n) K V) (T : V →ₗ[K] V) :
    revCharpoly T = (1 - (X : Polynomial K) • (toMatrix b b T).map C).det := by
  rw [revCharpoly, ← LinearMap.charpoly_toMatrix T b, Matrix.reverse_charpoly, Matrix.charpolyRev]
/-- Over an algebraically closed field `L`, `(revCharpoly T).map ι = ∏_{α} (1 - α X)`. -/
theorem revCharpoly_map_eq_prod_roots {L : Type*} [Field L] [IsAlgClosed L] (T : V →ₗ[K] V)
    (ι : K →+* L) : (revCharpoly T).map ι =
      ((T.charpoly.map ι).roots.map fun α ↦ 1 - C α * X).prod := by
  let b := finBasis K V
  have hmap : (revCharpoly T).map ι = (T.charpoly.map ι).reverse := by
    rw [revCharpoly_eq_det_one_sub b T, ← LinearMap.charpoly_toMatrix T b, ← Matrix.charpoly_map,
      Matrix.reverse_charpoly, Matrix.charpolyRev, ← coe_mapRingHom, RingHom.map_det]
    congr 1; ext i j; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, map_sub, coe_mapRingHom]; split_ifs <;> simp
  rw [hmap]; conv_lhs => rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (T.charpoly_monic.map ι)]
  induction (T.charpoly.map ι).roots using Multiset.induction_on with
  | empty => simp [reverse]
  | cons a s ih =>
    rw [map_cons, prod_cons, map_cons, prod_cons, reverse_mul_of_domain, ih]
    congr 1; ext n; rcases n with _ | _ | n <;> simp [reverse]
end RevCharpoly

/-- Graded cup-product endomorphism `F` of `P` with top-degree similitude multiplier `λ : Kˣ`. -/
structure GradedCupEndo {K : Type u} [Field K] {d : ℕ} {H : ℕ → Type v}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, FiniteDimensional K (H i)]
    (P : PoincareCupSpace K d H) (lam : Kˣ) : Type (max u v) where
  /-- Degree-`i` linear endomorphism `F_i : H i →ₗ[K] H i`. -/
  map : ∀ i : ℕ, H i →ₗ[K] H i
  /-- Unitality `F_0(1) = 1`. -/
  map_one : map 0 P.alg.one = P.alg.one
  /-- Cup-product multiplicativity `F_k(x ⌣ y) = F_i(x) ⌣ F_j(y)`. -/
  map_cup : ∀ {i j k : ℕ} (h : i + j = k) (x : H i) (y : H j),
    map k (P.alg.cup i j k h x y) = P.alg.cup i j k h (map i x) (map j y)
  /-- Top-degree trace multiplier law `tr(F_{2d}(u)) = λ * tr(u)`. -/
  trace_map_top :
    ∀ u : H (2 * d), P.traceForm.trace (map (2 * d) u) = (lam : K) * P.traceForm.trace u

namespace GradedCupEndo
variable {K : Type u} [Field K] {d : ℕ} {H : ℕ → Type v}
  [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, FiniteDimensional K (H i)]
  {P : PoincareCupSpace K d H} {lam : Kˣ} (F : GradedCupEndo P lam)
/-- Similitude identity `⟨F_i x, F_j y⟩ = λ * ⟨x, y⟩` for `i + j = 2 * d`. -/
theorem pairing_map {i j : ℕ} (h : i + j = 2 * d) (x : H i) (y : H j) :
    P.pairing h (F.map i x) (F.map j y) = (lam : K) * P.pairing h x y := by
  simp only [PoincareCupSpace.pairing_apply]; rw [← F.map_cup h x y, F.trace_map_top]
/-- Every degree-`i` component `F_i` is bijective. -/
theorem bijective_map (i : ℕ) : Function.Bijective (F.map i) := by
  by_cases hi : i ≤ 2 * d
  · have hinj : Function.Injective (F.map i) := LinearMap.ker_eq_bot.mp
      (LinearMap.ker_eq_bot'.mpr fun x hx ↦ P.nondegLeft (Nat.add_sub_of_le hi) x fun y ↦ by
        have hsim := F.pairing_map (Nat.add_sub_of_le hi) x y
        rw [hx, map_zero, LinearMap.zero_apply] at hsim
        exact (mul_eq_zero.mp hsim.symm).resolve_left lam.ne_zero)
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  · have := P.vanish i (by omega)
    exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
/-- Linear equivalence form `H i ≃ₗ[K] H i` of `F.map i`. -/
@[expose] def mapEquiv (i : ℕ) : H i ≃ₗ[K] H i :=
  LinearEquiv.ofBijective (F.map i) (F.bijective_map i)
/-- Characteristic polynomial duality `(F_j).charpoly = (λ • F_i⁻¹).charpoly` (`i + j = 2 * d`). -/
theorem charpoly_eq_smul_inv {i j : ℕ} (h : i + j = 2 * d) :
    (F.map j).charpoly = ((lam : K) • (F.mapEquiv i).symm.toLinearMap).charpoly := by
  have hconj : F.map j = (P.rightDualityEquiv h).symm.conj
      ((lam : K) • (F.mapEquiv i).symm.toLinearMap).dualMap := by
    ext y; apply (P.rightDualityEquiv h).injective; ext x
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, PoincareCupSpace.rightDualityEquiv_apply,
      LinearMap.dualMap_apply, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
    conv_lhs => rw [← (F.mapEquiv i).apply_symm_apply x]
    exact F.pairing_map h ((F.mapEquiv i).symm x) y
  rw [hconj, LinearEquiv.charpoly_conj, charpoly_dualMap]
/-- Determinant reciprocity `det(F_i) * det(F_j) = λ^{dim H_i}` for `i + j = 2 * d`. -/
theorem det_mul_det_eq_pow {i j : ℕ} (h : i + j = 2 * d) :
    det (F.map i) * det (F.map j) = (lam : K) ^ finrank K (H i) := by
  have h1 : det (F.map j) = det ((lam : K) • (F.mapEquiv i).symm.toLinearMap) := by
    have hc := congrArg (fun p ↦ p.coeff 0) (F.charpoly_eq_smul_inv h)
    simp only [coeff_zero_eq_eval_zero] at hc
    rw [det_sign_charpoly_eval_zero (F.map j), det_sign_charpoly_eval_zero _,
      P.finrank_eq_of_add h, hc]
  rw [h1, LinearMap.det_smul, ← mul_assoc, mul_comm (det (F.map i)), mul_assoc,
    ← LinearMap.det_comp,
    show (F.map i).comp (F.mapEquiv i).symm.toLinearMap = LinearMap.id from
      LinearMap.ext fun x ↦ (F.mapEquiv i).apply_symm_apply x, LinearMap.det_id, mul_one]
/-- Zero is never a root of `((F.map i).charpoly.map ι)` since `F.map i` is bijective. -/
theorem zero_not_mem_roots_charpoly {L : Type*} [Field L] (i : ℕ) (ι : K →+* L) :
    (0 : L) ∉ ((F.map i).charpoly.map ι).roots := fun h0 ↦ by
  have hP0 : ι ((F.map i).charpoly.eval 0) = 0 := by
    simpa using (mem_roots ((F.map i).charpoly_monic.map ι).ne_zero).mp h0
  exact (map_ne_zero_iff ι ι.injective).mpr (F.mapEquiv i).isUnit_det'.ne_zero (by
    rw [show (F.mapEquiv i).toLinearMap = F.map i from rfl,
      det_sign_charpoly_eval_zero (F.map i), map_mul, hP0, mul_zero])
end GradedCupEndo

section CanonicalDiagonal
variable {K : Type u} [Field K] {d : ℕ} {H : ℕ → Type v}
  [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)] [∀ i, FiniteDimensional K (H i)]
namespace PoincareCupSpace
/-- Canonical equivalence `H i ⊗[K] H j ≃ₗ[K] (H i →ₗ[K] H i)`, `x ⊗ₜ y ↦ (v ↦ ⟨v, y⟩ • x)`. -/
@[expose] def diagToEndEquiv (P : PoincareCupSpace K d H) {i j : ℕ} (h : i + j = 2 * d) :
    (H i ⊗[K] H j) ≃ₗ[K] (H i →ₗ[K] H i) :=
  ((TensorProduct.congr (LinearEquiv.refl K (H i)) (P.rightDualityEquiv h)).trans
    (TensorProduct.comm K (H i) (Module.Dual K (H i)))).trans
    (dualTensorHomEquivOfBasis (finBasis K (H i)))
/-- Basis-independent degree-`i` diagonal component `δ_i ∈ H i ⊗[K] H j` (`i + j = 2 * d`). -/
@[expose] def diagComponent (P : PoincareCupSpace K d H) {i j : ℕ} (h : i + j = 2 * d) :
    H i ⊗[K] H j := (P.diagToEndEquiv h).symm LinearMap.id
/-- Explicit expansion `δ_i = ∑_r b_r ⊗ₜ Φ_R⁻¹(b^*_r)` in ANY finite basis `b` of `H i`. -/
theorem diagComponent_eq_sum_basis (P : PoincareCupSpace K d H) {i j : ℕ} (h : i + j = 2 * d)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K (H i)) :
    P.diagComponent h = ∑ r : ι, b r ⊗ₜ[K] (P.rightDualityEquiv h).symm (b.dualBasis r) := by
  apply (P.diagToEndEquiv h).injective; rw [diagComponent, LinearEquiv.apply_symm_apply]; ext v
  simp only [LinearMap.id_apply, map_sum, LinearMap.sum_apply, diagToEndEquiv,
    LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.comm_tmul, dualTensorHomEquivOfBasis_apply, dualTensorHom_apply,
    rightDualityEquiv_apply]
  have hpair (r : ι) : P.pairing h v ((P.rightDualityEquiv h).symm (b.dualBasis r)) =
      b.repr v r := by
    have h1 := congr($((P.rightDualityEquiv h).apply_symm_apply (b.dualBasis r)) v)
    rwa [rightDualityEquiv_apply, Module.Basis.dualBasis_apply] at h1
  simp_rw [hpair]; exact (b.sum_repr v).symm
/-- Degree-`i` diagonal trace functional `tr_Δ : H i ⊗[K] H j →ₗ[K] K`, `x ⊗ₜ y ↦ ⟨x, y⟩`. -/
@[expose] def diagTrace (P : PoincareCupSpace K d H) {i j : ℕ} (h : i + j = 2 * d) :
    (H i ⊗[K] H j) →ₗ[K] K := TensorProduct.lift (P.pairing h)
/-- Degree-`i` trace identity `tr_Δ((T ⊗ id)(δ_i)) = Tr(T | H i)`. -/
theorem diagTrace_map_left_diagComponent (P : PoincareCupSpace K d H) {i j : ℕ}
    (h : i + j = 2 * d) (T : H i →ₗ[K] H i) :
    P.diagTrace h (TensorProduct.map T LinearMap.id (P.diagComponent h)) = trace K (H i) T := by
  let b := finBasis K (H i)
  rw [P.diagComponent_eq_sum_basis h b, map_sum, map_sum,
    LinearMap.trace_eq_matrix_trace K b T, Matrix.trace]
  refine sum_congr rfl fun r _ ↦ ?_
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, diagTrace, TensorProduct.lift.tmul,
    Matrix.diag_apply, LinearMap.toMatrix_apply]
  have h1 := congr($((P.rightDualityEquiv h).apply_symm_apply (b.dualBasis r)) (T (b r)))
  rwa [rightDualityEquiv_apply, Module.Basis.dualBasis_apply] at h1
/-- Canonical diagonal class `δ = ∑_{i=0}^{2d} (-1)^i δ_i ∈ ∏_{i=0}^{2d} (H^i ⊗_K H^{2d-i})`. -/
@[expose] def canonicalDiagonal (P : PoincareCupSpace K d H) :
    ∀ i : Fin (2 * d + 1), H i.1 ⊗[K] H (2 * d - i.1) :=
  fun i ↦ ((-1 : K) ^ i.1) • P.diagComponent (Nat.add_sub_of_le (Nat.le_of_lt_succ i.2))
/-- Total diagonal trace functional `∑_{i=0}^{2d} tr_Δ` on `∏_{i=0}^{2d} (H^i ⊗_K H^{2d-i})`. -/
@[expose] def totalDiagTrace (P : PoincareCupSpace K d H)
    (z : ∀ i : Fin (2 * d + 1), H i.1 ⊗[K] H (2 * d - i.1)) : K :=
  ∑ i : Fin (2 * d + 1), P.diagTrace (Nat.add_sub_of_le (Nat.le_of_lt_succ i.2)) (z i)
end PoincareCupSpace
/-- **Cohomological Lefschetz Trace Formula**: `tr_Δ((F^m ⊗ id)(δ)) = ∑ (-1)^i Tr(F_i^m)`. -/
theorem GradedCupEndo.lefschetz_trace_formula {P : PoincareCupSpace K d H} {lam : Kˣ}
    (F : GradedCupEndo P lam) (m : ℕ) :
    P.totalDiagTrace (fun i ↦ TensorProduct.map ((F.map i.1) ^ m) LinearMap.id
        (P.canonicalDiagonal i)) =
      ∑ i ∈ range (2 * d + 1), (-1 : K) ^ i * trace K (H i) ((F.map i) ^ m) := by
  unfold PoincareCupSpace.totalDiagTrace PoincareCupSpace.canonicalDiagonal
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (-1 : K) ^ i * trace K (H i) ((F.map i) ^ m))]
  refine sum_congr rfl fun i _ ↦ ?_
  dsimp only; rw [map_smul, map_smul, smul_eq_mul, P.diagTrace_map_left_diagComponent]
end CanonicalDiagonal
end PoincareDuality

/-! ### 2. `ellAdicCohom ℓ` Good-Reduction Specialization, Excision Additivity, and Models -/

section EllAdicSpecialization
open CategoryTheory CommRingCat
variable {ℓ : ℕ} [Fact ℓ.Prime] {R : CommRingCat}

end EllAdicSpecialization

/-- **Excision Alternating-Trace Additivity** across an `F`-equivariant `LocalSupportComplex`. -/
theorem alternatingTrace_add_of_localSupportComplex {K : Type u} [Field K] {HUc HX HZ : ℕ → Type v}
    [∀ i, AddCommGroup (HUc i)] [∀ i, Module K (HUc i)] [∀ i, FiniteDimensional K (HUc i)]
    [∀ i, AddCommGroup (HX i)] [∀ i, Module K (HX i)] [∀ i, FiniteDimensional K (HX i)]
    [∀ i, AddCommGroup (HZ i)] [∀ i, Module K (HZ i)]
    (C : LocalSupportComplex K HUc HX HZ)
    (fU : ∀ i, HUc i →ₗ[K] HUc i) (fX : ∀ i, HX i →ₗ[K] HX i) (fZ : ∀ i, HZ i →ₗ[K] HZ i)
    (hfg : ∀ i, (fX i).comp (C.forgetSupport i) = (C.forgetSupport i).comp (fU i))
    (hres : ∀ i, (fZ i).comp (C.restrictOpen i) = (C.restrictOpen i).comp (fX i))
    (hcon : ∀ i, (fU (i + 1)).comp (C.excisionConnecting i) = (C.excisionConnecting i).comp (fZ i))
    {N : ℕ} (hvan : Subsingleton (HUc (N + 1))) (m : ℕ) :
    (∑ i ∈ range (N + 1), (-1 : K) ^ i * trace K (HX i) ((fX i) ^ m)) =
      (∑ i ∈ range (N + 1), (-1 : K) ^ i * trace K (HUc i) ((fU i) ^ m)) +
      (∑ i ∈ range (N + 1), (-1 : K) ^ i * trace K (HZ i) ((fZ i) ^ m)) := by
  let gU i := (fU i) ^ m; let gX i := (fX i) ^ m; let gZ i := (fZ i) ^ m
  have hgfg i := linearMap_pow_comp _ _ _ (hfg i) m
  have hgres i := linearMap_pow_comp _ _ _ (hres i) m
  have hgcon i := linearMap_pow_comp _ _ _ (hcon i) m
  let Ksub i := LinearMap.ker (C.forgetSupport i); let Isub i := LinearMap.range (C.forgetSupport i)
  let Jsub i := LinearMap.range (C.restrictOpen i)
  let fK i : Ksub i →ₗ[K] Ksub i := (gU i).restrict fun u hu ↦ by
    rw [mem_ker] at hu ⊢; rw [← LinearMap.comp_apply, ← hgfg i, LinearMap.comp_apply, hu, map_zero]
  let fI i : Isub i →ₗ[K] Isub i := (gX i).restrict fun _ ⟨u, hu⟩ ↦
    ⟨gU i u, hu ▸ (congr($(hgfg i) u)).symm⟩
  let fJ i : Jsub i →ₗ[K] Jsub i := (gZ i).restrict fun _ ⟨x, hx⟩ ↦
    ⟨gX i x, hx ▸ (congr($(hgres i) x)).symm⟩
  have hstep i : trace K (HUc i) (gU i) - trace K (HX i) (gX i) + trace K (HZ i) (gZ i) =
      trace K (Ksub i) (fK i) + trace K (Ksub (i + 1)) (fK (i + 1)) := by
    have hs1 := trace_eq_add_of_shortExact (Ksub i).subtype (C.forgetSupport i).rangeRestrict
      (Ksub i).injective_subtype (LinearMap.surjective_rangeRestrict _)
      (by ext u; simp [Ksub, mem_ker]) (fK i) (gU i) (fI i) rfl
      (LinearMap.ext fun u ↦ Subtype.ext (congr($(hgfg i) u)))
    have hs2 := trace_eq_add_of_shortExact (Isub i).subtype (C.restrictOpen i).rangeRestrict
      (Isub i).injective_subtype (LinearMap.surjective_rangeRestrict _)
      (by ext x; dsimp only [Isub]; rw [range_subtype, C.exact_ambient i]; simp [mem_ker])
      (fI i) (gX i) (fJ i) rfl (LinearMap.ext fun x ↦ Subtype.ext (congr($(hgres i) x)))
    have hs3 := trace_eq_add_of_shortExact (Jsub i).subtype ((C.excisionConnecting i).codRestrict
      (Ksub (i + 1)) fun z ↦ by
        dsimp only [Ksub]; rw [← C.exact_local i]; exact LinearMap.mem_range_self _ z)
      (Jsub i).injective_subtype (fun ⟨_, hu⟩ ↦ by
        dsimp only [Ksub] at hu; rw [← C.exact_local i] at hu
        obtain ⟨z, hz⟩ := hu; exact ⟨z, Subtype.ext hz⟩)
      (by ext z; dsimp only [Jsub]; rw [range_subtype, C.exact_open i]; simp [mem_ker])
      (fJ i) (gZ i) (fK (i + 1)) rfl (LinearMap.ext fun z ↦ Subtype.ext (congr($(hgcon i) z)))
    rw [hs1, hs2, hs3]; ring
  have htele : (∑ i ∈ range (N + 1), (-1 : K) ^ i *
      (trace K (HUc i) (gU i) - trace K (HX i) (gX i) +
      trace K (HZ i) (gZ i))) = (-1 : K) ^ 0 * trace K (Ksub 0) (fK 0) -
        (-1 : K) ^ (N + 1) * trace K (Ksub (N + 1)) (fK (N + 1)) := by
    rw [sum_congr rfl fun i _ ↦ show (-1 : K) ^ i *
        (trace K (HUc i) (gU i) - trace K (HX i) (gX i) +
        trace K (HZ i) (gZ i)) = (-1 : K) ^ i * trace K (Ksub i) (fK i) -
        (-1 : K) ^ (i + 1) * trace K (Ksub (i + 1)) (fK (i + 1)) by rw [hstep i, pow_succ]; ring,
      Finset.sum_range_sub' (fun i ↦ (-1 : K) ^ i * trace K (Ksub i) (fK i))]
  rw [trace_subsingleton ⟨fun a b ↦ Subtype.ext (C.injective_forget_zero
      ((mem_ker.mp a.2).trans (mem_ker.mp b.2).symm))⟩ _,
    trace_subsingleton ⟨fun _ _ ↦ Subtype.ext (hvan.elim _ _)⟩ _, mul_zero, mul_zero, sub_self]
    at htele
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib] at htele
  exact eq_of_sub_eq_zero (by linear_combination -htele)

section ProjectiveInstantiations
variable (K : Type u) [Field K]
private lemma finite_subsingleton {M : Type*} [AddCommGroup M] [Module K M] [Subsingleton M] :
    FiniteDimensional K M :=
  Module.finite_def.mpr (by rw [Subsingleton.elim (⊤ : Submodule K M) ⊥]; exact Submodule.fg_bot)
/-- Scoped `FiniteDimensional` instance on `FiniteEtaleCohomMod K m i`. -/
scoped instance instFiniteDimensionalFiniteEtale (m i : ℕ) :
    FiniteDimensional K (FiniteEtaleCohomMod K m i) := by
  by_cases hi : i = 0
  · subst hi; exact Module.Finite.equiv (FiniteEtaleCohomMod.degZeroEquiv K m).symm
  · have : Subsingleton (FiniteEtaleCohomMod K m i) :=
      ⟨fun x y ↦ FiniteEtaleCohomMod.ext ((x.vanish hi).trans (y.vanish hi).symm)⟩
    exact finite_subsingleton K
/-- Scoped `FiniteDimensional` instance on `ProjCohomMod K d i`. -/
scoped instance instFiniteDimensionalProj (d i : ℕ) : FiniteDimensional K (ProjCohomMod K d i) := by
  by_cases hi : i % 2 = 0 ∧ i ≤ 2 * d
  · rw [← show 2 * (i / 2) = i by omega]
    exact Module.Finite.equiv (ProjCohomMod.evenDegEquiv K (by omega : i / 2 ≤ d)).symm
  · have := ProjCohomMod.subsingleton_of_not_even_le (R := K) hi; exact finite_subsingleton K
/-- Poincaré cup space of a point `Spec k` (`d = 0`). -/
@[expose] def specPoincareSpace : PoincareCupSpace K 0 (FiniteEtaleCohomMod K 1) where
  alg := finiteEtaleCupAlgebra K 1
  vanish _ hi := ⟨fun x y ↦ FiniteEtaleCohomMod.ext
    ((x.vanish (by omega)).trans (y.vanish (by omega)).symm)⟩
  traceForm := pointTraceForm K
  nondegLeft {i j} h x hx := by
    have : i = 0 ∧ j = 0 := by omega
    rcases this with ⟨rfl, rfl⟩; apply FiniteEtaleCohomMod.ext; ext ⟨s, hs⟩
    have : s = 0 := by omega
    subst this; have h1 := hx (finiteEtaleCupAlgebra K 1).one
    change x.vec 0 * 1 = 0 at h1; simpa using h1
/-- Frobenius endomorphism on `Spec k` (`λ = 1`). -/
@[expose] def specFrobEndo : GradedCupEndo (specPoincareSpace K) 1 where
  map _ := LinearMap.id; map_one := rfl; map_cup _ _ _ := rfl; trace_map_top _ := (one_mul _).symm
/-- Exact Lefschetz trace `N_m(Spec k) = 1` for every `m : ℕ`. -/
theorem spec_lefschetz_trace (m : ℕ) :
    (specPoincareSpace K).totalDiagTrace (fun i ↦ TensorProduct.map
        (((specFrobEndo K).map i.1) ^ m) LinearMap.id ((specPoincareSpace K).canonicalDiagonal i)) =
      1 := by
  rw [(specFrobEndo K).lefschetz_trace_formula m]
  simp only [Nat.mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
    specFrobEndo]
  rw [show (LinearMap.id : FiniteEtaleCohomMod K 1 0 →ₗ[K] _) = (1 : K) • LinearMap.id from
      (one_smul _ _).symm, trace_smul_id_pow, one_pow, one_mul,
    (FiniteEtaleCohomMod.degZeroEquiv K 1).finrank_eq, Module.finrank_fin_fun, Nat.cast_one]
/-- Poincaré cup space of projective space `ℙ^d_k` over `K` in arbitrary dimension `d`. -/
@[expose] def projSpacePoincare (d : ℕ) : PoincareCupSpace K d (ProjCohomMod K d) where
  alg := projectiveCupAlgebra K d
  vanish _ hi := ProjCohomMod.subsingleton_of_not_even_le fun _ ↦ by omega
  traceForm := projectiveTraceForm K d
  nondegLeft {i j} h x hx := by
    apply ProjCohomMod.ext; by_cases hi : i % 2 = 0 ∧ i ≤ 2 * d
    · have hxy := hx ⟨1, fun hnot ↦ False.elim (hnot ⟨by omega, by omega⟩)⟩
      change (if (2 * d) % 2 = 0 ∧ 2 * d ≤ 2 * d then x.coeff * 1 else 0) = 0 at hxy
      simpa [show (2 * d) % 2 = 0 ∧ 2 * d ≤ 2 * d by omega] using hxy
    · exact x.vanish hi
/-- Geometric Frobenius endomorphism on `ℙ^d_k` acting by `q^r` on `H^{2r}` (`λ = q^d`). -/
@[expose] def projSpaceFrobEndo (d : ℕ) (q : Kˣ) :
    GradedCupEndo (projSpacePoincare K d) (q ^ d) where
  map i := ((q : K) ^ (i / 2)) • LinearMap.id
  map_one := ProjCohomMod.ext (by change (q : K) ^ (0 / 2) * 1 = 1; simp)
  map_cup {i j k} h x y := by
    apply ProjCohomMod.ext
    change (q : K) ^ (k / 2) * (if k % 2 = 0 ∧ k ≤ 2 * d then x.coeff * y.coeff else 0) =
      if k % 2 = 0 ∧ k ≤ 2 * d then ((q : K) ^ (i / 2) * x.coeff) * ((q : K) ^ (j / 2) * y.coeff)
      else 0
    by_cases hk : k % 2 = 0 ∧ k ≤ 2 * d
    · simp only [hk, and_self, ite_true]
      by_cases hi : i % 2 = 0 ∧ i ≤ 2 * d
      · rw [show k / 2 = i / 2 + j / 2 by omega, pow_add]; ring
      · rw [x.vanish hi]; ring
    · simp [hk]
  trace_map_top u := by
    change ((q : K) ^ ((2 * d) / 2) * u.coeff) = ((q ^ d : Kˣ) : K) * u.coeff
    rw [Nat.mul_div_right d (by omega : 0 < 2), Units.val_pow_eq_pow_val]
/-- Degree-`i` component formula for `projSpaceFrobEndo`. -/
@[simp] theorem projSpaceFrobEndo_map (d : ℕ) (q : Kˣ) (i : ℕ) :
    (projSpaceFrobEndo K d q).map i = ((q : K) ^ (i / 2)) • LinearMap.id := rfl
/-- Even-degree Betti number `dim_K H^{2r}(ℙ^d) = 1` for `r ≤ d`. -/
theorem projCohom_finrank_even (d r : ℕ) (hr : r ≤ d) :
    finrank K (ProjCohomMod K d (2 * r)) = 1 := by
  rw [(ProjCohomMod.evenDegEquiv K hr).finrank_eq, Module.finrank_self]
/-- Exact Lefschetz trace `N_m(ℙ¹_k) = 1 + q^m` for every `m : ℕ`. -/
theorem projLine_lefschetz_trace (q : Kˣ) (m : ℕ) :
    (projSpacePoincare K 1).totalDiagTrace (fun i ↦ TensorProduct.map
        (((projSpaceFrobEndo K 1 q).map i.1) ^ m) LinearMap.id
        ((projSpacePoincare K 1).canonicalDiagonal i)) = 1 + (q : K) ^ m := by
  rw [(projSpaceFrobEndo K 1 q).lefschetz_trace_formula m]
  simp only [projSpaceFrobEndo, trace_smul_id_pow, sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add]
  have := ProjCohomMod.subsingleton_of_not_even_le (R := K) (d := 1) (i := 1) (by omega)
  rw [projCohom_finrank_even K 1 0 (by omega), Module.finrank_zero_of_subsingleton,
    projCohom_finrank_even K 1 1 le_rfl]; norm_num
/-- Degree-`i` cohomology carrier `{S : Finset (Fin d) // 2 * S.card = i} → K` of `(ℙ¹_k)^d`. -/
abbrev ProjLinePowMod (d i : ℕ) : Type u := {S : Finset (Fin d) // 2 * S.card = i} → K
/-- Zero-extension of a `ProjLinePowMod K d i` vector to all subsets `T : Finset (Fin d)`. -/
@[expose] def projLinePowExt {d i : ℕ} (x : ProjLinePowMod K d i) (T : Finset (Fin d)) : K :=
  if hT : 2 * T.card = i then x ⟨T, hT⟩ else 0
/-- Exact Betti number `dim_K H^{2r}((ℙ¹)^d) = Nat.choose d r`. -/
theorem projLinePowMod_finrank_even (d r : ℕ) :
    finrank K (ProjLinePowMod K d (2 * r)) = Nat.choose d r := by
  rw [Module.finrank_fintype_fun_eq_card]
  have hcard : Fintype.card {S : Finset (Fin d) // 2 * S.card = 2 * r} =
      (Finset.powersetCard r (Finset.univ : Finset (Fin d))).card := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr
      { toFun := fun ⟨S, hS⟩ ↦ ⟨S, mem_powersetCard.mpr ⟨subset_univ S, by omega⟩⟩
        invFun := fun ⟨S, hS⟩ ↦ ⟨S, by rw [(mem_powersetCard.mp hS).2]⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
private lemma powerset_conv_assoc {d : ℕ} (x y z : Finset (Fin d) → K) (S : Finset (Fin d)) :
    (∑ U ∈ S.powerset, (∑ T ∈ U.powerset, x T * y (U \ T)) * z (S \ U)) =
      ∑ T ∈ S.powerset, x T * ∑ V ∈ (S \ T).powerset, y V * z ((S \ T) \ V) := by
  simp only [sum_mul, mul_sum, Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 \ p.2⟩)
    (fun ⟨_, _⟩ hp ↦ by
      simp only [mem_sigma, mem_powerset] at hp ⊢
      exact ⟨hp.2.trans hp.1, Finset.sdiff_subset_sdiff hp.1 Finset.Subset.rfl⟩)
    (fun ⟨U₁, T₁⟩ hp₁ ⟨U₂, T₂⟩ hp₂ hpeq ↦ by
      simp only [mem_sigma, mem_powerset] at hp₁ hp₂
      have hT : T₁ = T₂ := congrArg Sigma.fst hpeq; subst hT
      have hU : U₁ = U₂ := by rw [← Finset.sdiff_union_of_subset hp₁.2,
        ← Finset.sdiff_union_of_subset hp₂.2, show U₁ \ T₁ = U₂ \ T₁ by simpa using hpeq]
      subst hU; rfl)
    (fun ⟨T, V⟩ hp ↦ by
      simp only [mem_sigma, mem_powerset] at hp
      refine ⟨⟨T ∪ V, T⟩, by simp only [mem_sigma, mem_powerset]; exact
        ⟨Finset.union_subset hp.1 (hp.2.trans sdiff_subset), Finset.subset_union_left⟩, ?_⟩
      simp [Finset.union_sdiff_cancel_left (Disjoint.mono_right hp.2 disjoint_sdiff_self_right)])
    (fun ⟨U, T⟩ hp ↦ by
      have hTU : T ⊆ U := mem_powerset.mp (mem_sigma.mp hp).2
      rw [show (S \ T) \ (U \ T) = S \ U by ext a; simp only [Finset.mem_sdiff]; exact
        ⟨fun ⟨⟨hs, ht⟩, hu⟩ ↦ ⟨hs, fun h ↦ hu ⟨h, ht⟩⟩,
         fun ⟨hs, hu⟩ ↦ ⟨⟨hs, fun ht ↦ hu (hTU ht)⟩, fun h ↦ hu h.1⟩⟩, mul_assoc])
private lemma projLinePowExt_conv {d i j k : ℕ} (h : i + j = k) (x : ProjLinePowMod K d i)
    (y : ProjLinePowMod K d j) (U : Finset (Fin d)) :
    projLinePowExt K (fun (U' : {A : Finset (Fin d) // 2 * A.card = k}) ↦
      ∑ T ∈ U'.1.powerset, projLinePowExt K x T * projLinePowExt K y (U'.1 \ T)) U =
    ∑ T ∈ U.powerset, projLinePowExt K x T * projLinePowExt K y (U \ T) := by
  by_cases hU : 2 * U.card = k
  · simp [projLinePowExt, hU]
  · simp only [projLinePowExt, hU, dite_false]; symm
    refine sum_eq_zero fun T hT ↦ ?_
    have := card_sdiff_add_card_eq_card (mem_powerset.mp hT); split_ifs <;> first | omega | ring
/-- Graded cup-product algebra `H^•((ℙ¹)^d, K) = K[h_1, …, h_d]/(h_1^2, …, h_d^2)`. -/
@[expose] def projLinePowCupAlgebra (d : ℕ) : GradedCupAlgebra K (ProjLinePowMod K d) where
  one _ := 1
  cup _ _ _ _ := LinearMap.mk₂ K
    (fun x y S ↦ ∑ T ∈ S.1.powerset, projLinePowExt K x T * projLinePowExt K y (S.1 \ T))
    (fun _ _ _ ↦ _root_.funext fun _ ↦ by
      simp only [projLinePowExt, Pi.add_apply, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring)
    (fun _ _ _ ↦ _root_.funext fun _ ↦ by
      simp only [projLinePowExt, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring)
    (fun _ _ _ ↦ _root_.funext fun _ ↦ by
      simp only [projLinePowExt, Pi.add_apply, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring)
    (fun _ _ _ ↦ _root_.funext fun _ ↦ by
      simp only [projLinePowExt, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun _ _ ↦ by split_ifs <;> ring)
  one_cup _ x := _root_.funext fun S ↦ by
    dsimp only [LinearMap.mk₂_apply]; rw [sum_eq_single ∅]
    · simp [projLinePowExt, S.2]
    · intro T _ hne; simp [projLinePowExt, show 2 * T.card ≠ 0 from
        fun hc ↦ hne (Finset.card_eq_zero.mp (by omega))]
    · exact fun h ↦ (h (Finset.empty_mem_powerset S.1)).elim
  cup_one i x := _root_.funext fun S ↦ by
    dsimp only [LinearMap.mk₂_apply]; rw [sum_eq_single S.1]
    · simp [projLinePowExt, S.2]
    · intro T hT hne; simp [projLinePowExt, show 2 * T.card ≠ i from fun hc ↦ hne
        (Finset.eq_of_subset_of_card_le (mem_powerset.mp hT) (by have := S.2; omega))]
    · exact fun h ↦ (h (Finset.mem_powerset_self S.1)).elim
  cup_assoc h₁ _ h₃ _ x y z := _root_.funext fun S ↦ by
    dsimp only [LinearMap.mk₂_apply]
    have h1 := projLinePowExt_conv K h₁ x y; have h2 := projLinePowExt_conv K h₃ y z
    simp_rw [h1, h2]
    exact powerset_conv_assoc K _ _ _ S.1
  cup_comm {i j _} _ _ x y := _root_.funext fun S ↦ by
    dsimp only [LinearMap.mk₂_apply, Pi.smul_apply]
    by_cases hi : i % 2 = 0
    · rw [show koszulSign i j = 1 by rw [show i = 2 * (i / 2) by omega, koszulSign_even_left],
        one_zsmul]
      exact Finset.sum_bij (fun T _ ↦ S.1 \ T) (fun _ _ ↦ mem_powerset.mpr sdiff_subset)
        (fun _ h₁ _ h₂ heq ↦ by rw [← Finset.sdiff_sdiff_eq_self (mem_powerset.mp h₁),
          ← Finset.sdiff_sdiff_eq_self (mem_powerset.mp h₂), heq])
        (fun T hT ↦ ⟨S.1 \ T, mem_powerset.mpr sdiff_subset,
          Finset.sdiff_sdiff_eq_self (mem_powerset.mp hT)⟩)
        (fun T hT ↦ by rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hT), mul_comm])
    · rw [sum_eq_zero (fun T _ ↦ by simp [projLinePowExt, show 2 * T.card ≠ i by omega]),
        sum_eq_zero (fun T _ ↦ by simp [projLinePowExt, show 2 * (S.1 \ T).card ≠ i by omega]),
        smul_zero]
/-- Top-degree fundamental trace form `H^{2d}((ℙ¹)^d, K) ≃ₗ[K] K` evaluating at `Finset.univ`. -/
@[expose] def projLinePowTraceForm (d : ℕ) :
    FundamentalTraceForm K (projLinePowCupAlgebra K d).toCompactCupModule d where
  traceEquiv :=
    { toFun := fun x ↦ x ⟨Finset.univ, by simp⟩, invFun := fun a _ ↦ a
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, right_inv := fun _ ↦ rfl
      left_inv := fun x ↦ _root_.funext fun ⟨S, hS⟩ ↦ by
        have hu : S = Finset.univ := Finset.eq_univ_of_card S (by rw [Fintype.card_fin]; omega)
        subst hu; rfl }
/-- Poincaré cup space of the `d`-fold product `(ℙ¹_k)^d` over `K`. -/
@[expose] def projLinePowPoincare (d : ℕ) : PoincareCupSpace K d (ProjLinePowMod K d) where
  alg := projLinePowCupAlgebra K d
  vanish i hi := ⟨fun _ _ ↦ _root_.funext fun ⟨S, hS⟩ ↦ by
    have : S.card ≤ d := by simpa using Finset.card_le_univ S
    omega⟩
  traceForm := projLinePowTraceForm K d
  nondegLeft {i j} h x hx := _root_.funext fun ⟨T, hT⟩ ↦ by
    let y : ProjLinePowMod K d j := fun U ↦ if U.1 = Finset.univ \ T then 1 else 0
    have hxy := hx y
    dsimp only [projLinePowTraceForm, projLinePowCupAlgebra, FundamentalTraceForm.trace,
      LinearMap.mk₂_apply, LinearEquiv.coe_coe, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk] at hxy
    rw [sum_eq_single T] at hxy
    · have hj : 2 * (Finset.univ \ T).card = j := by
        have := card_sdiff_add_card_eq_card (subset_univ T)
        rw [Finset.card_univ, Fintype.card_fin] at this; omega
      simpa [projLinePowExt, hT, hj, y] using hxy
    · intro U _ hne
      have hne' : Finset.univ \ U ≠ Finset.univ \ T := fun heq ↦ hne (by
        rw [← sdiff_sdiff_eq_self (subset_univ U), ← sdiff_sdiff_eq_self (subset_univ T), heq])
      simp [projLinePowExt, y, hne']
    · exact fun hnot ↦ (hnot (mem_powerset.mpr (subset_univ T))).elim
/-- Geometric Frobenius endomorphism on `(ℙ¹_k)^d` acting by `q^r` on `H^{2r}` (`λ = q^d`). -/
@[expose] def projLinePowFrobEndo (d : ℕ) (q : Kˣ) :
    GradedCupEndo (projLinePowPoincare K d) (q ^ d) where
  map i := ((q : K) ^ (i / 2)) • LinearMap.id
  map_one := _root_.funext fun _ ↦ by dsimp only [projLinePowPoincare, projLinePowCupAlgebra]; simp
  map_cup {i j k} h x y := _root_.funext fun S ↦ by
    dsimp only [projLinePowPoincare, projLinePowCupAlgebra, LinearMap.smul_apply,
      LinearMap.id_apply, Pi.smul_apply, smul_eq_mul, LinearMap.mk₂_apply]
    rw [mul_sum]; refine sum_congr rfl fun T _ ↦ ?_
    by_cases hT : 2 * T.card = i
    · by_cases hU : 2 * (S.1 \ T).card = j
      · rw [show k / 2 = i / 2 + j / 2 by omega]
        simp only [projLinePowExt, hT, hU, dite_true, Pi.smul_apply, smul_eq_mul, pow_add]; ring
      · simp [projLinePowExt, hT, hU]
    · simp [projLinePowExt, hT]
  trace_map_top u := by
    dsimp only [projLinePowPoincare, projLinePowTraceForm, FundamentalTraceForm.trace,
      LinearMap.smul_apply, LinearMap.id_apply, Pi.smul_apply, smul_eq_mul, LinearEquiv.coe_coe,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Nat.mul_div_right d (by omega : 0 < 2), Units.val_pow_eq_pow_val]
/-- Exact Lefschetz trace `N_m((ℙ¹_k)^d) = (1 + q^m)^d` for all `d, m : ℕ`. -/
theorem projLinePow_lefschetz_trace (d : ℕ) (q : Kˣ) (m : ℕ) :
    (projLinePowPoincare K d).totalDiagTrace (fun i ↦ TensorProduct.map
        (((projLinePowFrobEndo K d q).map i.1) ^ m) LinearMap.id
        ((projLinePowPoincare K d).canonicalDiagonal i)) = (1 + (q : K) ^ m) ^ d := by
  rw [(projLinePowFrobEndo K d q).lefschetz_trace_formula m]
  simp only [projLinePowFrobEndo, trace_smul_id_pow]
  have hsum : ∀ n (f : ℕ → K), (∀ r, f (2 * r + 1) = 0) →
      ∑ i ∈ range (2 * n + 1), f i = ∑ r ∈ range (n + 1), f (2 * r) := fun n f ho ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih,
        ho k, add_zero, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
        sum_range_succ (fun r ↦ f (2 * r)) (k + 1)]
  rw [hsum d _ (fun r ↦ by
    have : Subsingleton (ProjLinePowMod K d (2 * r + 1)) :=
      ⟨fun _ _ ↦ _root_.funext fun ⟨_, hS⟩ ↦ by omega⟩
    rw [Module.finrank_zero_of_subsingleton]; simp), add_comm (1 : K), add_pow]
  refine sum_congr rfl fun r _ ↦ ?_
  rw [Nat.mul_div_right _ (by omega : 0 < 2), pow_mul, neg_one_sq, one_pow, one_mul,
    projLinePowMod_finrank_even, ← pow_mul, ← pow_mul, mul_comm r m, one_pow, mul_one]
end ProjectiveInstantiations

end PaperLib.AlgebraicGeometry.Cohomology.Etale.PoincareTraceBase
