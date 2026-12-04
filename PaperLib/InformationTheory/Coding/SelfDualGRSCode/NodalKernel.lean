module

import PaperLib.FieldTheory.Finite.QuadraticSquareRoot
public import PaperLib.InformationTheory.Coding.ReedSolomon

import TauCeti.InformationTheory.Coding.GeneratorParityCheck

/-!
# Vandermonde Nodal Kernels, Self-Dual GRS Criteria, and Quadratic Subfield Descent

This module develops the parity-check Vandermonde right-kernel theory of Generalized Reed–Solomon
codes, the exact necessary-and-sufficient nodal-square criterion for Euclidean self-duality of
even-length GRS codes, and Galois Frobenius descent for subfield solutions of codimension-one
linear systems over quadratic finite field extensions.

## Main definitions

* `PaperLib.FiniteField.frobeniusSubfieldEnd`: the `q`-th power Frobenius endomorphism on a
  finite field extension `E / K` (`q = Fintype.card K`).
* `PaperLib.Coding.grsParityVandermonde`: the `(n - 1) × n` parity-check Vandermonde matrix
  associated to an evaluation locus `α`.
* `PaperLib.Coding.frobPowVec`, `PaperLib.Coding.frobPowMatrix`, and `PaperLib.Coding.AreRowEquiv`:
  entrywise `q`-th power maps on vectors and matrices and row-equivalence of matrices.

## Main results

* **Fixed subfield of Frobenius**: `PaperLib.FiniteField.mem_range_algebraMap_iff_pow_card_eq` and
  `PaperLib.FiniteField.card_eq_sq_of_finrank_eq_two`.
* **Vandermonde nodal kernel & polynomial orthogonality**:
  `PaperLib.Coding.ker_mulVecLin_grsParityVandermonde_eq_span`,
  `PaperLib.Coding.mulVec_grsParityVandermonde_eq_zero_iff`,
  `PaperLib.Coding.finrank_ker_mulVecLin_grsParityVandermonde`,
  `PaperLib.Coding.linearIndependent_row_grsParityVandermonde`,
  `PaperLib.Coding.rank_grsParityVandermonde`, and
  `PaperLib.Coding.sum_eval_mul_grsNodalUnit_mul_eval_eq_zero`.
* **Exact Euclidean self-duality criterion**: `PaperLib.Coding.isSelfDual_grsCode_half_iff` and
  `PaperLib.Coding.exists_isSelfDual_grsCode_half_iff_exists_isSquare`.
* **Subfield-kernel descent over quadratic finite field extensions**:
  `PaperLib.Coding.areRowEquiv_iff_generatedBy_eq_of_linearIndependent`,
  `PaperLib.Coding.exists_ne_zero_subfield_ker_iff_forall_frobPowVec`,
  `PaperLib.Coding.forall_frobPowVec_ker_iff_areRowEquiv_frobPowMatrix`,
  `PaperLib.Coding.exists_ne_zero_subfield_ker_iff_areRowEquiv_frobPowMatrix`, and
  `PaperLib.Coding.exists_mds_isSelfDual_grsCode_of_subfield_ker`.

## References

* A. Zhang and K. Feng, *A Unified Approach to Construct MDS Self-Dual Codes via Reed-Solomon
  Codes*, IEEE Trans. Inform. Theory **66** (2020), no. 6, 3650–3656,
  DOI: 10.1109/TIT.2020.2963975.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library **16**, North-Holland, Amsterdam, 1977, ISBN 0-444-85193-3.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press, 1996,
  DOI: 10.1017/CBO9780511525926.
-/

public section

noncomputable section

open Module Polynomial Matrix
open scoped Matrix

/-! ### Fixed subfield of Frobenius in finite field extensions -/

namespace PaperLib.FiniteField

open _root_.FiniteField

section QuadraticFixedField

/-- Over any finite field `K` and `K`-algebra field `E`, an element `x : E` lies in
`Set.range (algebraMap K E)` if and only if `x ^ Fintype.card K = x`. -/
theorem mem_range_algebraMap_iff_pow_card_eq {K E : Type*} [Field K] [Fintype K] [Field E]
    [Algebra K E] (x : E) :
    x ∈ Set.range (algebraMap K E) ↔ x ^ Fintype.card K = x := by
  classical
  constructor
  · rintro ⟨a, rfl⟩
    rw [← map_pow, _root_.FiniteField.pow_card]
  · intro hx
    set r := Fintype.card K
    have hr1 : 1 < r := Fintype.one_lt_card
    let P : E[X] := X ^ r - X
    have hP0 : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hr1
    let S : Finset E := Finset.univ.image (algebraMap K E)
    by_cases hxS : x ∈ S
    · obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hxS
      exact ⟨a, ha⟩
    · exfalso
      have hroots : insert x S ⊆ P.roots.toFinset := by
        intro z hz
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
        rcases Finset.mem_insert.mp hz with rfl | hzS
        · simp [P, hx]
        · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hzS
          simp only [P, eval_sub, eval_pow, eval_X]
          rw [← map_pow, _root_.FiniteField.pow_card, sub_self]
      have hcard_ins : (insert x S).card = r + 1 := by
        rw [Finset.card_insert_of_notMem hxS,
          Finset.card_image_of_injective _ (algebraMap K E).injective, Finset.card_univ]
      have hle : r + 1 ≤ r := by
        calc r + 1 = (insert x S).card := hcard_ins.symm
          _ ≤ P.roots.toFinset.card := Finset.card_le_card hroots
          _ ≤ P.roots.card := Multiset.toFinset_card_le _
          _ ≤ P.natDegree := Polynomial.card_roots' P
          _ = r := Polynomial.natDegree_X_pow_sub_X hr1
      omega

/-- In a quadratic extension `E / K` of finite fields (`Module.finrank K E = 2`), `Fintype.card E`
equals `Fintype.card K ^ 2`. -/
theorem card_eq_sq_of_finrank_eq_two {K E : Type*} [Field K] [Fintype K] [Field E] [Fintype E]
    [Algebra K E] (hdeg : Module.finrank K E = 2) :
    Fintype.card E = Fintype.card K ^ 2 := by
  have h := Module.natCard_eq_pow_finrank (K := K) (V := E)
  rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hdeg] at h

/-- In any field `E` algebraic or linear over a finite field `K`, raising to the power
`Fintype.card K` is a ring endomorphism of `E`. -/
def frobeniusSubfieldEnd (K E : Type*) [Field K] [Fintype K] [Field E] [Algebra K E] :
    E →+* E :=
  let p := ringChar K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  iterateFrobenius E p ((_root_.FiniteField.card K p).choose : ℕ)

/-- `frobeniusSubfieldEnd K E` maps every `x : E` to `x ^ Fintype.card K`. -/
theorem frobeniusSubfieldEnd_apply {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
    (x : E) :
    frobeniusSubfieldEnd K E x = x ^ Fintype.card K := by
  dsimp [frobeniusSubfieldEnd]
  set p := ringChar K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  have hcard := (_root_.FiniteField.card K p).choose_spec.2
  rw [iterateFrobenius_def, ← hcard]

end QuadraticFixedField

end PaperLib.FiniteField

namespace PaperLib.Coding

open TauCeti

/-! ### Parity-check Vandermonde matrix and its 1-dimensional nodal right kernel -/

section ParityVandermonde

variable {F ι : Type*} [Field F] [Fintype ι]

/-- The `(Fintype.card ι - 1) × ι` unweighted Vandermonde matrix `grsParityVandermonde α` with
`(r, i)`-entry `α i ^ (r : ℕ)` (`0 ≤ r < Fintype.card ι - 1`). -/
def grsParityVandermonde (α : ι → F) : Matrix (Fin (Fintype.card ι - 1)) ι F :=
  grsVandermonde α 1 (Fintype.card ι - 1)

/-- Explicit definition of `grsParityVandermonde`. -/
theorem grsParityVandermonde_def (α : ι → F) :
    grsParityVandermonde α = grsVandermonde α 1 (Fintype.card ι - 1) := (rfl)

/-- Entry formula `grsParityVandermonde α r i = α i ^ (r : ℕ)`. -/
@[simp]
theorem grsParityVandermonde_apply (α : ι → F) (r : Fin (Fintype.card ι - 1)) (i : ι) :
    grsParityVandermonde α r i = α i ^ (r : ℕ) := by
  simp [grsParityVandermonde_def, grsVandermonde_apply]

/-- For a nonempty finite index type `ι` and injective `α : ι → F`, the right kernel of
`grsParityVandermonde α` is spanned by the barycentric nodal weight vector `grsNodalUnit hα`. -/
theorem ker_mulVecLin_grsParityVandermonde_eq_span [Nonempty ι] {α : ι → F}
    (hα : Function.Injective α) :
    LinearMap.ker (grsParityVandermonde α).mulVecLin =
      Submodule.span F {fun i : ι ↦ (grsNodalUnit hα i : F)} := by
  have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hsub : Fintype.card ι - (Fintype.card ι - 1) = 1 := by omega
  ext x
  change grsParityVandermonde α *ᵥ x = 0 ↔
    x ∈ Submodule.span F {fun i : ι ↦ (grsNodalUnit hα i : F)}
  rw [← Matrix.mem_checkedBy_iff, Matrix.checkedBy_eq_euclideanDual_generatedBy,
    grsParityVandermonde_def, generatedBy_grsVandermonde, ← reedSolomonCode_def,
    euclideanDual_reedSolomonCode hα (Nat.sub_le _ _), hsub, mem_grsCode,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨f, hf, hfx⟩
    set c₀ := f.coeff 0
    refine ⟨c₀, ?_⟩
    have hfeq : f = Polynomial.C c₀ := by
      ext m
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [c₀]
      · rw [Polynomial.coeff_C_of_ne_zero hm.ne']
        exact Polynomial.coeff_eq_zero_of_degree_lt
          ((Polynomial.mem_degreeLT.mp hf).trans_le (Nat.cast_le.mpr hm))
    ext i
    rw [Pi.smul_apply, smul_eq_mul, ← hfx i, hfeq, Polynomial.eval_C, mul_comm]
  · rintro ⟨c, rfl⟩
    refine ⟨Polynomial.C c, ?_, fun i ↦ ?_⟩
    · rw [Polynomial.mem_degreeLT]
      exact Polynomial.degree_C_le.trans_lt (by norm_num)
    · simp [mul_comm]

/-- Explicit characterization of right-kernel solutions `grsParityVandermonde α *ᵥ x = 0`: every
solution is a scalar multiple of `grsNodalUnit hα`. -/
theorem mulVec_grsParityVandermonde_eq_zero_iff [Nonempty ι] {α : ι → F}
    (hα : Function.Injective α) {x : ι → F} :
    grsParityVandermonde α *ᵥ x = 0 ↔
      ∃ c : F, ∀ i : ι, x i = c * (grsNodalUnit hα i : F) := by
  change x ∈ LinearMap.ker (grsParityVandermonde α).mulVecLin ↔ _
  rw [ker_mulVecLin_grsParityVandermonde_eq_span hα, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun i ↦ by simpa [smul_eq_mul] using (congrFun hc i).symm⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, funext fun i ↦ by simpa [smul_eq_mul] using (hc i).symm⟩⟩

/-- For nonempty `ι` and injective `α : ι → F`, the right kernel of `grsParityVandermonde α` has
dimension `1`. -/
theorem finrank_ker_mulVecLin_grsParityVandermonde [Nonempty ι] {α : ι → F}
    (hα : Function.Injective α) :
    Module.finrank F (LinearMap.ker (grsParityVandermonde α).mulVecLin) = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hne : (fun i : ι ↦ (grsNodalUnit hα i : F)) ≠ 0 := by
    intro h0
    exact (grsNodalUnit hα i₀).ne_zero (congrFun h0 i₀)
  rw [ker_mulVecLin_grsParityVandermonde_eq_span hα, finrank_span_singleton hne]

/-- For injective `α : ι → F`, the `(Fintype.card ι - 1) × ι` matrix `grsParityVandermonde α` has
linearly independent rows. -/
theorem linearIndependent_row_grsParityVandermonde {α : ι → F} (hα : Function.Injective α) :
    LinearIndependent F (grsParityVandermonde α).row := by
  rw [grsParityVandermonde_def]
  exact linearIndependent_row_grsVandermonde hα 1 (Nat.sub_le _ _)

/-- For injective `α : ι → F`, `grsParityVandermonde α` has rank `Fintype.card ι - 1`. -/
theorem rank_grsParityVandermonde {α : ι → F} (hα : Function.Injective α) :
    (grsParityVandermonde α).rank = Fintype.card ι - 1 := by
  rw [← Matrix.finrank_generatedBy, grsParityVandermonde_def, generatedBy_grsVandermonde,
    finrank_grsCode hα 1 (Nat.sub_le _ _)]

/-- Nodal polynomial-pair orthogonality: for injective `α : ι → F`, `k ≤ Fintype.card ι`,
`f ∈ Polynomial.degreeLT F k`, and `g ∈ Polynomial.degreeLT F (Fintype.card ι - k)`,
`∑ i : ι, f.eval (α i) * ((grsNodalUnit hα i : F) * g.eval (α i)) = 0`. -/
theorem sum_eval_mul_grsNodalUnit_mul_eval_eq_zero {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk : k ≤ Fintype.card ι) {f g : F[X]}
    (hf : f ∈ Polynomial.degreeLT F k) (hg : g ∈ Polynomial.degreeLT F (Fintype.card ι - k)) :
    ∑ i : ι, f.eval (α i) * ((grsNodalUnit hα i : F) * g.eval (α i)) = 0 := by
  have hcongr :
      ∑ i : ι, f.eval (α i) * ((grsNodalUnit hα i : F) * g.eval (α i)) =
        ∑ i : ι, (grsNodalUnit hα i : F) * (f * g).eval (α i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.eval_mul]
    ring
  rw [hcongr]
  apply sum_grsNodalUnit_mul_eval_eq_zero hα
  by_cases hfg0 : f * g = 0
  · rw [hfg0, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · have hf0 : f ≠ 0 := left_ne_zero_of_mul hfg0
    have hg0 : g ≠ 0 := right_ne_zero_of_mul hfg0
    have hdf : f.natDegree < k :=
      (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf)
    have hdg : g.natDegree < Fintype.card ι - k :=
      (Polynomial.natDegree_lt_iff_degree_lt hg0).mpr (Polynomial.mem_degreeLT.mp hg)
    rw [Polynomial.degree_eq_natDegree hfg0, Polynomial.natDegree_mul hf0 hg0]
    exact Nat.cast_lt.mpr (by omega)

end ParityVandermonde

/-! ### Necessary and sufficient nodal-square criterion for Euclidean self-dual GRS codes -/

section SelfDualCriterion

variable {F ι : Type*} [Field F] [Fintype ι] [Nonempty ι]

private lemma C_mul_mem_degreeLT (a : F) {k : ℕ} {f : F[X]} (hf : f ∈ Polynomial.degreeLT F k) :
    Polynomial.C a * f ∈ Polynomial.degreeLT F k := by
  rw [Polynomial.mem_degreeLT, Polynomial.degree_lt_iff_coeff_zero] at hf ⊢
  intro m hm
  rw [Polynomial.coeff_C_mul, hf m hm, mul_zero]

/-- Necessary and sufficient criterion for Euclidean self-duality of an even-length GRS code:
for `Even (Fintype.card ι)` and injective `α : ι → F`, `grsCode α v (Fintype.card ι / 2)` is
Euclidean self-dual if and only if there exists a nonzero scalar `c : Fˣ` such that
`(v i : F) ^ 2 = (c : F) * (grsNodalUnit hα i : F)` for every coordinate `i : ι`. -/
theorem isSelfDual_grsCode_half_iff (heven : Even (Fintype.card ι))
    {α : ι → F} (hα : Function.Injective α) (v : ι → Fˣ) :
    (grsCode α v (Fintype.card ι / 2)).IsSelfDual ↔
      ∃ c : Fˣ, ∀ i : ι, (v i : F) ^ 2 = (c : F) * (grsNodalUnit hα i : F) := by
  set n := Fintype.card ι
  obtain ⟨m, hm_eq⟩ := heven
  have hn_pos : 0 < n := Fintype.card_pos
  have hdiv : n / 2 = m := by omega
  have hsub : n - n / 2 = n / 2 := by omega
  constructor
  · intro hsd
    have horth := hsd.isSelfOrthogonal
    have hker : grsParityVandermonde α *ᵥ (fun i : ι ↦ (v i : F) ^ 2) = 0 := by
      ext r
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
      set a : ℕ := min (r : ℕ) (m - 1)
      set b : ℕ := (r : ℕ) - a
      have ha_lt : a < n / 2 := by omega
      have hb_lt : b < n / 2 := by omega
      have hab : a + b = (r : ℕ) := by omega
      have hxa : (fun i : ι ↦ (v i : F) * (X ^ a : F[X]).eval (α i)) ∈ grsCode α v (n / 2) := by
        rw [mem_grsCode]
        refine ⟨X ^ a, ?_, fun _ ↦ rfl⟩
        rw [Polynomial.mem_degreeLT]
        exact (Polynomial.degree_X_pow_le a).trans_lt (Nat.cast_lt.mpr ha_lt)
      have hxb : (fun i : ι ↦ (v i : F) * (X ^ b : F[X]).eval (α i)) ∈ grsCode α v (n / 2) := by
        rw [mem_grsCode]
        refine ⟨X ^ b, ?_, fun _ ↦ rfl⟩
        rw [Polynomial.mem_degreeLT]
        exact (Polynomial.degree_X_pow_le b).trans_lt (Nat.cast_lt.mpr hb_lt)
      have hdot0 :
          (fun i : ι ↦ (v i : F) * (X ^ a : F[X]).eval (α i)) ⬝ᵥ
            (fun i : ι ↦ (v i : F) * (X ^ b : F[X]).eval (α i)) = 0 :=
        Submodule.mem_euclideanDual.mp (horth.le_euclideanDual hxb) _ hxa
      have hcongr :
          (∑ i : ι, grsParityVandermonde α r i * (v i : F) ^ 2) =
            (fun i : ι ↦ (v i : F) * (X ^ a : F[X]).eval (α i)) ⬝ᵥ
              (fun i : ι ↦ (v i : F) * (X ^ b : F[X]).eval (α i)) := by
        simp only [dotProduct, grsParityVandermonde_apply, Polynomial.eval_pow, Polynomial.eval_X]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hab, pow_add]
        ring
      exact hcongr.trans hdot0
    obtain ⟨c, hc⟩ := (mulVec_grsParityVandermonde_eq_zero_iff hα).mp hker
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hc0 : c ≠ 0 := by
      intro h0
      have hv0 : (v i₀ : F) ^ 2 = 0 := by simpa [h0] using hc i₀
      exact pow_ne_zero 2 (v i₀).ne_zero hv0
    exact ⟨Units.mk0 c hc0, fun i ↦ hc i⟩
  · rintro ⟨c, hc⟩
    have hmul_dual : ∀ i : ι,
        (↑(v i)⁻¹ : F) * (grsNodalUnit hα i : F) = (v i : F) * (c : F)⁻¹ := by
      intro i
      apply mul_left_cancel₀ (v i).ne_zero
      have h1 : (v i : F) * ((↑(v i)⁻¹ : F) * (grsNodalUnit hα i : F)) =
          (grsNodalUnit hα i : F) := by
        rw [← mul_assoc, Units.mul_inv, one_mul]
      have h2 : (v i : F) * ((v i : F) * (c : F)⁻¹) = (grsNodalUnit hα i : F) := by
        calc (v i : F) * ((v i : F) * (c : F)⁻¹)
            = (v i : F) ^ 2 * (c : F)⁻¹ := by ring
          _ = (c : F) * (grsNodalUnit hα i : F) * (c : F)⁻¹ := by rw [hc i]
          _ = (grsNodalUnit hα i : F) := by
              rw [mul_right_comm, mul_inv_cancel₀ c.ne_zero, one_mul]
      exact h1.trans h2.symm
    rw [Submodule.isSelfDual_iff, euclideanDual_grsCode hα v (Nat.div_le_self _ _), hsub]
    ext x
    rw [mem_grsCode, mem_grsCode]
    constructor
    · rintro ⟨f, hf, hfx⟩
      refine ⟨Polynomial.C (c : F) * f, C_mul_mem_degreeLT (c : F) hf, fun i ↦ ?_⟩
      rw [← hfx i, grsDualMultiplier_def, Units.val_mul, Polynomial.eval_mul, Polynomial.eval_C,
        hmul_dual i]
      calc (v i : F) * (c : F)⁻¹ * ((c : F) * f.eval (α i))
          = (v i : F) * ((c : F)⁻¹ * (c : F)) * f.eval (α i) := by ring
        _ = (v i : F) * f.eval (α i) := by rw [inv_mul_cancel₀ c.ne_zero, mul_one]
    · rintro ⟨g, hg, hgx⟩
      refine ⟨Polynomial.C ((c : F)⁻¹) * g, C_mul_mem_degreeLT ((c : F)⁻¹) hg, fun i ↦ ?_⟩
      rw [← hgx i, grsDualMultiplier_def, Units.val_mul, Polynomial.eval_mul, Polynomial.eval_C,
        hmul_dual i]
      ring

/-- An injective evaluation locus `α : ι → F` of even positive cardinality supports a Euclidean
self-dual GRS code `grsCode α v (Fintype.card ι / 2)` if and only if all nodal weights
`grsNodalUnit hα i` become squares in `F` after scaling by a single unit `c : Fˣ`. -/
theorem exists_isSelfDual_grsCode_half_iff_exists_isSquare (heven : Even (Fintype.card ι))
    {α : ι → F} (hα : Function.Injective α) :
    (∃ v : ι → Fˣ, (grsCode α v (Fintype.card ι / 2)).IsSelfDual) ↔
      ∃ c : Fˣ, ∀ i : ι, IsSquare ((c : F) * (grsNodalUnit hα i : F)) := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨c, hc⟩ := (isSelfDual_grsCode_half_iff heven hα v).mp hv
    exact ⟨c, fun i ↦ ⟨(v i : F), by rw [← sq, hc i]⟩⟩
  · rintro ⟨c, hsq⟩
    choose r hr using hsq
    have hr_ne : ∀ i : ι, r i ≠ 0 := by
      intro i h0
      have hmul0 : (c : F) * (grsNodalUnit hα i : F) = 0 := by simpa [h0] using hr i
      exact mul_ne_zero c.ne_zero (grsNodalUnit hα i).ne_zero hmul0
    refine ⟨fun i ↦ Units.mk0 (r i) (hr_ne i), ?_⟩
    rw [isSelfDual_grsCode_half_iff heven hα]
    exact ⟨c, fun i ↦ by simp [sq, ← hr i]⟩

end SelfDualCriterion

/-! ### Subfield-kernel Galois descent over quadratic finite field extensions -/

section SubfieldDescent

/-- Componentwise `q`-th power map on coordinate vectors `x : ι → R`. -/
def frobPowVec {R ι : Type*} [Monoid R] (q : ℕ) (x : ι → R) : ι → R :=
  fun i ↦ x i ^ q

/-- Defining formula `frobPowVec q x = fun i ↦ x i ^ q`. -/
theorem frobPowVec_def {R ι : Type*} [Monoid R] (q : ℕ) (x : ι → R) :
    frobPowVec q x = fun i ↦ x i ^ q := (rfl)

/-- Coordinate evaluation `frobPowVec q x i = x i ^ q`. -/
@[simp]
theorem frobPowVec_apply {R ι : Type*} [Monoid R] (q : ℕ) (x : ι → R) (i : ι) :
    frobPowVec q x i = x i ^ q := (rfl)

/-- Entrywise `q`-th power map on matrices `A : Matrix ρ ι R`. -/
def frobPowMatrix {R ρ ι : Type*} [Monoid R] (q : ℕ) (A : Matrix ρ ι R) : Matrix ρ ι R :=
  A.map fun a ↦ a ^ q

/-- Defining formula `frobPowMatrix q A = A.map fun a ↦ a ^ q`. -/
theorem frobPowMatrix_def {R ρ ι : Type*} [Monoid R] (q : ℕ) (A : Matrix ρ ι R) :
    frobPowMatrix q A = A.map fun a ↦ a ^ q := (rfl)

/-- Entry evaluation `frobPowMatrix q A r i = A r i ^ q`. -/
@[simp]
theorem frobPowMatrix_apply {R ρ ι : Type*} [Monoid R] (q : ℕ) (A : Matrix ρ ι R) (r : ρ) (i : ι) :
    frobPowMatrix q A r i = A r i ^ q := (rfl)

/-- Two `ρ × ι` matrices `A` and `B` over a field `F` are row-equivalent if `P * A = B` for some
invertible `ρ × ρ` matrix `P`. -/
def AreRowEquiv {F ρ ι : Type*} [Field F] [Fintype ρ] [DecidableEq ρ]
    (A B : Matrix ρ ι F) : Prop :=
  ∃ P : Matrix ρ ρ F, IsUnit P ∧ P * A = B

/-- Defining equivalence `AreRowEquiv A B ↔ ∃ P, IsUnit P ∧ P * A = B`. -/
theorem areRowEquiv_def {F ρ ι : Type*} [Field F] [Fintype ρ] [DecidableEq ρ]
    (A B : Matrix ρ ι F) :
    AreRowEquiv A B ↔ ∃ P : Matrix ρ ρ F, IsUnit P ∧ P * A = B := Iff.rfl

/-- For matrices `A, B : Matrix ρ ι F` whose rows are linearly independent over `F`, `AreRowEquiv`
is equivalent to equality of row spaces `A.generatedBy = B.generatedBy`. -/
theorem areRowEquiv_iff_generatedBy_eq_of_linearIndependent
    {F ρ ι : Type*} [Field F] [Fintype ρ] [DecidableEq ρ]
    {A B : Matrix ρ ι F} (hB : LinearIndependent F B.row) :
    AreRowEquiv A B ↔ A.generatedBy = B.generatedBy := by
  rw [areRowEquiv_def]
  constructor
  · rintro ⟨P, hP, rfl⟩
    exact (Matrix.generatedBy_mul_eq_of_isUnit P A hP).symm
  · intro hgen
    have hrow : ∀ r : ρ, ∃ p : ρ → F, p ᵥ* A = B.row r := by
      intro r
      have hmem : B.row r ∈ A.generatedBy := hgen ▸ B.row_mem_generatedBy r
      rwa [Matrix.generatedBy_def, LinearMap.mem_range] at hmem
    choose p hp using hrow
    let P : Matrix ρ ρ F := Matrix.of p
    have hPA : P * A = B := by
      ext r i
      exact congrFun (hp r) i
    have hinj : Function.Injective P.vecMulLinear := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hxB : x ᵥ* B = 0 := by
        rw [← hPA, ← Matrix.vecMul_vecMul]
        change P.vecMulLinear x ᵥ* A = 0
        rw [hx, Matrix.zero_vecMul]
      have hsum : ∑ r : ρ, x r • B.row r = 0 := by
        ext i
        simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm] using congrFun hxB i
      exact funext (Fintype.linearIndependent_iff.mp hB x hsum)
    have hsurj : Function.Surjective P.vecMul :=
      LinearMap.injective_iff_surjective.mp hinj
    exact ⟨P, Matrix.vecMul_surjective_iff_isUnit.mp hsurj, hPA⟩

private theorem mulVec_frobPowMatrix_frobPowVec {K E ρ ι : Type*} [Field K] [Fintype K]
    [Field E] [Algebra K E] [Fintype ι] (A : Matrix ρ ι E) (x : ι → E) :
    frobPowMatrix (Fintype.card K) A *ᵥ frobPowVec (Fintype.card K) x =
      frobPowVec (Fintype.card K) (A *ᵥ x) := by
  let φ : E →+* E := PaperLib.FiniteField.frobeniusSubfieldEnd K E
  ext r
  simp only [Matrix.mulVec, dotProduct, frobPowMatrix_apply, frobPowVec_apply,
    ← PaperLib.FiniteField.frobeniusSubfieldEnd_apply (K := K) (E := E)]
  rw [map_sum φ]
  exact Finset.sum_congr rfl fun i _ ↦ (map_mul φ (A r i) (x i)).symm

private theorem frobPowVec_involutive {K E ι : Type*} [Field K] [Fintype K] [Field E] [Finite E]
    [Algebra K E] (hdeg : Module.finrank K E = 2) (x : ι → E) :
    frobPowVec (Fintype.card K) (frobPowVec (Fintype.card K) x) = x := by
  let _ : Fintype E := Fintype.ofFinite E
  ext i
  rw [frobPowVec_apply, frobPowVec_apply, ← pow_mul, ← sq,
    ← PaperLib.FiniteField.card_eq_sq_of_finrank_eq_two hdeg, _root_.FiniteField.pow_card]

/-- Over a quadratic finite field extension `E / K` (`Module.finrank K E = 2`), a matrix
`A : Matrix ρ ι E` with `1`-dimensional right kernel (`Module.finrank E (LinearMap.ker A.mulVecLin)
= 1`) admits a nonzero right-kernel vector over `K` if and only if `LinearMap.ker A.mulVecLin` is
invariant under componentwise `(Fintype.card K)`-th powers. -/
theorem exists_ne_zero_subfield_ker_iff_forall_frobPowVec
    {K E ρ ι : Type*} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E] [Fintype ι]
    (hdeg : Module.finrank K E = 2)
    {A : Matrix ρ ι E} (hker_dim : Module.finrank E (LinearMap.ker A.mulVecLin) = 1) :
    (∃ x : ι → K, x ≠ 0 ∧ A *ᵥ (fun i ↦ algebraMap K E (x i)) = 0) ↔
      ∀ c : ι → E, A *ᵥ c = 0 → A *ᵥ frobPowVec (Fintype.card K) c = 0 := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  set r := Fintype.card K
  have hcard_E : Fintype.card E = r ^ 2 :=
    PaperLib.FiniteField.card_eq_sq_of_finrank_eq_two hdeg
  constructor
  · rintro ⟨x, hx0, hx_ker⟩
    set v : ι → E := fun i ↦ algebraMap K E (x i)
    have hv0 : v ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hx0
      exact Function.ne_iff.mpr ⟨i, (map_ne_zero (algebraMap K E)).mpr hi⟩
    have hv_mem : v ∈ LinearMap.ker A.mulVecLin := hx_ker
    have hspan : Submodule.span E {v} = LinearMap.ker A.mulVecLin := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem)) ?_
      rw [finrank_span_singleton hv0, hker_dim]
    intro c hc
    have hc_mem : c ∈ Submodule.span E {v} := hspan.symm ▸ hc
    obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp hc_mem
    have hfrob_eq : frobPowVec r (μ • v) = (μ ^ r) • v := by
      ext i
      simp only [frobPowVec_apply, Pi.smul_apply, smul_eq_mul, mul_pow, v, ← map_pow]
      rw [_root_.FiniteField.pow_card]
    rw [hfrob_eq]
    change A.mulVecLin ((μ ^ r) • v) = 0
    rw [LinearMap.map_smul, show A.mulVecLin v = 0 from hv_mem, smul_zero]
  · intro hinv
    have hnt : Nontrivial (LinearMap.ker A.mulVecLin) :=
      Module.nontrivial_of_finrank_pos (R := E) (M := LinearMap.ker A.mulVecLin)
        (by rw [hker_dim]; decide)
    obtain ⟨⟨c, hc_ker⟩, hc_ne⟩ := exists_ne (0 : LinearMap.ker A.mulVecLin)
    have hc0 : c ≠ 0 := fun h ↦ hc_ne (Subtype.ext h)
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc0
    have hi₀' : c i₀ ≠ 0 := hi₀
    have hex_z : ∃ z : E, z + z ^ r ≠ 0 := by
      by_contra! hall
      have hr1 : 1 < r := Fintype.one_lt_card
      let P : E[X] := X ^ r + X
      have hP0 : P ≠ 0 := by
        intro h0
        have hc1 : P.coeff 1 = 1 := by
          rw [coeff_add, coeff_X_pow, ite_eq_right hr1.ne, coeff_X_one, zero_add]
        rw [h0, coeff_zero] at hc1
        exact one_ne_zero hc1.symm
      have huniv : (Finset.univ : Finset E) ⊆ P.roots.toFinset := by
        intro z _
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
        simpa [P, add_comm] using hall z
      have hdegP : P.natDegree ≤ r := by
        simpa [P] using (Polynomial.natDegree_add_le (X ^ r : E[X]) X).trans
          (max_le (by simp) (by simp; omega))
      have hle : r ^ 2 ≤ r := by
        calc r ^ 2 = Fintype.card E := hcard_E.symm
          _ = (Finset.univ : Finset E).card := Finset.card_univ.symm
          _ ≤ P.roots.toFinset.card := Finset.card_le_card huniv
          _ ≤ P.roots.card := Multiset.toFinset_card_le _
          _ ≤ P.natDegree := Polynomial.card_roots' P
          _ ≤ r := hdegP
      nlinarith
    obtain ⟨z, hz⟩ := hex_z
    set β : E := z * (c i₀)⁻¹
    set d : ι → E := β • c
    have hd_ker : A *ᵥ d = 0 := by
      change A.mulVecLin (β • c) = 0
      rw [LinearMap.map_smul, show A.mulVecLin c = 0 from hc_ker, smul_zero]
    have hdf_ker : A *ᵥ frobPowVec r d = 0 := hinv d hd_ker
    set w : ι → E := d + frobPowVec r d
    have hw_ker : A *ᵥ w = 0 := by
      change A.mulVecLin (d + frobPowVec r d) = 0
      rw [map_add]
      change A *ᵥ d + A *ᵥ frobPowVec r d = 0
      rw [hd_ker, hdf_ker, add_zero]
    have hw_ne : w i₀ ≠ 0 := by
      have hdi₀ : d i₀ = z := by
        simp [d, β, mul_assoc, inv_mul_cancel₀ hi₀']
      simpa [w, hdi₀] using hz
    have hw_mem : ∀ i : ι, w i ∈ Set.range (algebraMap K E) := by
      intro i
      rw [PaperLib.FiniteField.mem_range_algebraMap_iff_pow_card_eq,
        ← PaperLib.FiniteField.frobeniusSubfieldEnd_apply (K := K)]
      have hw_val : w i = d i + d i ^ r := rfl
      rw [hw_val, map_add, PaperLib.FiniteField.frobeniusSubfieldEnd_apply,
        PaperLib.FiniteField.frobeniusSubfieldEnd_apply, ← pow_mul, ← sq, ← hcard_E,
        _root_.FiniteField.pow_card, add_comm]
    choose x hx using hw_mem
    refine ⟨x, Function.ne_iff.mpr ⟨i₀, fun h0 : x i₀ = 0 ↦ hw_ne (by rw [← hx i₀, h0, map_zero])⟩,
      ?_⟩
    have hfun : (fun i ↦ algebraMap K E (x i)) = w := funext hx
    rw [hfun, hw_ker]

/-- Over a quadratic finite field extension `E / K` (`Module.finrank K E = 2`), for any matrix
`A : Matrix ρ ι E` with linearly independent rows (`LinearIndependent E A.row`), invariance of
`LinearMap.ker A.mulVecLin` under `frobPowVec (Fintype.card K)` is equivalent to row-equivalence
`AreRowEquiv A (frobPowMatrix (Fintype.card K) A)`. -/
theorem forall_frobPowVec_ker_iff_areRowEquiv_frobPowMatrix
    {K E ρ ι : Type*} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
    [Fintype ρ] [Fintype ι] [DecidableEq ρ]
    (hdeg : Module.finrank K E = 2) {A : Matrix ρ ι E} (hA : LinearIndependent E A.row) :
    (∀ c : ι → E, A *ᵥ c = 0 → A *ᵥ frobPowVec (Fintype.card K) c = 0) ↔
      AreRowEquiv A (frobPowMatrix (Fintype.card K) A) := by
  let _ : Fintype E := Fintype.ofFinite E
  set r := Fintype.card K
  have hr_ne0 : r ≠ 0 := Fintype.card_ne_zero
  have hAfrob_li : LinearIndependent E (frobPowMatrix r A).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg s
    have hg_vec : ∀ i : ι, (g ᵥ* frobPowMatrix r A) i = 0 := fun i ↦ by
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm] using congrFun hg i
    have hinv_g : ∀ i : ι, (frobPowVec r g ᵥ* A) i = 0 := fun i ↦ by
      have hi := congrArg (PaperLib.FiniteField.frobeniusSubfieldEnd K E) (hg_vec i)
      rw [map_zero] at hi
      simp only [Matrix.vecMul, dotProduct, frobPowMatrix_apply, frobPowVec_apply] at hi ⊢
      rw [map_sum] at hi
      have hcongr :
          ∑ t : ρ, PaperLib.FiniteField.frobeniusSubfieldEnd K E (g t * A t i ^ r) =
            ∑ t : ρ, g t ^ r * A t i := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [map_mul, PaperLib.FiniteField.frobeniusSubfieldEnd_apply,
          PaperLib.FiniteField.frobeniusSubfieldEnd_apply, ← pow_mul, ← sq,
          ← PaperLib.FiniteField.card_eq_sq_of_finrank_eq_two hdeg, _root_.FiniteField.pow_card]
      exact hcongr ▸ hi
    have hsumA : ∑ t : ρ, (frobPowVec r g t) • A.row t = 0 := by
      ext i
      simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm] using hinv_g i
    have hgs0 : g s ^ r = 0 := Fintype.linearIndependent_iff.mp hA (frobPowVec r g) hsumA s
    exact (pow_eq_zero_iff hr_ne0).mp hgs0
  rw [areRowEquiv_iff_generatedBy_eq_of_linearIndependent hAfrob_li,
    ← Matrix.checkedBy_eq_iff_generatedBy_eq]
  have hfrob_zero : frobPowVec r (0 : ρ → E) = 0 := by
    ext t; simp [zero_pow hr_ne0]
  constructor
  · intro hinv
    ext x
    rw [Matrix.mem_checkedBy_iff, Matrix.mem_checkedBy_iff]
    constructor
    · intro hx
      have hsub : A *ᵥ frobPowVec r x = 0 := hinv x hx
      have h3 := mulVec_frobPowMatrix_frobPowVec (K := K) A (frobPowVec r x)
      rw [frobPowVec_involutive hdeg x] at h3
      change frobPowMatrix r A *ᵥ x = frobPowVec r (A *ᵥ frobPowVec r x) at h3
      rw [h3, hsub, hfrob_zero]
    · intro hx
      have h1 := mulVec_frobPowMatrix_frobPowVec (K := K) A (frobPowVec r x)
      rw [frobPowVec_involutive hdeg x] at h1
      change frobPowMatrix r A *ᵥ x = frobPowVec r (A *ᵥ frobPowVec r x) at h1
      rw [hx] at h1
      have h2 := congrArg (frobPowVec r) h1.symm
      rw [frobPowVec_involutive hdeg, hfrob_zero] at h2
      have h3 := hinv (frobPowVec r x) h2
      rwa [frobPowVec_involutive hdeg] at h3
  · intro hchk c hc
    have hmem : frobPowVec r c ∈ (frobPowMatrix r A).checkedBy := by
      rw [Matrix.mem_checkedBy_iff]
      rw [mulVec_frobPowMatrix_frobPowVec (K := K), hc, hfrob_zero]
    rw [← hchk, Matrix.mem_checkedBy_iff] at hmem
    exact hmem

/-- Combined subfield-kernel and row-equivalence theorem over a quadratic finite field extension:
for a `(Fintype.card ι - 1) × ι` matrix `A` with linearly independent rows (`[Nonempty ι]`), `A`
admits a nonzero right-kernel solution in `K` if and only if `A` is row-equivalent to
`frobPowMatrix (Fintype.card K) A`. -/
theorem exists_ne_zero_subfield_ker_iff_areRowEquiv_frobPowMatrix
    {K E ι : Type*} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]
    [Fintype ι] [Nonempty ι] (hdeg : Module.finrank K E = 2)
    {A : Matrix (Fin (Fintype.card ι - 1)) ι E} (hA : LinearIndependent E A.row) :
    (∃ x : ι → K, x ≠ 0 ∧ A *ᵥ (fun i ↦ algebraMap K E (x i)) = 0) ↔
      AreRowEquiv A (frobPowMatrix (Fintype.card K) A) := by
  have hrk : A.rank = Fintype.card ι - 1 := by
    rw [Matrix.rank_eq_finrank_span_row]
    have h := linearIndependent_iff_card_eq_finrank_span.mp hA
    rw [Fintype.card_fin] at h
    exact h.symm
  have hker_dim : Module.finrank E (LinearMap.ker A.mulVecLin) = 1 := by
    have hsum := Submodule.finrank_add_finrank_euclideanDual A.generatedBy
    rw [← Matrix.checkedBy_eq_euclideanDual_generatedBy, Matrix.finrank_generatedBy, hrk] at hsum
    have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos
    have hchk_eq : A.checkedBy = LinearMap.ker A.mulVecLin := by
      ext x; exact Matrix.mem_checkedBy_iff
    rw [hchk_eq] at hsum
    omega
  rw [exists_ne_zero_subfield_ker_iff_forall_frobPowVec hdeg hker_dim,
    forall_frobPowVec_ker_iff_areRowEquiv_frobPowMatrix hdeg hA]

/-- Subfield-kernel GRS self-duality descent: over an even-degree finite field extension `E / K`
(`Module.finrank K E = 2`), if `α : ι → E` is injective on an even nonempty coordinate type `ι`
and `grsParityVandermonde α` has a nonzero right-kernel vector over `K`, then there exist unit
multipliers `v : ι → Eˣ` making `grsCode α v (Fintype.card ι / 2)` both MDS and Euclidean
self-dual. -/
theorem exists_mds_isSelfDual_grsCode_of_subfield_ker
    {K E ι : Type*} [Field K] [Field E] [Finite E] [Algebra K E] [DecidableEq E]
    [Fintype ι] [Nonempty ι] (hdeg : Module.finrank K E = 2) (heven : Even (Fintype.card ι))
    {α : ι → E} (hα : Function.Injective α)
    {w : ι → K} (hw0 : w ≠ 0)
    (hker : grsParityVandermonde α *ᵥ (fun i ↦ algebraMap K E (w i)) = 0) :
    ∃ v : ι → Eˣ,
      (∀ i : ι, (v i : E) ^ 2 = algebraMap K E (w i)) ∧
        IsMDS (grsCode α v (Fintype.card ι / 2)) ∧
        (grsCode α v (Fintype.card ι / 2)).IsSelfDual := by
  obtain ⟨c, hc⟩ := (mulVec_grsParityVandermonde_eq_zero_iff hα).mp hker
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw0
  have hi₀' : w i₀ ≠ 0 := hi₀
  have hc0 : c ≠ 0 := by
    intro h0
    have hw_zero : algebraMap K E (w i₀) = 0 := by simpa [h0] using hc i₀
    exact hi₀' ((map_eq_zero (algebraMap K E)).mp hw_zero)
  have hsq : ∀ i : ι, IsSquare (algebraMap K E (w i)) := fun i ↦
    _root_.FiniteField.isSquare_algebraMap_of_two_dvd_finrank ⟨1, by omega⟩ (w i)
  choose r hr using hsq
  have hr_ne : ∀ i : ι, r i ≠ 0 := by
    intro i h0
    have hw_zero : algebraMap K E (w i) = 0 := by simpa [h0] using hr i
    rw [hc i] at hw_zero
    exact mul_ne_zero hc0 (grsNodalUnit hα i).ne_zero hw_zero
  let v : ι → Eˣ := fun i ↦ Units.mk0 (r i) (hr_ne i)
  have hn2 : 2 ≤ Fintype.card ι := by
    obtain ⟨m, hm⟩ := heven
    have := Fintype.card_pos (α := ι)
    omega
  refine ⟨v, fun i ↦ by simp [v, sq, ← hr i],
    isMDS_grsCode hα v (by omega) (Nat.div_le_self _ _), ?_⟩
  rw [isSelfDual_grsCode_half_iff heven hα]
  exact ⟨Units.mk0 c hc0, fun i ↦ by simp [v, sq, ← hr i, hc i]⟩

end SubfieldDescent

end PaperLib.Coding
