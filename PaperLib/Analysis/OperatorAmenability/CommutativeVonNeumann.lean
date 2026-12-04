module

public import PaperLib.Analysis.VonNeumannAlgebra.TypeOneSummand
public import TauCeti.Analysis.Normed.Algebra.Amenable

/-!
# Amenability of Commutative Concrete von Neumann Algebras

This module proves that every commutative concrete von Neumann algebra `M : VonNeumannAlgebra H`
over `ℂ` admits an approximate diagonal in `M ⊗̂π M` bounded in norm by `1`
(`VonNeumannAlgebra.exists_isApproximateDiagonal_of_mul_comm`) and is therefore amenable
(`VonNeumannAlgebra.isAmenable_of_mul_comm`), using real-rank-zero projection density
(`VonNeumannAlgebra.mem_closure_realSpan_isStarProjection`), Boolean atoms `q_S`, and unitary sign
averaging `m_q = ∑_S q_S ⊗ q_S` under standard Lean axioms.

## Main declarations

* `VonNeumannAlgebra.exists_isApproximateDiagonal_of_mul_comm`: existence of a bounded approximate
  diagonal of norm at most `1` for any commutative concrete von Neumann algebra.
* `VonNeumannAlgebra.isAmenable_of_mul_comm`: amenability of any commutative concrete von Neumann
  algebra over `ℂ`.
* `VonNeumannAlgebra.isAmenable_diagVonNeumannAlgebra`: positive witness on `diagVonNeumannAlgebra`.
-/

public section

open Filter Topology
open scoped TensorProduct

namespace VonNeumannAlgebra

section CommutativeVonNeumannAmenability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isSelfAdjoint_realPart_elem {M : VonNeumannAlgebra H} (a : M) :
    IsSelfAdjoint (((1 / 2 : ℝ) : ℂ) • (a + star a)) := by
  rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm, Complex.star_def,
    Complex.conj_ofReal]

private lemma isSelfAdjoint_imagPart_elem {M : VonNeumannAlgebra H} (a : M) :
    IsSelfAdjoint (((1 / 2 : ℝ) : ℂ) • (-Complex.I • (a - star a))) := by
  rw [IsSelfAdjoint, star_smul, star_smul, star_neg, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_I, neg_neg, star_sub, star_star]
  congr 1; rw [← neg_sub a (star a), smul_neg, neg_smul]

private lemma realPart_add_I_smul_imagPart_elem {M : VonNeumannAlgebra H} (a : M) :
    ((1 / 2 : ℝ) : ℂ) • (a + star a) +
      Complex.I • (((1 / 2 : ℝ) : ℂ) • (-Complex.I • (a - star a))) = a := by
  have hstep :
      Complex.I • (((1 / 2 : ℝ) : ℂ) • (-Complex.I • (a - star a))) =
        ((1 / 2 : ℝ) : ℂ) • (a - star a) := by
    rw [smul_comm Complex.I, neg_smul, smul_neg, ← smul_assoc, smul_eq_mul, Complex.I_mul_I,
      neg_one_smul, neg_neg]
  rw [hstep, ← smul_add]
  have hadd : (a + star a) + (a - star a) = (2 : ℂ) • a := by rw [two_smul]; abel
  rw [hadd, smul_smul]; norm_num

private lemma exists_fin_starProjection_approx_single (M : VonNeumannAlgebra H) (a : M)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (m : ℕ) (p : Fin m → M) (c : Fin m → ℂ),
      (∀ j, IsStarProjection (p j)) ∧ ‖a - ∑ j, c j • p j‖ < δ := by
  classical
  set P : Set M := {p : M | IsStarProjection p}
  have hδ2 : 0 < δ / 2 := half_pos hδ
  obtain ⟨u₀, hu₀_span, hu₀_dist⟩ := Metric.mem_closure_iff.mp
    (mem_closure_realSpan_isStarProjection M (isSelfAdjoint_realPart_elem a)) (δ / 2) hδ2
  obtain ⟨v₀, hv₀_span, hv₀_dist⟩ := Metric.mem_closure_iff.mp
    (mem_closure_realSpan_isStarProjection M (isSelfAdjoint_imagPart_elem a)) (δ / 2) hδ2
  have hw_cspan : u₀ + Complex.I • v₀ ∈ Submodule.span ℂ P :=
    Submodule.add_mem _ (Submodule.span_subset_span ℝ ℂ P hu₀_span)
      (Submodule.smul_mem _ Complex.I (Submodule.span_subset_span ℝ ℂ P hv₀_span))
  obtain ⟨f, hf_supp, hf_sum⟩ := Submodule.mem_span_set.mp hw_cspan
  let e : f.support ≃ Fin f.support.card := f.support.equivFin
  refine ⟨f.support.card, fun j ↦ (e.symm j).1, fun j ↦ f (e.symm j).1,
    fun j ↦ hf_supp (e.symm j).2, ?_⟩
  have hsum_eq : ∑ j : Fin f.support.card, f (e.symm j).1 • (e.symm j).1 = u₀ + Complex.I • v₀ := by
    rw [← hf_sum, Finsupp.sum]
    exact (Equiv.sum_comp e.symm (fun x : f.support ↦ f x.1 • x.1)).trans
      (Finset.sum_coe_sort f.support (fun x ↦ f x • x))
  rw [hsum_eq, ← realPart_add_I_smul_imagPart_elem a, add_sub_add_comm]
  set u := ((1 / 2 : ℝ) : ℂ) • (a + star a)
  set v := ((1 / 2 : ℝ) : ℂ) • (-Complex.I • (a - star a))
  calc
    ‖(u - u₀) + (Complex.I • v - Complex.I • v₀)‖ ≤
        ‖u - u₀‖ + ‖Complex.I • v - Complex.I • v₀‖ := norm_add_le _ _
    _ = dist u u₀ + ‖Complex.I • (v - v₀)‖ := by rw [dist_eq_norm, smul_sub]
    _ = dist u u₀ + dist v v₀ := by
        rw [norm_smul, Complex.norm_I, one_mul, dist_eq_norm, dist_eq_norm]
    _ < δ / 2 + δ / 2 := add_lt_add hu₀_dist hv₀_dist
    _ = δ := add_halves δ

private lemma exists_fin_starProjection_approx_finset (M : VonNeumannAlgebra H)
    (F : Finset M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (p : Fin k → M),
      (∀ i, IsStarProjection (p i)) ∧
        ∀ a ∈ F, ∃ c : Fin k → ℂ, ‖a - ∑ i, c i • p i‖ < δ := by
  classical
  choose m p₀ c₀ hp₀ hc₀ using fun a : F ↦ exists_fin_starProjection_approx_single M a.1 hδ
  let ι := Σ a : F, Fin (m a)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun i ↦ p₀ (e.symm i).1 (e.symm i).2,
    fun i ↦ hp₀ (e.symm i).1 (e.symm i).2, fun a ha ↦ ?_⟩
  let aF : F := ⟨a, ha⟩
  refine ⟨fun i ↦ if h : (e.symm i).1 = aF then c₀ aF (h ▸ (e.symm i).2) else 0, ?_⟩
  have hsum :
      (∑ i : Fin (Fintype.card ι),
        (if h : (e.symm i).1 = aF then c₀ aF (h ▸ (e.symm i).2) else 0) •
          p₀ (e.symm i).1 (e.symm i).2) =
      ∑ j : Fin (m aF), c₀ aF j • p₀ aF j := by
    rw [Equiv.sum_comp e.symm (fun x : ι ↦
      (if h : x.1 = aF then c₀ aF (h ▸ x.2) else 0) • p₀ x.1 x.2), Fintype.sum_sigma,
      Finset.sum_eq_single aF]
    · simp
    · intro b _ hba; simp [hba]
    · intro ha_not; exact False.elim (ha_not (Finset.mem_univ aF))
  rw [hsum]; exact hc₀ aF

private noncomputable def commFinProd {M : VonNeumannAlgebra H}
    (hcomm : ∀ x y : M, x * y = y * x) {k : ℕ} (T : Finset (Fin k)) (f : Fin k → M) : M :=
  let _ : CommMonoid M := { (inferInstance : Monoid M) with mul_comm := hcomm }
  ∏ i ∈ T, f i

private lemma prod_isStarProjection_of_comm {M : VonNeumannAlgebra H}
    (hcomm : ∀ x y : M, x * y = y * x) {k : ℕ} (T : Finset (Fin k)) (f : Fin k → M)
    (hf : ∀ i ∈ T, IsStarProjection (f i)) :
    IsStarProjection (commFinProd hcomm T f) := by
  let _ : CommMonoid M := { (inferInstance : Monoid M) with mul_comm := hcomm }
  change IsStarProjection (∏ i ∈ T, f i)
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi ↦ (hf i hi).isIdempotentElem
  · rw [IsSelfAdjoint, star_prod]
    exact Finset.prod_congr rfl fun i hi ↦ (hf i hi).isSelfAdjoint

private noncomputable def commBooleanAtom {M : VonNeumannAlgebra H}
    (hcomm : ∀ x y : M, x * y = y * x) {k : ℕ} (p : Fin k → M) (S : Finset (Fin k)) : M :=
  commFinProd hcomm S p * commFinProd hcomm Sᶜ (fun i ↦ 1 - p i)

private lemma commBooleanAtom_isStarProjection {M : VonNeumannAlgebra H}
    (hcomm : ∀ x y : M, x * y = y * x) {k : ℕ} {p : Fin k → M}
    (hp : ∀ i, IsStarProjection (p i)) (S : Finset (Fin k)) :
    IsStarProjection (commBooleanAtom hcomm p S) := by
  have h1 := prod_isStarProjection_of_comm hcomm S p fun i _ ↦ hp i
  have h2 := prod_isStarProjection_of_comm hcomm Sᶜ (fun i ↦ 1 - p i) fun i _ ↦ (hp i).one_sub
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, commBooleanAtom]
    calc
      (commFinProd hcomm S p * commFinProd hcomm Sᶜ (fun i ↦ 1 - p i)) *
          (commFinProd hcomm S p * commFinProd hcomm Sᶜ (fun i ↦ 1 - p i)) =
        (commFinProd hcomm S p * commFinProd hcomm S p) *
          (commFinProd hcomm Sᶜ (fun i ↦ 1 - p i) * commFinProd hcomm Sᶜ (fun i ↦ 1 - p i)) := by
        rw [mul_assoc, ← mul_assoc (commFinProd hcomm Sᶜ _),
          hcomm (commFinProd hcomm Sᶜ _) (commFinProd hcomm S p), mul_assoc, mul_assoc]
      _ = commFinProd hcomm S p * commFinProd hcomm Sᶜ (fun i ↦ 1 - p i) := by
        rw [h1.isIdempotentElem.eq, h2.isIdempotentElem.eq]
  · rw [IsSelfAdjoint, commBooleanAtom, star_mul, h1.isSelfAdjoint.star_eq,
      h2.isSelfAdjoint.star_eq, hcomm]

private lemma commFinProd_eq_mul_erase {M : VonNeumannAlgebra H}
    (hcomm : ∀ x y : M, x * y = y * x) {k : ℕ} {T : Finset (Fin k)} {i : Fin k}
    (hi : i ∈ T) (f : Fin k → M) :
    commFinProd hcomm T f = f i * commFinProd hcomm (T.erase i) f := by
  let _ : CommMonoid M := { (inferInstance : Monoid M) with mul_comm := hcomm }
  exact (Finset.mul_prod_erase T f hi).symm

private lemma commBooleanAtom_mul_of_ne {M : VonNeumannAlgebra H}
    (hcomm : ∀ x y : M, x * y = y * x) {k : ℕ} {p : Fin k → M}
    (hp : ∀ i, IsStarProjection (p i)) {S T : Finset (Fin k)} (hST : S ≠ T) :
    commBooleanAtom hcomm p S * commBooleanAtom hcomm p T = 0 := by
  let _ : CommRing M := { (inferInstance : Ring M) with mul_comm := hcomm }
  have hex : ∃ i : Fin k, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
    by_contra h; push Not at h; apply hST; ext i
    exact ⟨fun hiS ↦ (h i).1 hiS, fun hiT ↦ by_contra fun hiS ↦ (h i).2 hiS hiT⟩
  obtain ⟨i, ⟨hiS, hiT⟩ | ⟨hiS, hiT⟩⟩ := hex
  · have hiTc : i ∈ Tᶜ := Finset.mem_compl.mpr hiT
    rw [commBooleanAtom, commBooleanAtom, commFinProd_eq_mul_erase hcomm hiS p,
      commFinProd_eq_mul_erase hcomm hiTc (fun j ↦ 1 - p j)]
    have hzero : p i * (1 - p i) = 0 := by
      rw [mul_sub, mul_one, (hp i).isIdempotentElem.eq, sub_self]
    calc
      (p i * commFinProd hcomm (S.erase i) p) * commFinProd hcomm Sᶜ (fun j ↦ 1 - p j) *
          (commFinProd hcomm T p *
            ((1 - p i) * commFinProd hcomm (Tᶜ.erase i) (fun j ↦ 1 - p j))) =
        (p i * (1 - p i)) * (commFinProd hcomm (S.erase i) p *
          commFinProd hcomm Sᶜ (fun j ↦ 1 - p j) *
          (commFinProd hcomm T p *
            commFinProd hcomm (Tᶜ.erase i) (fun j ↦ 1 - p j))) := by ring
      _ = 0 := by rw [hzero, zero_mul]
  · have hiSc : i ∈ Sᶜ := Finset.mem_compl.mpr hiS
    rw [commBooleanAtom, commBooleanAtom,
      commFinProd_eq_mul_erase hcomm hiSc (fun j ↦ 1 - p j),
      commFinProd_eq_mul_erase hcomm hiT p]
    have hzero : (1 - p i) * p i = 0 := by
      rw [sub_mul, one_mul, (hp i).isIdempotentElem.eq, sub_self]
    calc
      commFinProd hcomm S p *
          ((1 - p i) * commFinProd hcomm (Sᶜ.erase i) (fun j ↦ 1 - p j)) *
          ((p i * commFinProd hcomm (T.erase i) p) *
            commFinProd hcomm Tᶜ (fun j ↦ 1 - p j)) =
        ((1 - p i) * p i) * (commFinProd hcomm S p *
          commFinProd hcomm (Sᶜ.erase i) (fun j ↦ 1 - p j) *
          (commFinProd hcomm (T.erase i) p *
            commFinProd hcomm Tᶜ (fun j ↦ 1 - p j))) := by ring
      _ = 0 := by rw [hzero, zero_mul]

private lemma sum_commBooleanAtom {M : VonNeumannAlgebra H}
    (hcomm : ∀ x y : M, x * y = y * x) {k : ℕ} (p : Fin k → M) :
    ∑ S : Finset (Fin k), commBooleanAtom hcomm p S = 1 := by
  let _ : CommRing M := { (inferInstance : Ring M) with mul_comm := hcomm }
  have h1 : (∏ i ∈ (Finset.univ : Finset (Fin k)), (p i + (1 - p i))) = 1 := by simp
  rw [Finset.prod_add, Finset.powerset_univ] at h1; exact h1

private lemma eq_sum_commBooleanAtom_of_mem {M : VonNeumannAlgebra H}
    (hcomm : ∀ x y : M, x * y = y * x) {k : ℕ} {p : Fin k → M}
    (hp : ∀ i, IsStarProjection (p i)) (i : Fin k) :
    p i =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ i ∈ S),
        commBooleanAtom hcomm p S := by
  let _ : CommRing M := { (inferInstance : Ring M) with mul_comm := hcomm }
  calc
    p i = p i * ∑ S : Finset (Fin k), commBooleanAtom hcomm p S := by
      rw [sum_commBooleanAtom hcomm p, mul_one]
    _ = ∑ S : Finset (Fin k), p i * commBooleanAtom hcomm p S := Finset.mul_sum _ _ _
    _ = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ i ∈ S),
          commBooleanAtom hcomm p S := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hiS : i ∈ S
      · simp only [hiS, ↓reduceIte, commBooleanAtom]
        rw [commFinProd_eq_mul_erase hcomm hiS p, ← mul_assoc, ← mul_assoc,
          (hp i).isIdempotentElem.eq]
      · have hiSc : i ∈ Sᶜ := Finset.mem_compl.mpr hiS
        simp only [hiS, ↓reduceIte, commBooleanAtom]
        rw [commFinProd_eq_mul_erase hcomm hiSc (fun j ↦ 1 - p j)]
        have hzero : p i * (1 - p i) = 0 := by
          rw [mul_sub, mul_one, (hp i).isIdempotentElem.eq, sub_self]
        calc
          p i * (commFinProd hcomm S p *
              ((1 - p i) * commFinProd hcomm (Sᶜ.erase i) (fun j ↦ 1 - p j))) =
            (p i * (1 - p i)) * (commFinProd hcomm S p *
              commFinProd hcomm (Sᶜ.erase i) (fun j ↦ 1 - p j)) := by ring
          _ = 0 := by rw [hzero, zero_mul]

private def boolSign (b : Bool) : ℂ := if b then 1 else -1

private lemma boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> simp [boolSign]

private lemma star_boolSign (b : Bool) : star (boolSign b) = boolSign b := by
  cases b <;> simp [boolSign]

private noncomputable def signUnitary {M : VonNeumannAlgebra H} {k : ℕ}
    (q : Finset (Fin k) → M) (σ : Finset (Fin k) → Bool) : M :=
  ∑ S : Finset (Fin k), boolSign (σ S) • q S

private lemma norm_signUnitary_le_one {M : VonNeumannAlgebra H} {k : ℕ}
    {q : Finset (Fin k) → M} (hq_proj : ∀ S, IsStarProjection (q S))
    (hq_orth : ∀ {S T}, S ≠ T → q S * q T = 0)
    (hq_sum : ∑ S : Finset (Fin k), q S = 1) (σ : Finset (Fin k) → Bool) :
    ‖signUnitary q σ‖ ≤ 1 := by
  have hstar : star (signUnitary q σ) = signUnitary q σ := by
    simp only [signUnitary, star_sum, star_smul, star_boolSign]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [(hq_proj S).isSelfAdjoint.star_eq]
  have hmul : signUnitary q σ * signUnitary q σ = 1 := by
    simp only [signUnitary, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hswap : ∀ S T : Finset (Fin k),
        (boolSign (σ T) * boolSign (σ S)) • (q S * q T) =
          (boolSign (σ S) * boolSign (σ T)) • (q S * q T) :=
      fun S T ↦ by rw [mul_comm (boolSign (σ T))]
    simp_rw [hswap]
    have hdiag : ∀ S : Finset (Fin k),
        (∑ T : Finset (Fin k), (boolSign (σ S) * boolSign (σ T)) • (q S * q T)) = q S := by
      intro S; rw [Finset.sum_eq_single S]
      · rw [boolSign_mul_self, one_smul, (hq_proj S).isIdempotentElem.eq]
      · intro T _ hTS; rw [hq_orth hTS.symm, smul_zero]
      · intro hS_not; exact False.elim (hS_not (Finset.mem_univ S))
    rw [Finset.sum_congr rfl fun S _ ↦ hdiag S, hq_sum]
  have hone_le : ‖(1 : M)‖ ≤ 1 := by
    by_cases hM : Subsingleton M
    · rw [Subsingleton.elim (1 : M) 0, norm_zero]; exact zero_le_one
    · have : Nontrivial M := not_subsingleton_iff_nontrivial.mp hM; exact norm_one.le
  have hsq : ‖signUnitary q σ‖ ^ 2 ≤ 1 := by
    calc
      ‖signUnitary q σ‖ ^ 2 = ‖signUnitary q σ‖ * ‖signUnitary q σ‖ := sq _
      _ = ‖star (signUnitary q σ) * signUnitary q σ‖ := CStarRing.norm_star_mul_self.symm
      _ = ‖(1 : M)‖ := by rw [hstar, hmul]
      _ ≤ 1 := hone_le
  nlinarith [norm_nonneg (signUnitary q σ)]

private lemma sum_sign_prod_eq_zero_of_ne {k : ℕ} {S T : Finset (Fin k)} (hST : S ≠ T) :
    (∑ σ : Finset (Fin k) → Bool, boolSign (σ S) * boolSign (σ T)) = 0 := by
  classical
  let flipS : (Finset (Fin k) → Bool) ≃ (Finset (Fin k) → Bool) :=
    { toFun := fun σ ↦ Function.update σ S (!σ S)
      invFun := fun σ ↦ Function.update σ S (!σ S)
      left_inv := fun σ ↦ by ext U; by_cases hU : U = S <;> simp [hU]
      right_inv := fun σ ↦ by ext U; by_cases hU : U = S <;> simp [hU] }
  have hneg : ∀ σ : Finset (Fin k) → Bool,
      boolSign (flipS σ S) * boolSign (flipS σ T) = -(boolSign (σ S) * boolSign (σ T)) := by
    intro σ
    have hS_val : boolSign (!σ S) = -boolSign (σ S) := by cases σ S <;> simp [boolSign]
    change boolSign (Function.update σ S (!σ S) S) * boolSign (Function.update σ S (!σ S) T) =
      -(boolSign (σ S) * boolSign (σ T))
    rw [Function.update_self, Function.update_of_ne hST.symm, hS_val, neg_mul]
  have hsum_eq :
      (∑ σ : Finset (Fin k) → Bool, boolSign (flipS σ S) * boolSign (flipS σ T)) =
      ∑ σ : Finset (Fin k) → Bool, boolSign (σ S) * boolSign (σ T) :=
    Equiv.sum_comp flipS (fun σ ↦ boolSign (σ S) * boolSign (σ T))
  simp_rw [hneg, Finset.sum_neg_distrib] at hsum_eq
  exact add_self_eq_zero.mp (add_eq_zero_iff_neg_eq.mpr hsum_eq)

private noncomputable def orthogonalDiagonalTensor {M : VonNeumannAlgebra H} {k : ℕ}
    (q : Finset (Fin k) → M) : TauCeti.CompletedProjectiveTensor ℂ M M :=
  ∑ S : Finset (Fin k),
    ((⟨q S ⊗ₜ q S⟩ : TauCeti.ProjectiveTensor ℂ M M) :
      TauCeti.CompletedProjectiveTensor ℂ M M)

private lemma orthogonalDiagonalTensor_eq_average {M : VonNeumannAlgebra H} {k : ℕ}
    (q : Finset (Fin k) → M) :
    orthogonalDiagonalTensor q =
      ((Fintype.card (Finset (Fin k) → Bool) : ℂ)⁻¹) •
        ∑ σ : Finset (Fin k) → Bool,
          ((⟨signUnitary q σ ⊗ₜ signUnitary q σ⟩ : TauCeti.ProjectiveTensor ℂ M M) :
            TauCeti.CompletedProjectiveTensor ℂ M M) := by
  have hcard_ne : (Fintype.card (Finset (Fin k) → Bool) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have htmul_expand : ∀ σ : Finset (Fin k) → Bool,
      ((⟨signUnitary q σ ⊗ₜ signUnitary q σ⟩ : TauCeti.ProjectiveTensor ℂ M M) :
        TauCeti.CompletedProjectiveTensor ℂ M M) =
      ∑ S : Finset (Fin k), ∑ T : Finset (Fin k),
        (boolSign (σ S) * boolSign (σ T)) •
          ((⟨q S ⊗ₜ q T⟩ : TauCeti.ProjectiveTensor ℂ M M) :
            TauCeti.CompletedProjectiveTensor ℂ M M) := by
    intro σ
    rw [← TauCeti.CompletedProjectiveTensor.tmulL_apply]
    simp only [signUnitary, map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul,
      FunLike.coe_smul, Pi.smul_apply, TauCeti.CompletedProjectiveTensor.tmulL_apply]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun T _ ↦ ?_
    rw [mul_comm (boolSign (σ T))]
  simp_rw [htmul_expand]
  rw [Finset.sum_comm]
  have hinner : ∀ S : Finset (Fin k),
      (∑ σ : Finset (Fin k) → Bool, ∑ T : Finset (Fin k),
        (boolSign (σ S) * boolSign (σ T)) •
          ((⟨q S ⊗ₜ q T⟩ : TauCeti.ProjectiveTensor ℂ M M) :
            TauCeti.CompletedProjectiveTensor ℂ M M)) =
      (Fintype.card (Finset (Fin k) → Bool) : ℂ) •
        ((⟨q S ⊗ₜ q S⟩ : TauCeti.ProjectiveTensor ℂ M M) :
          TauCeti.CompletedProjectiveTensor ℂ M M) := by
    intro S; rw [Finset.sum_comm, Finset.sum_eq_single S]
    · simp_rw [boolSign_mul_self, one_smul]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    · intro T _ hTS; rw [← Finset.sum_smul, sum_sign_prod_eq_zero_of_ne hTS.symm, zero_smul]
    · intro hS_not; exact False.elim (hS_not (Finset.mem_univ S))
  simp_rw [hinner, ← Finset.smul_sum, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul,
    orthogonalDiagonalTensor]

private lemma norm_orthogonalDiagonalTensor_le_one {M : VonNeumannAlgebra H} {k : ℕ}
    {q : Finset (Fin k) → M} (hq_proj : ∀ S, IsStarProjection (q S))
    (hq_orth : ∀ {S T}, S ≠ T → q S * q T = 0)
    (hq_sum : ∑ S : Finset (Fin k), q S = 1) :
    ‖orthogonalDiagonalTensor q‖ ≤ 1 := by
  rw [orthogonalDiagonalTensor_eq_average q, norm_smul, norm_inv, Complex.norm_natCast]
  have hcard_pos : (0 : ℝ) < Fintype.card (Finset (Fin k) → Bool) := by
    exact_mod_cast Fintype.card_pos
  calc
    (Fintype.card (Finset (Fin k) → Bool) : ℝ)⁻¹ *
        ‖∑ σ : Finset (Fin k) → Bool,
          ((⟨signUnitary q σ ⊗ₜ signUnitary q σ⟩ : TauCeti.ProjectiveTensor ℂ M M) :
            TauCeti.CompletedProjectiveTensor ℂ M M)‖ ≤
      (Fintype.card (Finset (Fin k) → Bool) : ℝ)⁻¹ *
        ∑ σ : Finset (Fin k) → Bool,
          ‖((⟨signUnitary q σ ⊗ₜ signUnitary q σ⟩ : TauCeti.ProjectiveTensor ℂ M M) :
            TauCeti.CompletedProjectiveTensor ℂ M M)‖ := by
      gcongr; exact norm_sum_le _ _
    _ ≤ (Fintype.card (Finset (Fin k) → Bool) : ℝ)⁻¹ *
        ∑ _σ : Finset (Fin k) → Bool, (1 : ℝ) := by
      gcongr with σ _
      calc
        ‖((⟨signUnitary q σ ⊗ₜ signUnitary q σ⟩ : TauCeti.ProjectiveTensor ℂ M M) :
            TauCeti.CompletedProjectiveTensor ℂ M M)‖ ≤
          ‖signUnitary q σ‖ * ‖signUnitary q σ‖ :=
          TauCeti.CompletedProjectiveTensor.norm_coe_tmul_le _ _
        _ ≤ 1 * 1 := mul_le_mul (norm_signUnitary_le_one hq_proj hq_orth hq_sum σ)
            (norm_signUnitary_le_one hq_proj hq_orth hq_sum σ) (norm_nonneg _) zero_le_one
        _ = 1 := mul_one 1
    _ = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hcard_pos.ne']

private lemma mul'_orthogonalDiagonalTensor {M : VonNeumannAlgebra H} {k : ℕ}
    {q : Finset (Fin k) → M} (hq_proj : ∀ S, IsStarProjection (q S))
    (hq_sum : ∑ S : Finset (Fin k), q S = 1) :
    TauCeti.CompletedProjectiveTensor.mul' ℂ M (orthogonalDiagonalTensor q) = 1 := by
  simp only [orthogonalDiagonalTensor, map_sum, TauCeti.CompletedProjectiveTensor.mul'_coe_tmul]
  have hdiag : ∀ S : Finset (Fin k), q S * q S = q S := fun S ↦ (hq_proj S).isIdempotentElem.eq
  simp_rw [hdiag]; exact hq_sum

private lemma mulLeft_eq_mulRight_orthogonalDiagonalTensor {M : VonNeumannAlgebra H} {k : ℕ}
    {q : Finset (Fin k) → M} (hq_proj : ∀ S, IsStarProjection (q S))
    (hq_orth : ∀ {S T}, S ≠ T → q S * q T = 0) (T : Finset (Fin k)) :
    TauCeti.CompletedProjectiveTensor.mulLeft ℂ M (q T) (orthogonalDiagonalTensor q) =
      TauCeti.CompletedProjectiveTensor.mulRight ℂ M (q T) (orthogonalDiagonalTensor q) := by
  have hL : TauCeti.CompletedProjectiveTensor.mulLeft ℂ M (q T) (orthogonalDiagonalTensor q) =
      ((⟨q T ⊗ₜ q T⟩ : TauCeti.ProjectiveTensor ℂ M M) :
        TauCeti.CompletedProjectiveTensor ℂ M M) := by
    simp only [orthogonalDiagonalTensor, map_sum,
      TauCeti.CompletedProjectiveTensor.mulLeft_apply_coe_tmul]
    rw [Finset.sum_eq_single T]
    · rw [(hq_proj T).isIdempotentElem.eq]
    · intro S _ hST
      rw [hq_orth hST.symm, ← TauCeti.CompletedProjectiveTensor.tmulL_apply, map_zero, zero_apply]
    · intro hT_not; exact False.elim (hT_not (Finset.mem_univ T))
  have hR : TauCeti.CompletedProjectiveTensor.mulRight ℂ M (q T) (orthogonalDiagonalTensor q) =
      ((⟨q T ⊗ₜ q T⟩ : TauCeti.ProjectiveTensor ℂ M M) :
        TauCeti.CompletedProjectiveTensor ℂ M M) := by
    simp only [orthogonalDiagonalTensor, map_sum,
      TauCeti.CompletedProjectiveTensor.mulRight_apply_coe_tmul]
    rw [Finset.sum_eq_single T]
    · rw [(hq_proj T).isIdempotentElem.eq]
    · intro S _ hST
      rw [hq_orth hST, ← TauCeti.CompletedProjectiveTensor.tmulL_apply, map_zero]
    · intro hT_not; exact False.elim (hT_not (Finset.mem_univ T))
  rw [hL, hR]

private lemma mulTensor_sum_apply (M : VonNeumannAlgebra H)
    (Φ : M →L[ℂ] TauCeti.CompletedProjectiveTensor ℂ M M →L[ℂ]
      TauCeti.CompletedProjectiveTensor ℂ M M)
    (w : TauCeti.CompletedProjectiveTensor ℂ M M) {α : Type*} (s : Finset α) (g : α → M) :
    Φ (∑ x ∈ s, g x) w = ∑ x ∈ s, Φ (g x) w := by
  rw [← ContinuousLinearMap.flip_apply, map_sum]
  exact Finset.sum_congr rfl fun x _ ↦ ContinuousLinearMap.flip_apply Φ (g x) w

private lemma mulTensor_smul_apply (M : VonNeumannAlgebra H)
    (Φ : M →L[ℂ] TauCeti.CompletedProjectiveTensor ℂ M M →L[ℂ]
      TauCeti.CompletedProjectiveTensor ℂ M M)
    (w : TauCeti.CompletedProjectiveTensor ℂ M M) (c : ℂ) (a : M) :
    Φ (c • a) w = c • Φ a w := by
  rw [← ContinuousLinearMap.flip_apply, map_smul, ContinuousLinearMap.flip_apply]

private lemma mulTensor_sub_apply (M : VonNeumannAlgebra H)
    (Φ : M →L[ℂ] TauCeti.CompletedProjectiveTensor ℂ M M →L[ℂ]
      TauCeti.CompletedProjectiveTensor ℂ M M)
    (w : TauCeti.CompletedProjectiveTensor ℂ M M) (x y : M) :
    Φ (x - y) w = Φ x w - Φ y w :=
  eq_sub_of_add_eq
    ((congrArg₂ (· + ·)
      (ContinuousLinearMap.flip_apply Φ (x - y) w).symm
      (ContinuousLinearMap.flip_apply Φ y w).symm).trans
      (((map_add (Φ.flip w) (x - y) y).symm.trans
        (congrArg (Φ.flip w) (sub_add_cancel x y))).trans
        (ContinuousLinearMap.flip_apply Φ x w)))

private lemma abel_sub_sub {G : Type*} [AddCommGroup G] (u₁ u₂ v₁ v₂ : G) (h : u₂ = v₂) :
    u₁ - v₁ = (u₁ - u₂) - (v₁ - v₂) := by
  rw [h]; abel

private lemma sub_norm_bound {C₁ C₂ x y d ε : ℝ}
    (hx : x ≤ C₁ * d) (hy : y ≤ C₂ * d) (hd : 0 ≤ d) (hε : (C₁ + C₂ + 1) * d < ε) :
    x + y < ε := by
  nlinarith

private lemma clm_apply_apply_norm_le {E F G : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F] [SeminormedAddCommGroup G] [NormedSpace ℂ G]
    (Φ : E →L[ℂ] F →L[ℂ] G) (x : E) {y : F} (hy : ‖y‖ ≤ 1) :
    ‖Φ x y‖ ≤ ‖Φ‖ * ‖x‖ :=
  ((Φ x).le_opNorm y).trans
    (((mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_eq (mul_one _)).trans (Φ.le_opNorm x))

private lemma mulLeft_eq_mulRight_linearComb (M : VonNeumannAlgebra H)
    {k : ℕ} (p : Fin k → M) (q : Finset (Fin k) → M)
    (hp_expand : ∀ i : Fin k,
      p i = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ i ∈ S), q S)
    (m : TauCeti.CompletedProjectiveTensor ℂ M M)
    (hcomm_q : ∀ S, TauCeti.CompletedProjectiveTensor.mulLeft ℂ M (q S) m =
      TauCeti.CompletedProjectiveTensor.mulRight ℂ M (q S) m)
    (c : Fin k → ℂ) :
    TauCeti.CompletedProjectiveTensor.mulLeft ℂ M (∑ i, c i • p i) m =
      TauCeti.CompletedProjectiveTensor.mulRight ℂ M (∑ i, c i • p i) m := by
  have hp_comm : ∀ i : Fin k,
      TauCeti.CompletedProjectiveTensor.mulLeft ℂ M (p i) m =
        TauCeti.CompletedProjectiveTensor.mulRight ℂ M (p i) m := fun i ↦
    ((congrArg (fun x ↦ TauCeti.CompletedProjectiveTensor.mulLeft ℂ M x m)
      (hp_expand i)).trans
      (mulTensor_sum_apply M (TauCeti.CompletedProjectiveTensor.mulLeft ℂ M) m _ q)).trans
      ((Finset.sum_congr rfl fun S _ ↦ hcomm_q S).trans
        ((congrArg (fun x ↦ TauCeti.CompletedProjectiveTensor.mulRight ℂ M x m)
          (hp_expand i)).trans
          (mulTensor_sum_apply M (TauCeti.CompletedProjectiveTensor.mulRight ℂ M) m _ q)).symm)
  refine (mulTensor_sum_apply M (TauCeti.CompletedProjectiveTensor.mulLeft ℂ M) m
    Finset.univ (fun i ↦ c i • p i)).trans ?_
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
    (mulTensor_sum_apply M (TauCeti.CompletedProjectiveTensor.mulRight ℂ M) m
      Finset.univ (fun i ↦ c i • p i)).symm
  exact (mulTensor_smul_apply M (TauCeti.CompletedProjectiveTensor.mulLeft ℂ M) m (c i) (p i)).trans
    ((congrArg (c i • ·) (hp_comm i)).trans
      (mulTensor_smul_apply M (TauCeti.CompletedProjectiveTensor.mulRight ℂ M) m (c i) (p i)).symm)

private lemma exists_approx_diagonal_of_atoms (M : VonNeumannAlgebra H)
    (F : Finset M) {ε : ℝ} {k : ℕ} (p : Fin k → M)
    (happrox : ∀ a ∈ F, ∃ c : Fin k → ℂ,
      (‖TauCeti.CompletedProjectiveTensor.mulLeft ℂ M‖ +
        ‖TauCeti.CompletedProjectiveTensor.mulRight ℂ M‖ + 1) * ‖a - ∑ i, c i • p i‖ < ε)
    (q : Finset (Fin k) → M) (hq_proj : ∀ S, IsStarProjection (q S))
    (hq_orth : ∀ {S T}, S ≠ T → q S * q T = 0)
    (hq_sum : ∑ S : Finset (Fin k), q S = 1)
    (hp_expand : ∀ i : Fin k,
      p i = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) ↦ i ∈ S), q S) :
    ∃ m : TauCeti.CompletedProjectiveTensor ℂ M M,
      ‖m‖ ≤ 1 ∧ TauCeti.CompletedProjectiveTensor.mul' ℂ M m = 1 ∧
        ∀ a ∈ F,
          ‖TauCeti.CompletedProjectiveTensor.mulLeft ℂ M a m -
            TauCeti.CompletedProjectiveTensor.mulRight ℂ M a m‖ < ε := by
  let m : TauCeti.CompletedProjectiveTensor ℂ M M := orthogonalDiagonalTensor q
  have hm1 : ‖m‖ ≤ 1 := norm_orthogonalDiagonalTensor_le_one hq_proj hq_orth hq_sum
  have hmul : TauCeti.CompletedProjectiveTensor.mul' ℂ M m = 1 :=
    mul'_orthogonalDiagonalTensor hq_proj hq_sum
  have hcomm_q : ∀ S, TauCeti.CompletedProjectiveTensor.mulLeft ℂ M (q S) m =
      TauCeti.CompletedProjectiveTensor.mulRight ℂ M (q S) m :=
    mulLeft_eq_mulRight_orthogonalDiagonalTensor hq_proj hq_orth
  refine ⟨m, hm1, hmul, fun a ha ↦ ?_⟩
  obtain ⟨c, hc⟩ := happrox a ha
  let b : M := ∑ i : Fin k, c i • p i
  have hdiff :
      TauCeti.CompletedProjectiveTensor.mulLeft ℂ M a m -
        TauCeti.CompletedProjectiveTensor.mulRight ℂ M a m =
      TauCeti.CompletedProjectiveTensor.mulLeft ℂ M (a - b) m -
        TauCeti.CompletedProjectiveTensor.mulRight ℂ M (a - b) m :=
    (abel_sub_sub _ _ _ _ (mulLeft_eq_mulRight_linearComb M p q hp_expand m hcomm_q c)).trans
      (congrArg₂ (· - ·)
        (mulTensor_sub_apply M (TauCeti.CompletedProjectiveTensor.mulLeft ℂ M) m a b).symm
        (mulTensor_sub_apply M (TauCeti.CompletedProjectiveTensor.mulRight ℂ M) m a b).symm)
  exact (congrArg norm hdiff).trans_lt
    ((norm_sub_le _ _).trans_lt
      (sub_norm_bound
        (clm_apply_apply_norm_le (TauCeti.CompletedProjectiveTensor.mulLeft ℂ M) (a - b) hm1)
        (clm_apply_apply_norm_le (TauCeti.CompletedProjectiveTensor.mulRight ℂ M) (a - b) hm1)
        (norm_nonneg _) hc))

private lemma exists_approx_diagonal_elem (M : VonNeumannAlgebra H)
    (hcomm : ∀ x y : M, x * y = y * x) (F : Finset M) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : TauCeti.CompletedProjectiveTensor ℂ M M,
      ‖m‖ ≤ 1 ∧ TauCeti.CompletedProjectiveTensor.mul' ℂ M m = 1 ∧
        ∀ a ∈ F,
          ‖TauCeti.CompletedProjectiveTensor.mulLeft ℂ M a m -
            TauCeti.CompletedProjectiveTensor.mulRight ℂ M a m‖ < ε := by
  have hC : 0 < ‖TauCeti.CompletedProjectiveTensor.mulLeft ℂ M‖ +
      ‖TauCeti.CompletedProjectiveTensor.mulRight ℂ M‖ + 1 := by positivity
  obtain ⟨k, p, hp, happrox⟩ := exists_fin_starProjection_approx_finset M F (div_pos hε hC)
  have happrox' : ∀ a ∈ F, ∃ c : Fin k → ℂ,
      (‖TauCeti.CompletedProjectiveTensor.mulLeft ℂ M‖ +
        ‖TauCeti.CompletedProjectiveTensor.mulRight ℂ M‖ + 1) * ‖a - ∑ i, c i • p i‖ < ε := by
    intro a ha
    obtain ⟨c, hc⟩ := happrox a ha
    exact ⟨c, (mul_lt_mul_of_pos_left hc hC).trans_eq (mul_div_cancel₀ ε hC.ne')⟩
  exact exists_approx_diagonal_of_atoms M F p happrox' (commBooleanAtom hcomm p)
    (commBooleanAtom_isStarProjection hcomm hp)
    (fun hST ↦ commBooleanAtom_mul_of_ne hcomm hp hST)
    (sum_commBooleanAtom hcomm p)
    (eq_sum_commBooleanAtom_of_mem hcomm hp)

/-- Every commutative concrete von Neumann algebra `M : VonNeumannAlgebra H` on a complex Hilbert
space `H` admits an approximate diagonal in `M ⊗̂π M` bounded by `1`. -/
theorem exists_isApproximateDiagonal_of_mul_comm (M : VonNeumannAlgebra H)
    (hcomm : ∀ x y : M, x * y = y * x) :
    ∃ l : Filter (TauCeti.CompletedProjectiveTensor ℂ M M),
      TauCeti.IsApproximateDiagonal ℂ l ∧ ∀ᶠ m in l, ‖m‖ ≤ 1 := by
  classical
  let ι := Finset M × {r : ℝ // 0 < r}
  let instPre : Preorder ι :=
    { le := fun p q ↦ p.1 ⊆ q.1 ∧ q.2.1 ≤ p.2.1
      lt := fun p q ↦ (p.1 ⊆ q.1 ∧ q.2.1 ≤ p.2.1) ∧ ¬(q.1 ⊆ p.1 ∧ p.2.1 ≤ q.2.1)
      le_refl := fun _ ↦ ⟨Finset.Subset.refl _, le_rfl⟩
      le_trans := fun _ _ _ h12 h23 ↦ ⟨h12.1.trans h23.1, h23.2.trans h12.2⟩
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl }
  have instNonempty : Nonempty ι := ⟨(∅, ⟨1, zero_lt_one⟩)⟩
  have instDir : @IsDirected ι instPre.le :=
    ⟨fun p q ↦ ⟨(p.1 ∪ q.1, ⟨min p.2.1 q.2.1, lt_min p.2.2 q.2.2⟩),
      ⟨Finset.subset_union_left, Subtype.mk_le_mk.mpr (min_le_left p.2.1 q.2.1)⟩,
      ⟨Finset.subset_union_right, Subtype.mk_le_mk.mpr (min_le_right p.2.1 q.2.1)⟩⟩⟩
  let m : ι → TauCeti.CompletedProjectiveTensor ℂ M M :=
    fun p ↦ Classical.choose (exists_approx_diagonal_elem M hcomm p.1 p.2.2)
  have hm : ∀ p : ι,
      ‖m p‖ ≤ 1 ∧ TauCeti.CompletedProjectiveTensor.mul' ℂ M (m p) = 1 ∧
        ∀ a ∈ p.1,
          ‖TauCeti.CompletedProjectiveTensor.mulLeft ℂ M a (m p) -
            TauCeti.CompletedProjectiveTensor.mulRight ℂ M a (m p)‖ < p.2.1 :=
    fun p ↦ Classical.choose_spec (exists_approx_diagonal_elem M hcomm p.1 p.2.2)
  have hAtTopNeBot : (@Filter.atTop ι instPre).NeBot :=
    @Filter.atTop_neBot ι instPre instDir instNonempty
  refine ⟨Filter.map m (@Filter.atTop ι instPre), ?_,
    Filter.eventually_map.mpr (Filter.Eventually.of_forall fun p ↦ (hm p).1)⟩
  refine
    { tendsto_mulLeft_sub_mulRight := fun a ↦ ?_
      tendsto_mul_mul' := fun a ↦ ?_
      neBot := @Filter.map_neBot _ _ (@Filter.atTop ι instPre) m hAtTopNeBot }
  · rw [Filter.tendsto_map'_iff]
    refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
    rw [Filter.eventually_iff]
    refine (@Filter.mem_atTop_sets _ instPre _).mpr ⟨({a}, ⟨δ, hδ⟩), fun p hp ↦ ?_⟩
    rw [Set.mem_ofPred_eq, Function.comp_apply, dist_zero_right]
    exact lt_of_lt_of_le ((hm p).2.2 a (hp.1 (Finset.mem_singleton_self a))) hp.2
  · rw [Filter.tendsto_map'_iff]
    have heq : ((fun x ↦ a * TauCeti.CompletedProjectiveTensor.mul' ℂ M x) ∘ m) = fun _ ↦ a := by
      ext p
      rw [Function.comp_apply, (hm p).2.1, mul_one]
    rw [heq]
    exact tendsto_const_nhds

/-- Every commutative concrete von Neumann algebra `M : VonNeumannAlgebra H` on a complex Hilbert
space `H` is amenable (`TauCeti.IsAmenable ℂ M`). -/
theorem isAmenable_of_mul_comm (M : VonNeumannAlgebra H) (hcomm : ∀ x y : M, x * y = y * x) :
    TauCeti.IsAmenable ℂ M := by
  obtain ⟨l, hl, hbound⟩ := exists_isApproximateDiagonal_of_mul_comm M hcomm
  exact hl.isAmenable hbound

/-- Positive witness: the commutative diagonal von Neumann algebra `diagVonNeumannAlgebra` on
`EuclideanSpace ℂ (Fin 2)` is amenable. -/
theorem isAmenable_diagVonNeumannAlgebra :
    TauCeti.IsAmenable ℂ diagVonNeumannAlgebra :=
  isAmenable_of_mul_comm diagVonNeumannAlgebra fun x y ↦
    Subtype.ext (mul_comm_of_mem_diagVonNeumannAlgebra x.2 y.2)

end CommutativeVonNeumannAmenability

end VonNeumannAlgebra
