module

public import PaperLib.RingTheory.Henselian.Valuation
public import PaperLib.RingTheory.Valuation.Defectless
public import PaperLib.RingTheory.Valuation.Ramification.Unramified
public import Mathlib.FieldTheory.Perfect

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import PaperLib.ModelTheory.Algebra.TameHenselianPCFCore.OstrowskiTame
import PaperLib.RingTheory.Valuation.Ramification.Basic
import PaperLib.RingTheory.Valuation.Ramification.Ostrowski

/-!
# Semi-Perfectness Lifting for Mixed-Characteristic Henselian Valuations

This module develops foundational results on semi-perfectness of quotient rings `A / (ϖ)` for
rank-one Henselian valuation subrings `A ⊆ K` of mixed characteristic `(0, p)` under standard
Lean axioms:

1. **Residue perfection and `p`-divisibility**: Semi-perfectness of `A / (ϖ)` for a nonzero
   `ϖ ∈ 𝔪_A` implies that `ResidueField A` is perfect and (when `A` is rank-one and non-discrete)
   that the value group of `A` is `p`-divisible.
2. **Unramified lifting**: Semi-perfectness of `A / (ϖ)` (with `ϖ ∣ p`) lifts directly to any
   finite unramified extension `L / K` with the same modulus `ϖ`.
3. **Coprime-degree lifting**: Over a rank-one non-discrete Henselian valued field of mixed
   characteristic `(0, p)`, semi-perfectness lifts across any finite extension `L / K` whose degree
   is coprime to `p`, by factoring through the maximal unramified subextension and using a
   `p`-th-power value-group coset basis on the totally tamely ramified part.

## Main results

* `PaperLib.ValuationSubring.perfectField_of_isAlgebraic`: algebraic extensions of perfect fields
  are perfect.
* `PaperLib.ValuationSubring.perfectField_residueField_of_semiperfect`: semi-perfectness of
  `A / (ϖ)` implies perfection of `ResidueField A`.
* `PaperLib.ValuationSubring.isPDivisibleValueGroup_of_semiperfect`: semi-perfectness of `A / (ϖ)`
  implies `p`-divisibility of the value group in rank one (non-discrete).
* `PaperLib.ValuationSubring.exists_semiperfect_dvd_prime`: replacing the semi-perfectness modulus
  by a divisor of `p`.
* `PaperLib.ValuationSubring.semiperfect_lift_unramified`: lifting semi-perfectness across finite
  unramified extensions.
* `PaperLib.ValuationSubring.semiperfect_lift_coprime`: lifting semi-perfectness across finite
  extensions of degree coprime to `p`.

## References

* F.-V. Kuhlmann and A. Rzepka, *The valuation theory of deeply ramified fields and its connection
  with defect extensions*, Trans. Amer. Math. Soc. **376** (2023), no. 4, 2693–2738,
  DOI `10.1090/tran/8763`.
* M. Ketelsen, S. Ramello, and P. Szewczyk, *Definable Henselian valuations in positive residue
  characteristic*, J. Symbolic Logic (2024), §4, DOI `10.1017/jsl.2024.51`.
-/

public section

universe u

open ValuationSubring

namespace PaperLib.ValuationSubring

open Polynomial IsLocalRing
open scoped NNReal

section SemiperfectLifting

private lemma prime_dvd_add_pow_sub {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (x y : R) :
    (p : R) ∣ (x + y) ^ p - (x ^ p + y ^ p) := by
  have hexp : (x + y) ^ p - (x ^ p + y ^ p) =
      ∑ j ∈ Finset.Ico 1 p, x ^ j * y ^ (p - j) * (Nat.choose p j : R) := by
    rw [add_pow, Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self,
      show Finset.range p = insert 0 (Finset.Ico 1 p) by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        have := hp.pos; omega,
      Finset.sum_insert (by simp)]
    simp only [Nat.choose_self, Nat.cast_one, mul_one, pow_zero, Nat.sub_self,
      Nat.choose_zero_right, Nat.sub_zero, one_mul]
    ring
  rw [hexp]
  refine Finset.dvd_sum fun j hj ↦ ?_
  have ⟨hj1, hjp⟩ := Finset.mem_Ico.mp hj
  obtain ⟨m, hm⟩ := hp.dvd_choose_self (by omega) hjp
  refine ⟨x ^ j * y ^ (p - j) * (m : R), ?_⟩
  rw [hm, Nat.cast_mul]; ring

private lemma prime_dvd_sum_pow_sub {R ι : Type*} [CommRing R] {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → R) :
    (p : R) ∣ (∑ i ∈ s, f i) ^ p - ∑ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hp.ne_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := prime_dvd_add_pow_sub hp (f a) (∑ i ∈ s, f i)
    have hsum : (f a + ∑ i ∈ s, f i) ^ p - (f a ^ p + ∑ i ∈ s, f i ^ p) =
        ((f a + ∑ i ∈ s, f i) ^ p - (f a ^ p + (∑ i ∈ s, f i) ^ p)) +
          ((∑ i ∈ s, f i) ^ p - ∑ i ∈ s, f i ^ p) := by ring
    rw [hsum]
    exact dvd_add h1 ih

/-- Every algebraic extension of a perfect field is again perfect. -/
theorem perfectField_of_isAlgebraic {K L : Type*} [_root_.Field K] [_root_.Field L]
    [Algebra K L] [PerfectField K] [Algebra.IsAlgebraic K L] : PerfectField L := by
  refine ⟨fun {f} hf ↦ ?_⟩
  let Ω := AlgebraicClosure L
  have _ : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.trans K L Ω
  have _ : Algebra.IsSeparable K Ω := inferInstance
  have _ : Algebra.IsSeparable L Ω := Algebra.isSeparable_tower_top_of_isSeparable K L Ω
  have hf_deg : (f.map (algebraMap L Ω)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap L Ω).injective]
    exact hf.degree_pos.ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (f.map (algebraMap L Ω)) hf_deg
  have hsep_min : (minpoly L α).Separable := Algebra.IsSeparable.isSeparable L α
  have hdvd : minpoly L α ∣ f :=
    minpoly.dvd L α (by rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hα)
  have hassoc : Associated (minpoly L α) f :=
    (minpoly.irreducible (Algebra.IsIntegral.isIntegral _)).associated_of_dvd hf hdvd
  obtain ⟨u, hu⟩ := hassoc
  rw [← hu]
  exact hsep_min.mul_unit u.isUnit

/-- If `A / (ϖ)` is semi-perfect for some `ϖ ∈ 𝔪_A` in residue characteristic `p`, then
`ResidueField A` is perfect. -/
theorem perfectField_residueField_of_semiperfect {K : Type*} [_root_.Field K]
    (A : ValuationSubring K) {p : ℕ} [Fact p.Prime] [CharP (ResidueField A) p]
    (ϖ : A) (hϖm : ϖ ∈ maximalIdeal A) (hSemi : ∀ a : A, ∃ b : A, ϖ ∣ a - b ^ p) :
    PerfectField (ResidueField A) := by
  have hp : p.Prime := Fact.out
  have _ : ExpChar (ResidueField A) p := ExpChar.prime hp
  have hsurj : Function.Surjective (frobenius (ResidueField A) p) := fun r ↦ by
    obtain ⟨a, rfl⟩ := residue_surjective r
    obtain ⟨b, q, hq⟩ := hSemi a
    refine ⟨residue A b, ?_⟩
    rw [frobenius_def, ← map_pow]
    have h0 : residue A (a - b ^ p) = 0 := by
      rw [hq, map_mul, (residue_eq_zero_iff ϖ).mpr hϖm, zero_mul]
    rw [map_sub, sub_eq_zero] at h0
    exact h0.symm
  have _ : PerfectRing (ResidueField A) p := PerfectRing.ofSurjective (ResidueField A) p hsurj
  exact PerfectRing.toPerfectField (ResidueField A) p

/-- If `A` is a rank-one non-discrete valuation subring and `A / (ϖ)` is semi-perfect for some
nonzero `ϖ ∈ 𝔪_A`, then the value group of `A` is `p`-divisible. -/
theorem isPDivisibleValueGroup_of_semiperfect {K : Type*} [_root_.Field K]
    (A : ValuationSubring K) {p : ℕ} [Fact p.Prime] (hRank : A.HasRankOne) (hnd : A.IsNonDiscrete)
    (ϖ : A) (hϖ0 : (ϖ : K) ≠ 0) (hϖm : ϖ ∈ maximalIdeal A)
    (hSemi : ∀ a : A, ∃ b : A, ϖ ∣ a - b ^ p) : A.IsPDivisibleValueGroup p := by
  have hp : p.Prime := Fact.out
  have hArch : MulArchimedean A.ValueGroupˣ :=
    ((hasRankOne_iff_ne_top_and_mulArchimedean A).mp hRank).2
  let gϖ : A.ValueGroupˣ := Units.mk0 (A.valuation (ϖ : K)) (A.valuation.ne_zero_iff.mpr hϖ0)
  have hgϖ_lt : gϖ < 1 :=
    Units.val_lt_val.mp (by simpa [gϖ] using (A.valuation_lt_one_iff ϖ).mp hϖm)
  have hsmall : ∀ g : A.ValueGroupˣ, gϖ < g → g ≤ 1 → ∃ h : A.ValueGroupˣ, h ^ p = g :=
    fun g hgt hle ↦ by
      obtain ⟨x, hx⟩ := A.valuation_surjective (g : A.ValueGroup)
      have hxA : x ∈ A := (A.valuation_le_one_iff x).mp (hx.symm ▸ Units.val_le_val.mpr hle)
      obtain ⟨b, q, hq⟩ := hSemi ⟨x, hxA⟩
      have hdiff : x - (b : K) ^ p = (ϖ : K) * (q : K) := congrArg Subtype.val hq
      have hdiff_lt : A.valuation (x - (b : K) ^ p) < A.valuation x := by
        rw [hdiff, map_mul, hx]
        have hq_le : A.valuation (q : K) ≤ 1 := (A.valuation_le_one_iff _).mpr q.2
        calc A.valuation (ϖ : K) * A.valuation (q : K)
            ≤ A.valuation (ϖ : K) * 1 := mul_le_mul' le_rfl hq_le
          _ = (gϖ : A.ValueGroup) := by simp [gϖ]
          _ < (g : A.ValueGroup) := Units.val_lt_val.mpr hgt
      have hbp_eq : A.valuation ((b : K) ^ p) = (g : A.ValueGroup) := by
        have hsum : (b : K) ^ p = x - (x - (b : K) ^ p) := by ring
        rw [hsum, A.valuation.map_sub_eq_of_lt_left hdiff_lt, hx]
      have hb0 : (b : K) ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow hp.ne_zero, map_zero] at hbp_eq; exact g.ne_zero hbp_eq.symm
      refine ⟨Units.mk0 (A.valuation (b : K)) (A.valuation.ne_zero_iff.mpr hb0), Units.ext ?_⟩
      simpa [Units.val_pow_eq_pow_val, ← map_pow] using hbp_eq
  obtain ⟨u, hϖ_lt_u, hu_lt_1⟩ := hnd.exists_between hgϖ_lt
  obtain ⟨hu_rt, hhu_rt⟩ := hsmall u hϖ_lt_u hu_lt_1.le
  have hle1 : ∀ n : ℕ, ∀ g : A.ValueGroupˣ, u ^ n ≤ g → g ≤ 1 →
      ∃ h : A.ValueGroupˣ, h ^ p = g := by
    intro n; induction n with
    | zero =>
      intro g hge hle
      have : g = 1 := le_antisymm hle (by simpa using hge)
      exact ⟨1, by simp [this]⟩
    | succ n ih =>
      intro g hge hle
      by_cases hgt : gϖ < g
      · exact hsmall g hgt hle
      · push Not at hgt
        have hg_lt_u : g < u := lt_of_le_of_lt hgt hϖ_lt_u
        have h1 : u ^ n ≤ g * u⁻¹ := by
          have := mul_le_mul' hge (le_refl u⁻¹)
          rwa [pow_succ, mul_assoc, mul_inv_cancel, mul_one] at this
        have h2 : g * u⁻¹ ≤ 1 := by
          simpa [mul_inv_cancel] using mul_le_mul' hg_lt_u.le (le_refl u⁻¹)
        obtain ⟨h₁, hh₁⟩ := ih (g * u⁻¹) h1 h2
        exact ⟨h₁ * hu_rt, by rw [mul_pow, hh₁, hhu_rt, mul_assoc, inv_mul_cancel, mul_one]⟩
  intro g
  rcases le_total g 1 with hle | hge
  · obtain ⟨n, hn⟩ := hArch.arch g⁻¹ (one_lt_inv'.mpr hu_lt_1)
    have hun : u ^ n ≤ g := by
      have h1 : g⁻¹ ≤ (u ^ n)⁻¹ := by simpa [inv_pow] using hn
      exact inv_le_inv_iff.mp h1
    exact hle1 n g hun hle
  · obtain ⟨n, hn⟩ := hArch.arch g (one_lt_inv'.mpr hu_lt_1)
    have hun : u ^ n ≤ g⁻¹ := by
      have h1 : g ≤ (u ^ n)⁻¹ := by simpa [inv_pow] using hn
      exact le_inv_of_le_inv h1
    obtain ⟨h, hh⟩ := hle1 n g⁻¹ hun (inv_le_one'.mpr hge)
    exact ⟨h⁻¹, by rw [inv_pow, hh, inv_inv]⟩

/-- Given a semi-perfectness modulus `ϖ ∈ 𝔪_A \ {0}` in mixed characteristic `(0, p)`, there is a
modulus `ϖ₁ ∈ 𝔪_A \ {0}` dividing `p` such that `A / (ϖ₁)` is semi-perfect. -/
theorem exists_semiperfect_dvd_prime {K : Type*} [_root_.Field K] (A : ValuationSubring K)
    {p : ℕ} [Fact p.Prime] [CharZero K] [CharP (ResidueField A) p]
    (ϖ : A) (hϖ0 : (ϖ : K) ≠ 0) (hϖm : ϖ ∈ maximalIdeal A)
    (hSemi : ∀ a : A, ∃ b : A, ϖ ∣ a - b ^ p) :
    ∃ ϖ₁ : A, (ϖ₁ : K) ≠ 0 ∧ ϖ₁ ∈ maximalIdeal A ∧ ϖ₁ ∣ (p : A) ∧
      ∀ a : A, ∃ b : A, ϖ₁ ∣ a - b ^ p := by
  have hp : p.Prime := Fact.out
  have hp0 : ((p : A) : K) ≠ 0 := by simp [hp.ne_zero]
  have hpm : (p : A) ∈ maximalIdeal A :=
    (residue_eq_zero_iff (p : A)).mp (by rw [map_natCast]; exact CharP.cast_eq_zero _ p)
  rcases le_total (A.valuation (ϖ : K)) (A.valuation ((p : A) : K)) with hle | hle
  · refine ⟨(p : A), hp0, hpm, dvd_rfl, fun a ↦ ?_⟩
    obtain ⟨b, hb⟩ := hSemi a
    have hpdvd : (p : A) ∣ ϖ := by
      have hdiv : A.valuation ((ϖ : K) / ((p : A) : K)) ≤ 1 := by
        rw [map_div₀]
        exact (div_le_one₀ (zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr hp0))).mpr hle
      refine ⟨⟨(ϖ : K) / ((p : A) : K), (A.valuation_le_one_iff _).mp hdiv⟩, Subtype.ext ?_⟩
      change (ϖ : K) = ((p : A) : K) * ((ϖ : K) / ((p : A) : K))
      rw [mul_div_cancel₀ _ hp0]
    exact ⟨b, dvd_trans hpdvd hb⟩
  · refine ⟨ϖ, hϖ0, hϖm, ?_, hSemi⟩
    have hdiv : A.valuation (((p : A) : K) / (ϖ : K)) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one₀ (zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr hϖ0))).mpr hle
    refine ⟨⟨((p : A) : K) / (ϖ : K), (A.valuation_le_one_iff _).mp hdiv⟩, Subtype.ext ?_⟩
    change ((p : A) : K) = (ϖ : K) * (((p : A) : K) / (ϖ : K))
    rw [mul_div_cancel₀ _ hϖ0]

/-- Semi-perfectness of `A / (ϖ)` (with `ϖ ∣ p`) lifts to any finite unramified extension `L / K`
with the same modulus `ϖ`. -/
theorem semiperfect_lift_unramified {K L : Type u} [_root_.Field K] [_root_.Field L]
    [Algebra K L] [FiniteDimensional K L] (A : ValuationSubring K) [HenselianLocalRing A]
    {p : ℕ} [Fact p.Prime] [CharZero K] [CharP (ResidueField A) p]
    (hunr : IsUnramifiedValExt (A.comap_algebraicExtension (L := L)))
    (ϖ : A) (hϖ0 : (ϖ : K) ≠ 0) (hϖm : ϖ ∈ maximalIdeal A) (hϖp : ϖ ∣ (p : A))
    (hSemi : ∀ a : A, ∃ b : A, ϖ ∣ a - b ^ p) :
    let B := A.algebraicExtension L
    let ϖB : B := algebraMap A B ϖ
    (ϖB : L) ≠ 0 ∧ ϖB ∈ maximalIdeal B ∧ ϖB ∣ (p : B) ∧
      ∀ z : B, ∃ r : B, ϖB ∣ z - r ^ p := by
  intro B ϖB
  have hp : p.Prime := Fact.out
  let hAB := A.comap_algebraicExtension (L := L)
  have hϖB0 : (ϖB : L) ≠ 0 := by
    rw [coe_algebraMap_of_hasExtension]; exact (_root_.map_ne_zero (algebraMap K L)).mpr hϖ0
  have hϖBm : ϖB ∈ maximalIdeal B := by
    apply (B.valuation_lt_one_iff ϖB).mpr
    rw [coe_algebraMap_of_hasExtension, ← ValueGroup.map_valuation A B,
      ← map_one (ValueGroup.map A B)]
    exact ValueGroup.map_strictMono A B ((A.valuation_lt_one_iff ϖ).mp hϖm)
  have hϖBp : ϖB ∣ (p : B) := by
    obtain ⟨q, hq⟩ := hϖp
    refine ⟨algebraMap A B q, ?_⟩
    have := congrArg (algebraMap A B) hq
    simpa [map_natCast, map_mul] using this
  refine ⟨hϖB0, hϖBm, hϖBp, ?_⟩
  let _ : Algebra A B := (restrictAlgebraMap hAB).toAlgebra
  let _ : Algebra (ResidueField A) (ResidueField B) := (residueFieldMap hAB).toAlgebra
  have _ : FiniteDimensional (ResidueField A) (ResidueField B) :=
    finiteDimensional_residueField_of_comap_eq hAB
  obtain ⟨θ, f, hf_mon, -, -, -, -, -, e, heθ⟩ :=
    exists_primitive_integral_generator_of_isUnramifiedValExt hAB hunr
  let pb : PowerBasis A B := (AdjoinRoot.powerBasis' hf_mon).map e.symm
  have hpb_gen : pb.gen = θ := by
    change e.symm (AdjoinRoot.root f) = θ
    rw [← heθ, e.symm_apply_apply]
  set n := pb.dim
  let b : Module.Basis (Fin n) A B := pb.basis
  have hb_apply : ∀ j : Fin n, b j = θ ^ (j : ℕ) := fun j ↦ by
    change pb.basis j = θ ^ (j : ℕ)
    rw [PowerBasis.basis_eq_pow, hpb_gen]
  let T : (Fin n → A) →ₗ[A] B :=
    { toFun := fun c ↦ ∑ j : Fin n, c j • (θ ^ (j : ℕ)) ^ p
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [Finset.smul_sum, mul_smul] }
  let M : Matrix (Fin n) (Fin n) A := LinearMap.toMatrix (Pi.basisFun A (Fin n)) b T
  have _ : CharP (ResidueField B) p :=
    (RingHom.charP_iff_charP (residueFieldMap hAB) p).mp inferInstance
  have _ : PerfectField (ResidueField A) :=
    perfectField_residueField_of_semiperfect A ϖ hϖm hSemi
  have hres_eq_alg : ∀ (a : A) (x : B),
      residue B (a • x) = residue A a • residue B x := fun a x ↦ by
    change residue B (restrictAlgebraMap hAB a * x) =
      residueFieldMap hAB (residue A a) * residue B x
    rw [map_mul, residueFieldMap_residue hAB a]
  have hspan_res :
      ⊤ ≤ Submodule.span (ResidueField A) (Set.range fun j : Fin n ↦ residue B (b j)) := by
    intro r _
    obtain ⟨x, rfl⟩ := residue_surjective r
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [hres_eq_alg]
    exact Submodule.smul_mem _ (residue A (b.repr x j)) (Submodule.subset_span ⟨j, rfl⟩)
  have hb_K_li : LinearIndependent K (fun j : Fin n ↦ (b j : L)) := by
    classical
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra! hne
    have hsupp_ne : (Finset.univ.filter fun j : Fin n ↦ g j ≠ 0).Nonempty := by
      obtain ⟨j, hj⟩ := hne; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    obtain ⟨j₀, hj₀_mem, hj₀_max⟩ := (Finset.univ.filter fun j : Fin n ↦ g j ≠ 0).exists_max_image
      (fun j ↦ A.valuation (g j)) hsupp_ne
    have hg₀ : g j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
    have hcoeff_mem : ∀ j : Fin n, g j / g j₀ ∈ A := fun j ↦ by
      rw [← A.valuation_le_one_iff, map_div₀]
      by_cases hj : g j = 0
      · simp [hj]
      · exact (div_le_one₀ (zero_lt_iff.mpr (A.valuation.ne_zero_iff.mpr hg₀))).mpr
          (hj₀_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
    let c : Fin n → A := fun j ↦ ⟨g j / g j₀, hcoeff_mem j⟩
    have hsumB : ∑ j : Fin n, c j • b j = 0 := Subtype.ext <| by
      have h1 : (algebraMap K L (g j₀))⁻¹ * (∑ j : Fin n, g j • (b j : L)) = 0 := by
        rw [hg, mul_zero]
      rw [Finset.mul_sum] at h1
      rw [show ((∑ j : Fin n, c j • b j : B) : L) = ∑ j : Fin n, ((c j • b j : B) : L) from
        map_sum B.subtype _ _, ZeroMemClass.coe_zero, ← h1]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Algebra.smul_def, Algebra.smul_def]
      change algebraMap K L (g j / g j₀) * (b j : L) =
        (algebraMap K L (g j₀))⁻¹ * (algebraMap K L (g j) * (b j : L))
      rw [map_div₀, div_eq_inv_mul, mul_assoc]
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent c hsumB j₀
    have h1 : (c j₀ : K) = 1 := div_self hg₀
    exact one_ne_zero (h1.symm.trans (congrArg Subtype.val h0))
  have hn_le : n ≤ Module.finrank (ResidueField A) (ResidueField B) := by
    have h1 : n ≤ Module.finrank K L := by
      simpa using hb_K_li.fintype_card_le_finrank
    have h2 : Module.finrank K L = Module.finrank (ResidueField A) (ResidueField B) := by
      rw [hunr.finrank_eq_inertiaDegree, inertiaDegree_def hAB]
    exact h2 ▸ h1
  have hn_eq : n = Module.finrank (ResidueField A) (ResidueField B) := by
    refine le_antisymm hn_le ?_
    have h1 : Module.finrank (ResidueField A) (ResidueField B) ≤ Fintype.card (Fin n) := by
      classical
      rw [← finrank_top (ResidueField A) (ResidueField B), ← top_unique hspan_res]
      exact (finrank_span_le_card _).trans (by
        simpa [Set.toFinset_range] using
          (Finset.card_image_le : (Finset.univ.image fun j : Fin n ↦ residue B (b j)).card ≤ _))
    simpa using h1
  have hbRes_li : LinearIndependent (ResidueField A) (fun j : Fin n ↦ residue B (b j)) := by
    let φ : (Fin n → ResidueField A) →ₗ[ResidueField A] ResidueField B :=
      { toFun := fun g ↦ ∑ j : Fin n, g j • residue B (b j)
        map_add' := fun g₁ g₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r g ↦ by simp [Finset.smul_sum, mul_smul] }
    have hφ_surj : Function.Surjective φ := fun r ↦ by
      have hr : r ∈ Submodule.span (ResidueField A) (Set.range fun j : Fin n ↦ residue B (b j)) :=
        hspan_res Submodule.mem_top
      obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hr
      refine ⟨fun j ↦ c j, ?_⟩
      change ∑ j : Fin n, c j • residue B (b j) = r
      rw [← hc, Finsupp.sum_fintype c (fun i a ↦ a • residue B (b i)) (fun _ ↦ zero_smul _ _)]
    have hfin_eq : Module.finrank (ResidueField A) (Fin n → ResidueField A) =
        Module.finrank (ResidueField A) (ResidueField B) := by
      rw [Module.finrank_pi, Fintype.card_fin, hn_eq]
    have hφ_inj : Function.Injective φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr hφ_surj
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hg0 : φ g = φ 0 := by
      rw [map_zero]; exact hg
    exact congrFun (hφ_inj hg0) j
  have hbRes_pow_li :
      LinearIndependent (ResidueField A) (fun j : Fin n ↦ (residue B (b j)) ^ p) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have hsurj_frob : Function.Surjective (frobenius (ResidueField A) p) := fun r ↦ by
      obtain ⟨a, rfl⟩ := residue_surjective r
      obtain ⟨y, q, hq⟩ := hSemi a
      refine ⟨residue A y, ?_⟩
      rw [frobenius_def, ← map_pow]
      have h0 : residue A (a - y ^ p) = 0 := by
        rw [hq, map_mul, (residue_eq_zero_iff ϖ).mpr hϖm, zero_mul]
      rw [map_sub, sub_eq_zero] at h0
      exact h0.symm
    choose d hd using fun i : Fin n ↦ hsurj_frob (g i)
    have hpow0 : (∑ i : Fin n, d i • residue B (b i)) ^ p = 0 := by
      rw [sum_pow_char]
      have heq : ∑ i : Fin n, (d i • residue B (b i)) ^ p =
          ∑ i : Fin n, g i • (residue B (b i)) ^ p := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [_root_.smul_pow, ← frobenius_def, hd i]
      rw [heq, hg]
    have hsum0 : ∑ i : Fin n, d i • residue B (b i) = 0 := eq_zero_of_pow_eq_zero hpow0
    have hdj : d j = 0 := Fintype.linearIndependent_iff.mp hbRes_li d hsum0 j
    rw [← hd j, frobenius_def, hdj, zero_pow hp.ne_zero]
  have hM_mul : ∀ j : Fin n, (b j) ^ p = ∑ i : Fin n, M i j • b i := fun j ↦ by
    have h1 := LinearMap.toMatrix_mulVec_repr (Pi.basisFun A (Fin n)) b T (Pi.single j 1)
    have hTj : T (Pi.single j 1) = (b j) ^ p := by
      change ∑ i : Fin n, Pi.single (M := fun _ ↦ A) j 1 i • (θ ^ (i : ℕ)) ^ p = (b j) ^ p
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij])
        (fun h ↦ absurd (Finset.mem_univ j) h)]
      simp [hb_apply j]
    rw [hTj] at h1
    conv_lhs => rw [← b.sum_repr ((b j) ^ p)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : M i j = b.repr ((b j) ^ p) i := by
      have hi' := congrFun h1 i
      simp only [Matrix.mulVec, dotProduct, Pi.basisFun_repr, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hi'
      exact hi'
    rw [← hi]
  have hM_res_inj : Function.Injective (M.map (residue A)).mulVec := fun v₁ v₂ hv ↦ by
    have h0 : (M.map (residue A)).mulVec (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hv, sub_self]
    have hsum : ∑ j : Fin n, (v₁ j - v₂ j) • (residue B (b j)) ^ p = 0 := by
      have h1 : ∀ j : Fin n, (residue B (b j)) ^ p =
          ∑ i : Fin n, residue A (M i j) • residue B (b i) := fun j ↦ by
        rw [← map_pow, hM_mul j, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hres_eq_alg]
      simp_rw [h1, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi := congrFun h0 i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.sub_apply, Pi.zero_apply] at hi
      have hcomb : ∑ j : Fin n, (v₁ j - v₂ j) • (residue A (M i j) • residue B (b i)) =
          (∑ j : Fin n, residue A (M i j) * (v₁ j - v₂ j)) • residue B (b i) := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul, mul_comm]
      rw [hcomb, hi, zero_smul]
    ext j
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hbRes_pow_li _ hsum j)
  have hdet_unit : IsUnit M.det := by
    have hres_unit : IsUnit (M.map (residue A)).det := by
      have hlin_inj : Function.Injective (M.map (residue A)).mulVecLin := hM_res_inj
      have hlin_bij : Function.Bijective (M.map (residue A)).mulVecLin :=
        ⟨hlin_inj, LinearMap.injective_iff_surjective.mp hlin_inj⟩
      let eL := LinearEquiv.ofBijective (M.map (residue A)).mulVecLin hlin_bij
      let N : Matrix (Fin n) (Fin n) (ResidueField A) :=
        LinearMap.toMatrix' eL.symm.toLinearMap
      have hNM : N * M.map (residue A) = 1 := by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one]
        exact LinearMap.ext fun v ↦ by
          change (Matrix.toLin' N) ((M.map (residue A)).mulVecLin v) = v
          rw [Matrix.toLin'_toMatrix']
          exact eL.symm_apply_apply v
      have hdet1 : (M.map (residue A)).det * N.det = 1 := by
        rw [mul_comm, ← Matrix.det_mul, hNM, Matrix.det_one]
      exact isUnit_iff_exists_inv.mpr ⟨N.det, hdet1⟩
    have hdet_map : residue A M.det = (M.map (residue A)).det := RingHom.map_det (residue A) M
    rw [← hdet_map] at hres_unit
    exact (residue_ne_zero_iff_isUnit M.det).mp hres_unit.ne_zero
  have hM_unit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hdet_unit
  obtain ⟨U, hU⟩ := hM_unit
  let Uinv : Matrix (Fin n) (Fin n) A := (U⁻¹ : (Matrix (Fin n) (Fin n) A)ˣ)
  have hMU : M * Uinv = 1 := by
    change M * (U⁻¹ : (Matrix (Fin n) (Fin n) A)ˣ) = 1; rw [← hU, Units.mul_inv]
  intro z
  let c : Fin n → A := Uinv.mulVec (b.repr z)
  have hTc : T c = z := by
    apply b.repr.injective
    apply Finsupp.ext
    intro i
    have h1 := LinearMap.toMatrix_mulVec_repr (Pi.basisFun A (Fin n)) b T c
    have h2 : M.mulVec c = b.repr z := by
      dsimp only [c]
      rw [Matrix.mulVec_mulVec, hMU, Matrix.one_mulVec]
    exact congrFun (h1.symm.trans h2) i
  choose a ha using fun j : Fin n ↦ hSemi (c j)
  let r : B := ∑ j : Fin n, a j • b j
  refine ⟨r, ?_⟩
  have hpow_dvd : (p : B) ∣ r ^ p - ∑ j : Fin n, (a j • b j) ^ p :=
    prime_dvd_sum_pow_sub hp Finset.univ (fun j ↦ a j • b j)
  have hdiff_sum : z - ∑ j : Fin n, (a j • b j) ^ p =
      ∑ j : Fin n, (c j - (a j) ^ p) • (b j) ^ p := by
    rw [← hTc]
    change (∑ j : Fin n, c j • (θ ^ (j : ℕ)) ^ p) - ∑ j : Fin n, (a j • b j) ^ p = _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hb_apply j, _root_.smul_pow, sub_smul]
  have hϖ_dvd_sum : ϖB ∣ z - ∑ j : Fin n, (a j • b j) ^ p := by
    rw [hdiff_sum]
    refine Finset.dvd_sum fun j _ ↦ ?_
    obtain ⟨q, hq⟩ := ha j
    refine ⟨restrictAlgebraMap hAB q * (b j) ^ p, ?_⟩
    change restrictAlgebraMap hAB (c j - a j ^ p) * b j ^ p = _
    rw [hq, map_mul, mul_assoc]
    rfl
  have hsplit : z - r ^ p =
      (z - ∑ j : Fin n, (a j • b j) ^ p) - (r ^ p - ∑ j : Fin n, (a j • b j) ^ p) := by ring
  rw [hsplit]
  exact dvd_sub hϖ_dvd_sum (dvd_trans hϖBp hpow_dvd)

private lemma semiperfect_lift_totallyRamified {K L : Type u} [_root_.Field K] [_root_.Field L]
    [Algebra K L] [FiniteDimensional K L] (A : ValuationSubring K) [HenselianLocalRing A]
    {p : ℕ} [Fact p.Prime] [CharZero K]
    (hRank : A.HasRankOne) (hnd : A.IsNonDiscrete) (hpdiv : A.IsPDivisibleValueGroup p)
    (he_eq : extRamificationIndex (A.comap_algebraicExtension (L := L)) = Module.finrank K L)
    (hcop : Nat.Coprime p (extRamificationIndex (A.comap_algebraicExtension (L := L))))
    (ϖ : A) (hϖ0 : (ϖ : K) ≠ 0) (hϖm : ϖ ∈ maximalIdeal A) (hϖp : ϖ ∣ (p : A))
    (hSemi : ∀ a : A, ∃ b : A, ϖ ∣ a - b ^ p) :
    let B := A.algebraicExtension L
    ∃ ϖB : B, (ϖB : L) ≠ 0 ∧ ϖB ∈ maximalIdeal B ∧ ϖB ∣ (p : B) ∧
      ∀ z : B, ∃ r : B, ϖB ∣ z - r ^ p := by
  intro B
  have hp : p.Prime := Fact.out
  let hAB := A.comap_algebraicExtension (L := L)
  let H := (mapValueGroupUnits hAB).range
  let Q := B.ValueGroupˣ ⧸ H
  have _ : Finite Q := finite_valueGroup_quotient hAB
  let _ : Fintype Q := Fintype.ofFinite Q
  have hcardQ : Fintype.card Q = Module.finrank K L := by
    rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, ← extRamificationIndex_def hAB, he_eq]
  have hϖ_lt : A.valuation (ϖ : K) < 1 := (A.valuation_lt_one_iff ϖ).mp hϖm
  let gϖ : A.ValueGroupˣ := Units.mk0 (A.valuation (ϖ : K)) (A.valuation.ne_zero_iff.mpr hϖ0)
  have hgϖ_lt : gϖ < 1 := Units.val_lt_val.mp (by simpa [gϖ] using hϖ_lt)
  obtain ⟨gu, hgϖ_lt_gu, hgu_lt1⟩ := hnd.exists_between hgϖ_lt
  obtain ⟨gv, hgv_pow⟩ := hpdiv gu
  obtain ⟨t, ht⟩ := A.valuation_surjective (gv : A.ValueGroup)
  have ht0 : t ≠ 0 := by intro h0; rw [h0, map_zero] at ht; exact gv.ne_zero ht.symm
  have htp_val : A.valuation (t ^ p) = (gu : A.ValueGroup) := by
    rw [map_pow, ht, ← Units.val_pow_eq_pow_val, hgv_pow]
  have hϖ'_lt : A.valuation ((ϖ : K) / t ^ p) < 1 := by
    rw [map_div₀, htp_val]
    exact (div_lt_one₀ (zero_lt_iff.mpr gu.ne_zero)).mpr (Units.val_lt_val.mpr hgϖ_lt_gu)
  let ϖ' : A := ⟨(ϖ : K) / t ^ p, (A.valuation_le_one_iff _).mp hϖ'_lt.le⟩
  have hϖ'0 : (ϖ' : K) ≠ 0 := div_ne_zero hϖ0 (pow_ne_zero p ht0)
  have hϖ'p : ϖ' ∣ (p : A) := by
    have hϖ_dvd_ϖ' : ϖ' ∣ ϖ := by
      have htp_mem : t ^ p ∈ A :=
        (A.valuation_le_one_iff _).mp (htp_val ▸ Units.val_le_val.mpr hgu_lt1.le)
      refine ⟨⟨t ^ p, htp_mem⟩, Subtype.ext ?_⟩
      change (ϖ : K) = ((ϖ : K) / t ^ p) * t ^ p
      rw [div_mul_cancel₀ _ (pow_ne_zero p ht0)]
    exact dvd_trans hϖ_dvd_ϖ' hϖp
  let ϖB : B := algebraMap A B ϖ'
  have hϖB0 : (ϖB : L) ≠ 0 := by
    rw [coe_algebraMap_of_hasExtension]; exact (_root_.map_ne_zero (algebraMap K L)).mpr hϖ'0
  have hϖBm : ϖB ∈ maximalIdeal B := by
    apply (B.valuation_lt_one_iff ϖB).mpr
    rw [coe_algebraMap_of_hasExtension, ← ValueGroup.map_valuation A B,
      ← map_one (ValueGroup.map A B)]
    exact ValueGroup.map_strictMono A B hϖ'_lt
  have hϖBp : ϖB ∣ (p : B) := by
    obtain ⟨q, hq⟩ := hϖ'p
    refine ⟨algebraMap A B q, ?_⟩
    have := congrArg (algebraMap A B) hq
    simpa [map_natCast, map_mul] using this
  have hsurj_powQ : Function.Surjective (fun q : Q ↦ q ^ p) := by
    refine Finite.surjective_of_injective fun q₁ q₂ hq ↦ ?_
    have hcop' : Nat.Coprime p (Fintype.card Q) := by rwa [hcardQ, ← he_eq]
    have h1 : (q₁ * q₂⁻¹) ^ p = 1 := by rw [mul_pow, inv_pow, hq, mul_inv_cancel]
    have h2 : (q₁ * q₂⁻¹) ^ Fintype.card Q = 1 := pow_card_eq_one
    have hord_dvd1 : orderOf (q₁ * q₂⁻¹) ∣ p := orderOf_dvd_of_pow_eq_one h1
    have hord_dvd2 : orderOf (q₁ * q₂⁻¹) ∣ Fintype.card Q := orderOf_dvd_of_pow_eq_one h2
    have hord1 : orderOf (q₁ * q₂⁻¹) = 1 :=
      Nat.eq_one_of_dvd_coprimes hcop' hord_dvd1 hord_dvd2
    exact eq_of_mul_inv_eq_one (orderOf_eq_one_iff.mp hord1)
  have hBRank : B.HasRankOne := hasRankOne_algebraicExtension A hRank
  obtain ⟨hR⟩ := (hasRankOne_iff).mp hBRank
  obtain ⟨hRA0⟩ := (hasRankOne_iff).mp hRank
  let fB : L → ℝ≥0 := fun x ↦ Valuation.RankOne.hom B.valuation (B.valuation.restrict x)
  have hfB_strict : ∀ x y : L, fB x < fB y ↔ B.valuation x < B.valuation y := fun x y ↦ by
    dsimp only [fB]
    rw [(Valuation.RankOne.strictMono B.valuation).lt_iff_lt,
      ← (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
        (f := (B.valuation : L →*₀ B.ValueGroup))).lt_iff_lt,
      Valuation.embedding_restrict, Valuation.embedding_restrict]
  have hfB_pos : ∀ x : L, x ≠ 0 → 0 < fB x := fun x hx ↦ by
    have : fB 0 < fB x := (hfB_strict 0 x).mpr (by
      rw [map_zero]; exact zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr hx))
    simpa [fB] using this
  have hdens : ∀ g₁ g₂ : B.ValueGroupˣ, g₁ < g₂ →
      ∃ c : K, c ≠ 0 ∧ (g₁ : B.ValueGroup) < B.valuation (algebraMap K L c) ∧
        B.valuation (algebraMap K L c) < (g₂ : B.ValueGroup) := fun g₁ g₂ hlt ↦ by
    let embA := MonoidWithZeroHom.ValueGroup₀.embedding (f := (A.valuation : K →*₀ A.ValueGroup))
    let embB := MonoidWithZeroHom.ValueGroup₀.embedding (f := (B.valuation : L →*₀ B.ValueGroup))
    let liftK : A.valuation.ValueGroup₀ → K := fun v ↦ (A.valuation_surjective (embA v)).choose
    have hliftK : ∀ v, A.valuation (liftK v) = embA v := fun v ↦
      (A.valuation_surjective (embA v)).choose_spec
    let mapVG : A.valuation.ValueGroup₀ →*₀ B.valuation.ValueGroup₀ :=
      { toFun := fun v ↦ B.valuation.restrict (algebraMap K L (liftK v))
        map_zero' := by
          have h0 : liftK 0 = 0 := A.valuation.zero_iff.mp (by rw [hliftK 0, map_zero])
          rw [h0, map_zero, map_zero]
        map_one' := by
          apply (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
            (f := (B.valuation : L →*₀ B.ValueGroup))).injective
          change embB (B.valuation.restrict (algebraMap K L (liftK 1))) = embB 1
          rw [Valuation.embedding_restrict, ← ValueGroup.map_valuation A B, hliftK 1,
            map_one, map_one, map_one]
        map_mul' := fun x y ↦ by
          apply (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
            (f := (B.valuation : L →*₀ B.ValueGroup))).injective
          change embB (B.valuation.restrict (algebraMap K L (liftK (x * y)))) =
            embB (B.valuation.restrict (algebraMap K L (liftK x)) *
              B.valuation.restrict (algebraMap K L (liftK y)))
          rw [map_mul, Valuation.embedding_restrict, Valuation.embedding_restrict,
            Valuation.embedding_restrict, ← ValueGroup.map_valuation A B,
            ← ValueGroup.map_valuation A B, ← ValueGroup.map_valuation A B,
            hliftK (x * y), hliftK x, hliftK y, map_mul, map_mul] }
    let homA : A.valuation.ValueGroup₀ →*₀ ℝ≥0 := (Valuation.RankOne.hom B.valuation).comp mapVG
    have hhomA_strict : StrictMono homA := fun x y hxy ↦ by
      refine (Valuation.RankOne.strictMono B.valuation) ?_
      rw [← (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
        (f := (B.valuation : L →*₀ B.ValueGroup))).lt_iff_lt]
      change embB (B.valuation.restrict (algebraMap K L (liftK x))) <
        embB (B.valuation.restrict (algebraMap K L (liftK y)))
      rw [Valuation.embedding_restrict, Valuation.embedding_restrict,
        ← ValueGroup.map_valuation A B, ← ValueGroup.map_valuation A B, hliftK x, hliftK y]
      exact ValueGroup.map_strictMono A B
        (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
          (f := (A.valuation : K →*₀ A.ValueGroup)) hxy)
    let hRA : Valuation.RankOne A.valuation :=
      { hom' := homA
        strictMono' := hhomA_strict
        exists_val_nontrivial := hRA0.exists_val_nontrivial }
    obtain ⟨x₁, hx₁⟩ := B.valuation_surjective (g₁ : B.ValueGroup)
    obtain ⟨x₂, hx₂⟩ := B.valuation_surjective (g₂ : B.ValueGroup)
    have hx₁0 : x₁ ≠ 0 := by intro h0; rw [h0, map_zero] at hx₁; exact g₁.ne_zero hx₁.symm
    have h12 : fB x₁ < fB x₂ :=
      (hfB_strict x₁ x₂).mpr (hx₁.symm ▸ hx₂.symm ▸ Units.val_lt_val.mpr hlt)
    obtain ⟨c, hc0, hlc, hcu⟩ :=
      @IsNonDiscrete.exists_rankOne_hom_between K _ A hRA hnd (fB x₁) (fB x₂) (hfB_pos x₁ hx₁0) h12
    have hhom_eq : @Valuation.RankOne.hom K _ _ _ A.valuation hRA (A.valuation.restrict c) =
        fB (algebraMap K L c) := by
      have h1 : @Valuation.RankOne.hom K _ _ _ A.valuation hRA (A.valuation.restrict c) =
          Valuation.RankOne.hom B.valuation (mapVG (A.valuation.restrict c)) := rfl
      rw [h1]
      dsimp only [fB]
      congr 1
      apply (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
        (f := (B.valuation : L →*₀ B.ValueGroup))).injective
      change embB (B.valuation.restrict (algebraMap K L (liftK (A.valuation.restrict c)))) =
        embB (B.valuation.restrict (algebraMap K L c))
      rw [Valuation.embedding_restrict, Valuation.embedding_restrict,
        ← ValueGroup.map_valuation A B,
        ← ValueGroup.map_valuation A B, hliftK, Valuation.embedding_restrict]
    rw [hhom_eq] at hlc hcu
    refine ⟨c, hc0, ?_, ?_⟩
    · rw [← hx₁]; exact (hfB_strict _ _).mp hlc
    · rw [← hx₂]; exact (hfB_strict _ _).mp hcu
  have hex_tau : ∀ q : Q, ∃ (τ : B) (hτ0 : (τ : L) ≠ 0),
      QuotientGroup.mk (s := H)
        (Units.mk0 (B.valuation ((τ : L) ^ p))
          (B.valuation.ne_zero_iff.mpr (pow_ne_zero p hτ0))) = q ∧
      B.valuation (algebraMap K L (t ^ p)) < B.valuation ((τ : L) ^ p) ∧
      B.valuation ((τ : L) ^ p) < 1 := fun q ↦ by
    obtain ⟨q₀, rfl⟩ := hsurj_powQ q
    obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q₀
    obtain ⟨x₀, hx₀⟩ := B.valuation_surjective (g₀ : B.ValueGroup)
    have hx₀0 : x₀ ≠ 0 := by intro h0; rw [h0, map_zero] at hx₀; exact g₀.ne_zero hx₀.symm
    let g_tp : B.ValueGroupˣ := mapValueGroupUnits hAB gu
    have hgtp_lt1 : g_tp < 1 := by
      change mapValueGroupUnits hAB gu < 1
      rw [← map_one (mapValueGroupUnits hAB)]
      exact (mapValueGroupUnits_strictMono hAB) hgu_lt1
    have h1 : g_tp * (g₀ ^ p)⁻¹ < (g₀ ^ p)⁻¹ := by
      simpa using mul_lt_mul_left hgtp_lt1 (g₀ ^ p)⁻¹
    obtain ⟨c, hc0, hlc, hcu⟩ := hdens _ _ h1
    let gc : A.ValueGroupˣ := Units.mk0 (A.valuation c) (A.valuation.ne_zero_iff.mpr hc0)
    obtain ⟨ga, hga_pow⟩ := hpdiv gc
    obtain ⟨a, ha⟩ := A.valuation_surjective (ga : A.ValueGroup)
    have ha0 : a ≠ 0 := by intro h0; rw [h0, map_zero] at ha; exact ga.ne_zero ha.symm
    have hap_val : B.valuation (algebraMap K L (a ^ p)) = B.valuation (algebraMap K L c) := by
      rw [← ValueGroup.map_valuation A B, ← ValueGroup.map_valuation A B, map_pow, ha,
        ← Units.val_pow_eq_pow_val, hga_pow]
      rfl
    let τL : L := algebraMap K L a * x₀
    have hτL0 : τL ≠ 0 := mul_ne_zero ((_root_.map_ne_zero (algebraMap K L)).mpr ha0) hx₀0
    have hτp_lt1 : B.valuation (τL ^ p) < 1 := by
      dsimp only [τL]
      rw [mul_pow, map_mul, ← map_pow, hap_val, map_pow B.valuation x₀ p, hx₀]
      have hpos : (0 : B.ValueGroup) < ((g₀ ^ p : B.ValueGroupˣ) : B.ValueGroup) :=
        zero_lt_iff.mpr (g₀ ^ p).ne_zero
      calc B.valuation (algebraMap K L c) * (g₀ : B.ValueGroup) ^ p
          < ((g₀ ^ p)⁻¹ : B.ValueGroupˣ) * ((g₀ ^ p : B.ValueGroupˣ) : B.ValueGroup) := by
            rw [Units.val_pow_eq_pow_val]
            exact mul_lt_mul_of_pos_right hcu hpos
        _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hτ_lt1 : B.valuation τL < 1 := by
      by_contra hge; push Not at hge
      exact not_lt_of_ge (by simpa using pow_le_pow_left₀ zero_le hge p)
        (by simpa [map_pow] using hτp_lt1)
    have hτp_gt : B.valuation (algebraMap K L (t ^ p)) < B.valuation (τL ^ p) := by
      dsimp only [τL]
      rw [mul_pow, map_mul, ← map_pow, hap_val, map_pow B.valuation x₀ p, hx₀]
      have hpos : (0 : B.ValueGroup) < ((g₀ ^ p : B.ValueGroupˣ) : B.ValueGroup) :=
        zero_lt_iff.mpr (g₀ ^ p).ne_zero
      have hgu_mk : gu = Units.mk0 (A.valuation (t ^ p))
          (A.valuation.ne_zero_iff.mpr (pow_ne_zero p ht0)) := Units.ext htp_val.symm
      have hg_tp_val : ((g_tp : B.ValueGroupˣ) : B.ValueGroup) =
          B.valuation (algebraMap K L (t ^ p)) := by
        dsimp only [g_tp]
        rw [hgu_mk, coe_mapValueGroupUnits_mk0 hAB]
      calc B.valuation (algebraMap K L (t ^ p))
          = (g_tp : B.ValueGroup) * ((g₀ ^ p)⁻¹ * (g₀ ^ p) : B.ValueGroupˣ) := by
            rw [inv_mul_cancel, Units.val_one, mul_one, hg_tp_val]
        _ = ((g_tp * (g₀ ^ p)⁻¹ : B.ValueGroupˣ) : B.ValueGroup) *
              ((g₀ ^ p : B.ValueGroupˣ) : B.ValueGroup) := by
            rw [Units.val_mul, Units.val_mul, mul_assoc]
        _ < B.valuation (algebraMap K L c) * ((g₀ ^ p : B.ValueGroupˣ) : B.ValueGroup) :=
            mul_lt_mul_of_pos_right hlc hpos
        _ = B.valuation (algebraMap K L c) * (g₀ : B.ValueGroup) ^ p := by
            rw [Units.val_pow_eq_pow_val]
    refine ⟨⟨τL, (B.valuation_le_one_iff _).mp hτ_lt1.le⟩, hτL0, ?_, hτp_gt, hτp_lt1⟩
    dsimp only
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq]
    rw [mem_range_mapValueGroupUnits_iff hAB]
    refine ⟨(a ^ p)⁻¹, inv_ne_zero (pow_ne_zero p ha0), ?_⟩
    rw [map_inv₀, map_inv₀, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, mul_pow,
      map_mul, ← map_pow, map_pow B.valuation x₀ p, hx₀, ← Units.val_pow_eq_pow_val, mul_inv,
      mul_assoc, inv_mul_cancel₀ (g₀ ^ p).ne_zero, mul_one]
  choose τ hτ0 hτ_coset hτ_gt hτ_lt using hex_tau
  have hτp_li : LinearIndependent K (fun q : Q ↦ (τ q : L) ^ p) := by
    have hli := linearIndependent_mul_of_quotient_of_residue hAB
      (x := fun q : Q ↦ (τ q : L) ^ p) (hx0 := fun q ↦ pow_ne_zero p (hτ0 q))
      (hx_inj := fun q₁ q₂ h ↦ by
        have h1 : QuotientGroup.mk (s := H)
            (Units.mk0 (B.valuation ((τ q₁ : L) ^ p))
              (B.valuation.ne_zero_iff.mpr (pow_ne_zero p (hτ0 q₁)))) =
            QuotientGroup.mk (s := H)
              (Units.mk0 (B.valuation ((τ q₂ : L) ^ p))
                (B.valuation.ne_zero_iff.mpr (pow_ne_zero p (hτ0 q₂)))) := h
        rwa [hτ_coset q₁, hτ_coset q₂] at h1)
      (y := fun _ : Unit ↦ (1 : B))
      (hy := (@linearIndependent_unique_iff Unit (ResidueField A) (ResidueField B) _ _ _
        (residueFieldMap hAB).toAlgebra.toModule _ _).mpr (by simp))
    have hcomp := hli.comp (fun q : Q ↦ (q, ())) (fun _ _ h ↦ (Prod.mk.inj h).1)
    simpa [Function.comp_def] using hcomp
  let bL : Module.Basis Q K L := basisOfLinearIndependentOfCardEqFinrank hτp_li hcardQ
  refine ⟨ϖB, hϖB0, hϖBm, hϖBp, fun z ↦ ?_⟩
  let c : Q → K := fun q ↦ bL.repr (z : L) q
  have hz_sum : (z : L) = ∑ q : Q, algebraMap K L (c q) * (τ q : L) ^ p := by
    conv_lhs => rw [← bL.sum_repr (z : L)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [bL, c, Algebra.smul_def]
  have hterm_le : ∀ q : Q, B.valuation (algebraMap K L (c q) * (τ q : L) ^ p) ≤ 1 := fun q ↦ by
    classical
    by_cases hcq : c q = 0
    · simp [hcq]
    · have hsupp_ne : (Finset.univ.filter fun q' : Q ↦ c q' ≠ 0).Nonempty :=
        ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hcq⟩⟩
      obtain ⟨q₀, hq₀_mem, hq₀_max⟩ := (Finset.univ.filter fun q' : Q ↦ c q' ≠ 0).exists_max_image
        (fun q' ↦ B.valuation (algebraMap K L (c q') * (τ q' : L) ^ p)) hsupp_ne
      have hcq₀ : c q₀ ≠ 0 := (Finset.mem_filter.mp hq₀_mem).2
      have hne_val : ∀ q' ∈ Finset.univ.filter (fun q' : Q ↦ c q' ≠ 0), q' ≠ q₀ →
          B.valuation (algebraMap K L (c q') * (τ q' : L) ^ p) <
            B.valuation (algebraMap K L (c q₀) * (τ q₀ : L) ^ p) := fun q' hq' hne ↦ by
        refine lt_of_le_of_ne (hq₀_max q' hq') fun heq ↦ hne ?_
        have hcq' : c q' ≠ 0 := (Finset.mem_filter.mp hq').2
        have hq'_eq : QuotientGroup.mk (s := H)
            (Units.mk0 (B.valuation ((τ q' : L) ^ p))
              (B.valuation.ne_zero_iff.mpr (pow_ne_zero p (hτ0 q')))) =
            QuotientGroup.mk (s := H)
              (Units.mk0 (B.valuation ((τ q₀ : L) ^ p))
                (B.valuation.ne_zero_iff.mpr (pow_ne_zero p (hτ0 q₀)))) := by
          rw [QuotientGroup.eq, mem_range_mapValueGroupUnits_iff hAB]
          refine ⟨c q' / c q₀, div_ne_zero hcq' hcq₀, ?_⟩
          rw [map_div₀, map_div₀, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
            Units.val_mk0]
          rw [map_mul, map_mul] at heq
          have h1 : B.valuation (algebraMap K L (c q₀)) ≠ 0 :=
            B.valuation.ne_zero_iff.mpr ((_root_.map_ne_zero (algebraMap K L)).mpr hcq₀)
          have h2 : B.valuation ((τ q' : L) ^ p) ≠ 0 :=
            B.valuation.ne_zero_iff.mpr (pow_ne_zero p (hτ0 q'))
          rw [div_eq_iff h1, mul_assoc, eq_inv_mul_iff_mul_eq₀ h2,
            mul_comm (B.valuation ((τ q' : L) ^ p)), heq, mul_comm]
        rw [hτ_coset q', hτ_coset q₀] at hq'_eq
        exact hq'_eq
      have hz_eq_max : B.valuation (z : L) =
          B.valuation (algebraMap K L (c q₀) * (τ q₀ : L) ^ p) := by
        have hsum_filt : (z : L) =
            algebraMap K L (c q₀) * (τ q₀ : L) ^ p +
              ∑ q' ∈ (Finset.univ.filter fun q' : Q ↦ c q' ≠ 0).erase q₀,
                algebraMap K L (c q') * (τ q' : L) ^ p := by
          rw [hz_sum, ← Finset.sum_filter_of_ne (p := fun q' : Q ↦ c q' ≠ 0)
            (fun q' _ h h0 ↦ h (by simp [h0]))]
          exact (Finset.add_sum_erase _ _ hq₀_mem).symm
        rw [hsum_filt]
        have hrest_lt : B.valuation (∑ q' ∈ (Finset.univ.filter fun q' : Q ↦ c q' ≠ 0).erase q₀,
              algebraMap K L (c q') * (τ q' : L) ^ p) <
            B.valuation (algebraMap K L (c q₀) * (τ q₀ : L) ^ p) := by
          have hpos : 0 < B.valuation (algebraMap K L (c q₀) * (τ q₀ : L) ^ p) :=
            zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr (mul_ne_zero
              ((_root_.map_ne_zero (algebraMap K L)).mpr hcq₀) (pow_ne_zero p (hτ0 q₀))))
          have hterm_lt : ∀ q' ∈ (Finset.univ.filter fun q' : Q ↦ c q' ≠ 0).erase q₀,
              B.valuation (algebraMap K L (c q') * (τ q' : L) ^ p) <
                B.valuation (algebraMap K L (c q₀) * (τ q₀ : L) ^ p) := fun q' hq' ↦
            hne_val q' (Finset.mem_of_mem_erase hq') (Finset.ne_of_mem_erase hq')
          generalize (Finset.univ.filter fun q' : Q ↦ c q' ≠ 0).erase q₀ = s at hterm_lt ⊢
          induction s using Finset.induction_on with
          | empty => simpa using hpos
          | insert a s ha ih =>
            rw [Finset.sum_insert ha]
            exact lt_of_le_of_lt (B.valuation.map_add _ _)
              (max_lt (hterm_lt a (Finset.mem_insert_self a s))
                (ih fun q' hq' ↦ hterm_lt q' (Finset.mem_insert_of_mem hq')))
        exact B.valuation.map_add_eq_of_lt_left hrest_lt
      calc B.valuation (algebraMap K L (c q) * (τ q : L) ^ p)
          ≤ B.valuation (algebraMap K L (c q₀) * (τ q₀ : L) ^ p) :=
            hq₀_max q (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hcq⟩)
        _ = B.valuation (z : L) := hz_eq_max.symm
        _ ≤ 1 := (B.valuation_le_one_iff _).mpr z.2
  have ha_mem : ∀ q : Q, t ^ p * c q ∈ A := fun q ↦ by
    rw [← A.valuation_le_one_iff]
    have hBle : B.valuation (algebraMap K L (t ^ p * c q)) ≤ 1 := by
      rw [map_mul, map_mul]
      calc B.valuation (algebraMap K L (t ^ p)) * B.valuation (algebraMap K L (c q))
          ≤ B.valuation ((τ q : L) ^ p) * B.valuation (algebraMap K L (c q)) :=
            mul_le_mul' (hτ_gt q).le le_rfl
        _ = B.valuation (algebraMap K L (c q) * (τ q : L) ^ p) := by rw [map_mul, mul_comm]
        _ ≤ 1 := hterm_le q
    exact (ValueGroup.map_strictMono A B).le_iff_le.mp
      (by rw [ValueGroup.map_valuation, map_one]; exact hBle)
  choose b hb using fun q : Q ↦ hSemi ⟨t ^ p * c q, ha_mem q⟩
  have hdiff_val : ∀ q : Q, B.valuation (algebraMap K L (c q - ((b q : K) / t) ^ p)) ≤
      B.valuation (ϖB : L) := fun q ↦ by
    obtain ⟨w, hw⟩ := hb q
    have hwK : t ^ p * c q - (b q : K) ^ p = (ϖ : K) * (w : K) := congrArg Subtype.val hw
    have heq : c q - ((b q : K) / t) ^ p = ((ϖ : K) / t ^ p) * (w : K) := by
      rw [div_pow]; field_simp [ht0]; linear_combination hwK
    rw [heq, map_mul, map_mul]
    have hw_le : B.valuation (algebraMap K L (w : K)) ≤ 1 := by
      rw [B.valuation_le_one_iff, ← mem_comap (f := algebraMap K L), hAB]; exact w.2
    have hϖB_val : B.valuation (algebraMap K L ((ϖ : K) / t ^ p)) = B.valuation (ϖB : L) := by
      rw [coe_algebraMap_of_hasExtension]
    rw [hϖB_val]
    simpa using mul_le_mul' (le_refl (B.valuation (ϖB : L))) hw_le
  have hx_mem : ∀ q : Q, algebraMap K L ((b q : K) / t) * (τ q : L) ∈ B := fun q ↦ by
    rw [← B.valuation_le_one_iff]
    by_contra hgt; push Not at hgt
    have hpow_gt : 1 < B.valuation ((algebraMap K L ((b q : K) / t) * (τ q : L)) ^ p) := by
      rw [map_pow]; exact one_lt_pow₀ hgt hp.ne_zero
    have hpow_le : B.valuation ((algebraMap K L ((b q : K) / t) * (τ q : L)) ^ p) ≤ 1 := by
      rw [mul_pow, ← map_pow]
      have hsplit : algebraMap K L (((b q : K) / t) ^ p) * (τ q : L) ^ p =
          algebraMap K L (c q) * (τ q : L) ^ p -
            algebraMap K L (c q - ((b q : K) / t) ^ p) * (τ q : L) ^ p := by
        rw [map_sub]; ring
      rw [hsplit]
      refine le_trans (B.valuation.map_sub _ _) (max_le (hterm_le q) ?_)
      rw [map_mul]
      have hϖB_le : B.valuation (ϖB : L) ≤ 1 := (B.valuation_le_one_iff _).mpr ϖB.2
      calc B.valuation (algebraMap K L (c q - ((b q : K) / t) ^ p)) * B.valuation ((τ q : L) ^ p)
          ≤ B.valuation (ϖB : L) * 1 := mul_le_mul' (hdiff_val q) (hτ_lt q).le
        _ ≤ 1 := by simp [hϖB_le]
    exact not_lt_of_ge hpow_le hpow_gt
  let xB : Q → B := fun q ↦ ⟨algebraMap K L ((b q : K) / t) * (τ q : L), hx_mem q⟩
  let r : B := ∑ q : Q, xB q
  refine ⟨r, ?_⟩
  have hpow_dvd : (p : B) ∣ r ^ p - ∑ q : Q, (xB q) ^ p :=
    prime_dvd_sum_pow_sub hp Finset.univ xB
  have hdiff_dvd : ϖB ∣ z - ∑ q : Q, (xB q) ^ p := by
    have hval_le : B.valuation ((z - ∑ q : Q, (xB q) ^ p : B) : L) ≤ B.valuation (ϖB : L) := by
      have heq : ((z - ∑ q : Q, (xB q) ^ p : B) : L) =
          ∑ q : Q, algebraMap K L (c q - ((b q : K) / t) ^ p) * (τ q : L) ^ p := by
        rw [AddSubgroupClass.coe_sub,
          show ((∑ q : Q, (xB q) ^ p : B) : L) = ∑ q : Q, (((xB q) ^ p : B) : L) from
            map_sum B.subtype _ _,
          hz_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        change algebraMap K L (c q) * (τ q : L) ^ p -
            (algebraMap K L ((b q : K) / t) * (τ q : L)) ^ p = _
        rw [mul_pow, ← map_pow, map_sub]; ring
      rw [heq]
      refine B.valuation.map_sum_le fun q _ ↦ ?_
      rw [map_mul]
      calc B.valuation (algebraMap K L (c q - ((b q : K) / t) ^ p)) * B.valuation ((τ q : L) ^ p)
          ≤ B.valuation (ϖB : L) * 1 := mul_le_mul' (hdiff_val q) (hτ_lt q).le
        _ = B.valuation (ϖB : L) := mul_one _
    have hdiv_le : B.valuation (((z - ∑ q : Q, (xB q) ^ p : B) : L) / (ϖB : L)) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one₀ (zero_lt_iff.mpr (B.valuation.ne_zero_iff.mpr hϖB0))).mpr hval_le
    refine ⟨⟨((z - ∑ q : Q, (xB q) ^ p : B) : L) / (ϖB : L),
      (B.valuation_le_one_iff _).mp hdiv_le⟩, Subtype.ext ?_⟩
    change ((z - ∑ q : Q, (xB q) ^ p : B) : L) =
      (ϖB : L) * (((z - ∑ q : Q, (xB q) ^ p : B) : L) / (ϖB : L))
    rw [mul_div_cancel₀ _ hϖB0]
  have hsplit : z - r ^ p =
      (z - ∑ q : Q, (xB q) ^ p) - (r ^ p - ∑ q : Q, (xB q) ^ p) := by ring
  rw [hsplit]
  exact dvd_sub hdiff_dvd (dvd_trans hϖBp hpow_dvd)

/-- Semi-perfectness of `A / (ϖ)` (with `ϖ ∣ p`) lifts across any finite extension `L / K` of
degree coprime to `p` over a rank-one non-discrete Henselian valued field of mixed characteristic
`(0, p)`. -/
theorem semiperfect_lift_coprime {K L : Type u} [_root_.Field K] [_root_.Field L]
    [Algebra K L] [FiniteDimensional K L] (A : ValuationSubring K) [HenselianLocalRing A]
    {p : ℕ} [Fact p.Prime] [CharZero K] [CharP (ResidueField A) p]
    (hRank : A.HasRankOne) (hpdiv : A.IsPDivisibleValueGroup p)
    (hcop : Nat.Coprime (Module.finrank K L) p)
    (ϖ : A) (hϖ0 : (ϖ : K) ≠ 0) (hϖm : ϖ ∈ maximalIdeal A) (hϖp : ϖ ∣ (p : A))
    (hSemi : ∀ a : A, ∃ b : A, ϖ ∣ a - b ^ p) :
    let B := A.algebraicExtension L
    ∃ ϖB : B, (ϖB : L) ≠ 0 ∧ ϖB ∈ maximalIdeal B ∧ ϖB ∣ (p : B) ∧
      ∀ z : B, ∃ r : B, ϖB ∣ z - r ^ p := by
  intro B
  have hp : p.Prime := Fact.out
  let hAB := A.comap_algebraicExtension (L := L)
  have _ : PerfectField (ResidueField A) :=
    perfectField_residueField_of_semiperfect A ϖ hϖm hSemi
  have halg_eq : (inferInstance : Algebra (ResidueField A) (ResidueField B)) =
      (residueFieldMap hAB).toAlgebra := by
    refine Algebra.algebra_ext _ _ fun r ↦ ?_
    obtain ⟨a, rfl⟩ := residue_surjective r
    change algebraMap (ResidueField A) (ResidueField B) (residue A a) =
      residueFieldMap hAB (residue A a)
    rw [ResidueField.algebraMap_residue, residueFieldMap_residue hAB a]
    exact congrArg (residue B) (Subtype.ext (coe_algebraMap_of_hasExtension a))
  have _ : FiniteDimensional (ResidueField A) (ResidueField B) :=
    A.finiteDimensional_residueField B
  have _ : Algebra.IsSeparable (ResidueField A) (ResidueField B) := inferInstance
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element (ResidueField A) (ResidueField B)
  have hβ_sep : @IsSeparable (ResidueField A) (ResidueField B) _ _
      (residueFieldMap hAB).toAlgebra β := by
    rw [← halg_eq]; exact Algebra.IsSeparable.isSeparable _ β
  obtain ⟨θ, f, -, -, -, -, -, -, hunr_E, hdegE⟩ :=
    exists_hensel_lift_of_isSeparable_residue hAB β hβ_sep
  let E : IntermediateField K L := IntermediateField.adjoin K {(θ : L)}
  have _ : FiniteDimensional K E := Module.Finite.of_injective
    (IsScalarTower.toAlgHom K E L).toLinearMap (algebraMap E L).injective
  have _ : FiniteDimensional E L := Module.Finite.right K E L
  let AE := A.algebraicExtension E
  have hAE_eq : AE = B.comap (algebraMap E L) := by
    symm
    apply (A.eq_algebraicExtension_iff).mpr
    ext k; rw [mem_comap, mem_comap]
    change algebraMap K L k ∈ B ↔ k ∈ A
    exact SetLike.ext_iff.mp hAB k
  have hunr_AE : IsUnramifiedValExt (A.comap_algebraicExtension (L := E)) := by
    convert hunr_E
  obtain ⟨hϖE0, hϖEm, hϖEp, hSemiE⟩ :=
    semiperfect_lift_unramified A hunr_AE ϖ hϖ0 hϖm hϖp hSemi
  have hEL_B : AE.algebraicExtension L = B := algebraicExtension_algebraicExtension A
  have hAE_Rank : AE.HasRankOne := hasRankOne_algebraicExtension A hRank
  have hAE_pdiv : AE.IsPDivisibleValueGroup p :=
    isPDivisibleValueGroup_algebraicExtension A hp.ne_zero hpdiv
  have hAE_nd : AE.IsNonDiscrete := by
    have hAE_ne : AE ≠ ⊤ := ((hasRankOne_iff_ne_top_and_mulArchimedean AE).mp hAE_Rank).1
    refine ⟨hAE_ne, fun g hg ↦ ?_⟩
    obtain ⟨h, hh⟩ := hAE_pdiv g
    have hh1 : 1 < h := by
      by_contra hle; push Not at hle
      exact not_lt_of_ge (by simpa [hh] using pow_le_pow_left' hle p) hg
    exact ⟨h, hh1, by rw [← hh]; calc h = h ^ 1 := (pow_one h).symm
      _ < h ^ p := pow_lt_pow_right' hh1 hp.one_lt⟩
  have hcop_EL : Nat.Coprime (Module.finrank E L) p := by
    have hmul := Module.finrank_mul_finrank K E L
    exact Nat.Coprime.coprime_dvd_left ⟨Module.finrank K E, by rw [mul_comm]; exact hmul.symm⟩ hcop
  have hdef_EL : henselianDefect (AE.comap_algebraicExtension (L := L)) = 1 := by
    have _ : CharP (ResidueField AE) p :=
      (RingHom.charP_iff_charP (residueFieldMap (A.comap_algebraicExtension (L := E))) p).mp
        inferInstance
    exact henselianDefect_eq_one_of_not_dvd_finrank AE p
      (hp.coprime_iff_not_dvd.mp hcop_EL.symm)
  have hf_E_eq : inertiaDegree (A.comap_algebraicExtension (L := E)) = inertiaDegree hAB := by
    rw [← hunr_AE.finrank_eq_inertiaDegree]
    have hdegE' : Module.finrank K E = (minpoly (ResidueField A) β).natDegree := by
      rw [hdegE, ← halg_eq]
    have hfinE : Module.finrank K E = Module.finrank (ResidueField A) (ResidueField B) := by
      rw [hdegE', ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral β), hβ,
        IntermediateField.finrank_top']
    rw [hfinE, inertiaDegree_def hAB, ← halg_eq]
  have hf_EL : inertiaDegree (AE.comap_algebraicExtension (L := L)) = 1 := by
    have hBC : B.comap (algebraMap E L) = AE := hAE_eq.symm
    have htow := inertiaDegree_tower (A.comap_algebraicExtension (L := E)) hBC hAB
    rw [hf_E_eq] at htow
    have hpos := inertiaDegree_pos hAB
    have h1 : inertiaDegree hBC = 1 :=
      Nat.eq_of_mul_eq_mul_left hpos (by rw [mul_one, ← htow])
    have h2 : ∀ {B₁ B₂ : ValuationSubring L}, B₁ = B₂ →
        ∀ (h₁ : B₁.comap (algebraMap E L) = AE) (h₂ : B₂.comap (algebraMap E L) = AE),
        inertiaDegree h₁ = inertiaDegree h₂ := fun h _ _ ↦ by subst h; rfl
    exact (h2 hEL_B (AE.comap_algebraicExtension (L := L)) hBC).trans h1
  have he_EL : extRamificationIndex (AE.comap_algebraicExtension (L := L)) =
      Module.finrank E L := by
    have hmul := finrank_eq_henselianDefect_mul (AE.comap_algebraicExtension (L := L))
    rw [hdef_EL, hf_EL, one_mul, mul_one] at hmul
    exact hmul.symm
  obtain ⟨ϖB', hϖB'0, hϖB'm, hϖB'p, hSemiB'⟩ := semiperfect_lift_totallyRamified AE hAE_Rank
    hAE_nd hAE_pdiv he_EL (he_EL.symm ▸ hcop_EL.symm) (algebraMap A AE ϖ) hϖE0 hϖEm hϖEp hSemiE
  let eB : AE.algebraicExtension L ≃+* B :=
    RingEquiv.subringCongr (congrArg ValuationSubring.toSubring hEL_B)
  have heB_coe : ∀ x : AE.algebraicExtension L, ((eB x : B) : L) = (x : L) := fun _ ↦ rfl
  refine ⟨eB ϖB', heB_coe ϖB' ▸ hϖB'0, ?_, ?_, fun z ↦ ?_⟩
  · rw [mem_maximalIdeal, _root_.mem_nonunits_iff]
    intro hu
    have hu' : IsUnit ϖB' := by
      rw [← eB.symm_apply_apply ϖB']
      exact hu.map eB.symm.toRingHom
    exact (mem_maximalIdeal ϖB').mp hϖB'm hu'
  · obtain ⟨q, hq⟩ := hϖB'p
    refine ⟨eB q, ?_⟩
    have := congrArg eB hq
    simpa [map_natCast, map_mul] using this
  · obtain ⟨r, q, hq⟩ := hSemiB' (eB.symm z)
    refine ⟨eB r, eB q, ?_⟩
    have := congrArg eB hq
    simpa [map_sub, map_pow, map_mul] using this

end SemiperfectLifting

end PaperLib.ValuationSubring
