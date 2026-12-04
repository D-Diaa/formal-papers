module

public import PaperLib.Algebra.KTheory.DedekindTameKernel.PrimeTameSymbol
public import PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection.OddPrimeFiniteness
public import PaperLib.NumberTheory.Iwasawa.TameKernelFinite.FinitenessSynthesis
public import PaperLib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

/-!
# Two-Dimensional Thue Approximation and Bass–Tate Finite Generation of the Tame Kernel
Following H. Bass and J. Tate (*Lecture Notes in Math.* **342**, Springer, 1973, Ch. II, §§1–2,
Theorem 2.1) and J. Milnor (*Introduction to Algebraic K-Theory*, Princeton, 1971, §11.6), this
module proves unconditionally from standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):
1. **Archimedean Bounds & Ideal-Norm Divisibility**: `bassTatePrimeBound F`, `primeNormFinset F M`,
   and valuation/cofactor bounds (`intValuation_eq_exp_neg_one_and_absNorm_lt_of_norm_lt_sq`).
2. **1D Minkowski Uniformizers & 2D Thue $\sqrt{Q}$ Approximation in $\mathcal{O}_F^2$**:
   `exists_minkowski_prime_uniformizer` and `exists_thue_sqrtNorm_pair`.
3. **Steinberg–Thue Descent & Unconditional Bass–Tate `AddGroup.FG`**:
   `exists_finset_tameKernel_eq_sUnitSymbolSubgroup`, `fg_integralTameKernel_numberField`, and
   `fg_algebraicK2TameKernel_numberField` for every number field $F$.
4. **Totally-Real Signature, Degree-One Finiteness, and Thue Witnesses**:
   `totallyReal_nrComplexPlaces_zero_and_degree_one_finite`,
   `thue_mod_thirteen_five_witness_and_oneDim_sharpness`, and
   `rat_and_gaussian_tameKernel_ground_witness`.
-/
public section

open PaperLib.Algebra.KTheory
noncomputable section
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open PaperLib PaperLib.Algebra.KTheory
open PaperLib.NumberTheory.Iwasawa.TameKernelFinite
open PaperLib.NumberTheory.Iwasawa.TameKernelSequence
open scoped BigOperators DirectSum NumberField nonZeroDivisors TensorProduct
namespace PaperLib.NumberTheory.Iwasawa
open DedekindBoundary DedekindTame NormFiltration QuillenChernSurjection
universe u
section BasisConstantsAndIdealNorm
private theorem real_prod_nonneg {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) : 0 ≤ ∏ a ∈ s, f a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact zero_le_one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_nonneg (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
private theorem real_one_le_prod {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ s, 1 ≤ f a) : 1 ≤ ∏ a ∈ s, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
private theorem real_prod_le_prod {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hfg : ∀ a ∈ s, f a ≤ g a) : ∏ a ∈ s, f a ≤ ∏ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
    exact mul_le_mul (hfg a ha_mem) (ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
        (fun b hb ↦ hfg b (Finset.mem_insert_of_mem hb)))
      (real_prod_nonneg s f fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
      ((hf a ha_mem).trans (hfg a ha_mem))
private def bassTateBasisBound (F : Type u) [Field F] [NumberField F] (φ : F →+* ℂ) : ℝ :=
  1 + ∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 F),
    ‖φ (algebraMap (𝓞 F) F (RingOfIntegers.basis F i))‖
private theorem one_le_bassTateBasisBound (F : Type u) [Field F] [NumberField F]
    (φ : F →+* ℂ) : 1 ≤ bassTateBasisBound F φ := by
  classical
  dsimp only [bassTateBasisBound]
  have hsum : 0 ≤ ∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 F),
      ‖φ (algebraMap (𝓞 F) F (RingOfIntegers.basis F i))‖ :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  linarith
private def bassTateFieldConst (F : Type u) [Field F] [NumberField F] : ℝ :=
  ∏ φ : F →+* ℂ, bassTateBasisBound F φ
private theorem one_le_bassTateFieldConst (F : Type u) [Field F] [NumberField F] :
    1 ≤ bassTateFieldConst F := by
  classical
  exact real_one_le_prod Finset.univ (bassTateBasisBound F) fun φ _ ↦ one_le_bassTateBasisBound F φ
private def bassTateIntConst (F : Type u) [Field F] [NumberField F] : ℕ :=
  ⌈bassTateFieldConst F⌉₊ + 2
private theorem bassTateFieldConst_lt_intConst (F : Type u) [Field F] [NumberField F] :
    2 ≤ bassTateIntConst F ∧ bassTateFieldConst F < (bassTateIntConst F : ℝ) := by
  dsimp only [bassTateIntConst]
  refine ⟨by omega, ?_⟩
  have hle := Nat.le_ceil (bassTateFieldConst F)
  push_cast
  linarith
/-- Prime-norm threshold $Q_0(F) = 4^{[F : \mathbb{Q}]} C_{\mathrm{nat}}(F)^6 + 2$ for 1D Minkowski
and 2D Thue approximation (`\label{def:skce-btfg-constants}`). -/
def bassTatePrimeBound (F : Type u) [Field F] [NumberField F] : ℕ :=
  4 ^ Module.finrank ℚ F * (⌈∏ φ : F →+* ℂ,
    (1 + ∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 F),
      ‖φ (algebraMap (𝓞 F) F (RingOfIntegers.basis F i))‖)⌉₊ + 2) ^ 6 + 2
/-- Positivity bound $2 \le Q_0(F)$ (`\label{thm:skce-btfg-ideal-norm}`). -/
theorem two_le_bassTatePrimeBound (F : Type u) [Field F] [NumberField F] :
    2 ≤ bassTatePrimeBound F :=
  Nat.le_add_left 2 _
/-- Finite set of height-one primes $v$ of $\mathcal{O}_F$ with $N(\mathfrak{p}_v) \le M$
(`\label{def:skce-btfg-constants}`). -/
def primeNormFinset (F : Type u) [Field F] [NumberField F] (M : ℕ) :
    Finset (HeightOneSpectrum (𝓞 F)) :=
  ((Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 F) M).preimage
    (fun _ _ _ _ h ↦ HeightOneSpectrum.ext h)).toFinset
/-- Membership characterization `v ∈ primeNormFinset F M ↔ v.asIdeal.absNorm ≤ M`
(`\label{thm:skce-btfg-ideal-norm}`). -/
@[scoped simp]
theorem mem_primeNormFinset_iff {F : Type u} [Field F] [NumberField F] {M : ℕ}
    {v : HeightOneSpectrum (𝓞 F)} : v ∈ primeNormFinset F M ↔ v.asIdeal.absNorm ≤ M := by
  dsimp only [primeNormFinset]
  rw [Set.Finite.mem_toFinset]
  rfl
/-- Monotonicity of `Iwasawa.primeNormFinset F` in $M$ (`\label{thm:skce-btfg-ideal-norm}`). -/
theorem primeNormFinset_mono (F : Type u) [Field F] [NumberField F] {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    primeNormFinset F M₁ ⊆ primeNormFinset F M₂ := fun _ hv ↦
  mem_primeNormFinset_iff.mpr ((mem_primeNormFinset_iff.mp hv).trans h)
private theorem norm_basisSum_le {F : Type u} [Field F] [NumberField F]
    (v : Module.Free.ChooseBasisIndex ℤ (𝓞 F) → ℤ) (K : ℕ)
    (hv : ∀ i, (v i).natAbs ≤ K) (φ : F →+* ℂ) : ‖φ (algebraMap (𝓞 F) F
      (∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 F), v i • RingOfIntegers.basis F i))‖ ≤
      (K : ℝ) * bassTateBasisBound F φ := by
  classical
  let b := RingOfIntegers.basis F
  rw [map_sum, map_sum]
  have htri := norm_sum_le Finset.univ fun i ↦ φ (algebraMap (𝓞 F) F (v i • b i))
  have hterm : ∀ i, ‖φ (algebraMap (𝓞 F) F (v i • b i))‖ ≤
      (K : ℝ) * ‖φ (algebraMap (𝓞 F) F (b i))‖ := fun i ↦ by
    rw [zsmul_eq_mul, map_mul, map_intCast, map_mul, map_intCast, norm_mul, Complex.norm_intCast]
    have hvi : |(v i : ℝ)| ≤ (K : ℝ) := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact Nat.cast_le.mpr (hv i)
    exact mul_le_mul_of_nonneg_right hvi (norm_nonneg _)
  have hsum : ∑ i, ‖φ (algebraMap (𝓞 F) F (v i • b i))‖ ≤
      (K : ℝ) * ∑ i, ‖φ (algebraMap (𝓞 F) F (b i))‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  have hle_B : ∑ i, ‖φ (algebraMap (𝓞 F) F (b i))‖ ≤ bassTateBasisBound F φ := by
    dsimp only [bassTateBasisBound]
    linarith
  exact htri.trans (hsum.trans (mul_le_mul_of_nonneg_left hle_B (Nat.cast_nonneg K)))
private theorem natAbs_norm_le_of_embedding_mul_bound {F : Type u} [Field F] [NumberField F]
    {x : 𝓞 F} {R : ℝ} {e : ℕ}
    (hφ : ∀ φ : F →+* ℂ, ‖φ (algebraMap (𝓞 F) F x)‖ ≤ R * bassTateBasisBound F φ ^ e) :
    ((Algebra.norm ℤ x).natAbs : ℝ) ≤ R ^ Module.finrank ℚ F * bassTateFieldConst F ^ e := by
  classical
  rw [MinkowskiReduction.abs_intNorm_eq_prod_embeddings F x]
  have hprod := real_prod_le_prod Finset.univ (fun φ : F →+* ℂ ↦ ‖φ (algebraMap (𝓞 F) F x)‖)
    (fun φ : F →+* ℂ ↦ R * bassTateBasisBound F φ ^ e)
    (fun _ _ ↦ norm_nonneg _) (fun φ _ ↦ hφ φ)
  have hrhs : (∏ φ : F →+* ℂ, (R * bassTateBasisBound F φ ^ e)) =
      R ^ Module.finrank ℚ F * bassTateFieldConst F ^ e := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      NumberField.Embeddings.card F ℂ, Finset.prod_pow]
    rfl
  rwa [hrhs] at hprod
/-- `Ideal.absNorm v.asIdeal` equals `Nat.card (𝓞 F ⧸ v.asIdeal)` and is at least $2$
(`\label{thm:skce-btfg-ideal-norm}`). -/
theorem absNorm_eq_natCard_quotient (F : Type u) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) :
    v.asIdeal.absNorm = Nat.card (𝓞 F ⧸ v.asIdeal) ∧ 2 ≤ v.asIdeal.absNorm := by
  have heq := (Ideal.absNorm_apply v.asIdeal).trans (Submodule.cardQuot_apply v.asIdeal)
  refine ⟨heq, ?_⟩
  rw [heq]
  exact MinkowskiReduction.two_le_card_quotient_asIdeal F v
/-- `primeNormFinset F 1 = ∅` since every height-one prime has norm $\ge 2$
(`\label{thm:skce-btfg-ideal-norm}`). -/
@[scoped simp]
theorem primeNormFinset_one_eq_empty (F : Type u) [Field F] [NumberField F] :
    primeNormFinset F 1 = ∅ := by
  ext v
  simp only [mem_primeNormFinset_iff, Finset.notMem_empty, iff_false]
  have h2 := (absNorm_eq_natCard_quotient F v).2
  omega
/-- If $x \in \mathfrak{p}_v$, then $N(\mathfrak{p}_v) \mid |N_{F/\mathbb{Q}}(x)|$
(`\label{thm:skce-btfg-ideal-norm}`). -/
theorem absNorm_dvd_natAbs_norm_of_mem {F : Type u} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : 𝓞 F} (hx : x ∈ v.asIdeal) :
    v.asIdeal.absNorm ∣ (Algebra.norm ℤ x).natAbs := by
  rcases Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hx) with ⟨J, hJ⟩
  have hnorm := congrArg Ideal.absNorm hJ
  rw [Ideal.absNorm_span_singleton, map_mul] at hnorm
  exact ⟨J.absNorm, hnorm⟩
/-- **Bounded-Norm Prime Valuation & Cofactor Lemma**: if $\Delta \in \mathfrak{p}_v \setminus
\{0\}$ has $|N_{F/\mathbb{Q}}(\Delta)| < N(\mathfrak{p}_v)^2$, then $v(\Delta) = \exp(-1)$ and
every $w \ne v$ containing $\Delta$ has $N(\mathfrak{p}_w) N(\mathfrak{p}_v) \le |N(\Delta)|$
(`\label{thm:skce-btfg-ideal-norm}`). -/
theorem intValuation_eq_exp_neg_one_and_absNorm_lt_of_norm_lt_sq
    {F : Type u} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)} {Δ : 𝓞 F}
    (hΔ0 : Δ ≠ 0) (hΔv : Δ ∈ v.asIdeal)
    (hnorm : (Algebra.norm ℤ Δ).natAbs < v.asIdeal.absNorm ^ 2) :
    v.intValuation Δ = WithZero.exp (-1 : ℤ) ∧
      ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v → Δ ∈ w.asIdeal →
        w.asIdeal.absNorm * v.asIdeal.absNorm ≤ (Algebra.norm ℤ Δ).natAbs := by
  have hNpos : 0 < (Algebra.norm ℤ Δ).natAbs := one_le_natAbs_norm_int hΔ0
  have hnot_sq : Δ ∉ v.asIdeal ^ 2 := fun hsq ↦ by
    rcases Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (v.asIdeal ^ 2)).mpr hsq) with
      ⟨J, hJ⟩
    have hmul := congrArg Ideal.absNorm hJ
    rw [Ideal.absNorm_span_singleton, map_mul, map_pow] at hmul
    have hle := Nat.le_of_dvd hNpos ⟨J.absNorm, hmul⟩
    omega
  have hv_le1 : v.intValuation Δ ≤ WithZero.exp (-1 : ℤ) := by
    simpa using (v.intValuation_le_pow_iff_mem Δ 1).mpr (by simpa using hΔv)
  have hv_not_le2 : ¬ v.intValuation Δ ≤ WithZero.exp (-2 : ℤ) := fun hle2 ↦
    hnot_sq ((v.intValuation_le_pow_iff_mem Δ 2).mp (by simpa using hle2))
  obtain ⟨a, ha⟩ := WithZero.ne_zero_iff_exists.mp
    (v.intValuation_ne_zero' ⟨Δ, mem_nonZeroDivisors_of_ne_zero hΔ0⟩)
  have ha_le1 : Multiplicative.toAdd a ≤ -1 := by
    rw [← ha] at hv_le1
    exact WithZero.exp_le_exp.mp hv_le1
  have ha_gt2 : ¬ Multiplicative.toAdd a ≤ -2 := fun h2 ↦ by
    apply hv_not_le2
    rw [← ha]
    exact WithZero.exp_le_exp.mpr h2
  have ha_eq : Multiplicative.toAdd a = -1 := by omega
  have hval_eq : v.intValuation Δ = WithZero.exp (-1 : ℤ) := by
    rw [← ha, ← ha_eq]
    rfl
  refine ⟨hval_eq, fun w hwv hΔw ↦ ?_⟩
  have hcop : IsCoprime w.asIdeal v.asIdeal := Ideal.isCoprime_iff_sup_eq.mpr
    (w.isMaximal.coprime_of_ne v.isMaximal fun h ↦ hwv (HeightOneSpectrum.ext h))
  have hmem_mul : Δ ∈ w.asIdeal * v.asIdeal := by
    rw [Ideal.mul_eq_inf_of_isCoprime hcop]
    exact ⟨hΔw, hΔv⟩
  rcases Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hmem_mul) with ⟨J, hJ⟩
  have hmul := congrArg Ideal.absNorm hJ
  rw [Ideal.absNorm_span_singleton, map_mul, map_mul] at hmul
  exact Nat.le_of_dvd hNpos ⟨J.absNorm, hmul⟩
end BasisConstantsAndIdealNorm
section MinkowskiAndThuePigeonhole
private theorem exists_pow_step_bound (Q e : ℕ) (hQ : 2 ≤ Q) (he : 1 ≤ e) :
    ∃ m : ℕ, 1 ≤ m ∧ m ^ e ≤ Q ∧ Q < (m + 1) ^ e := by
  classical
  have hex : ∃ n : ℕ, 1 ≤ n ∧ Q < n ^ e := ⟨Q + 1, by omega,
    (Nat.lt_succ_self Q).trans_le ((pow_one (Q + 1)).symm.le.trans
      (Nat.pow_le_pow_right (by omega) he))⟩
  let n₀ := Nat.find hex
  obtain ⟨_, hn₀_gt⟩ := Nat.find_spec hex
  have hn₀_ne1 : n₀ ≠ 1 := fun h1 ↦ by
    have h1' : Nat.find hex = 1 := h1
    rw [h1', one_pow] at hn₀_gt
    omega
  let m : ℕ := n₀ - 1
  have hm_ge1 : 1 ≤ m := by omega
  have hm_succ : m + 1 = n₀ := by omega
  have hnot := Nat.find_min hex (show m < n₀ by omega)
  have hm_le : m ^ e ≤ Q := by
    by_contra hgt
    exact hnot ⟨hm_ge1, not_le.mp hgt⟩
  exact ⟨m, hm_ge1, hm_le, hm_succ ▸ hn₀_gt⟩
private theorem basisSum_eq_zero_iff {F : Type u} [Field F] [NumberField F]
    (v : Module.Free.ChooseBasisIndex ℤ (𝓞 F) → ℤ) :
    (∑ i : Module.Free.ChooseBasisIndex ℤ (𝓞 F), v i • RingOfIntegers.basis F i) = 0 ↔
      ∀ i, v i = 0 := by
  classical
  refine ⟨fun h0 i ↦
    Fintype.linearIndependent_iff.mp (RingOfIntegers.basis F).linearIndependent v h0 i,
    fun hv ↦ Finset.sum_eq_zero fun i _ ↦ by rw [hv i, zero_smul]⟩
private theorem bassTateIntConst_pow_lt_of_primeBound {F : Type u} [Field F] [NumberField F]
    {Q e : ℕ} (he : e ≤ 6) (hv : bassTatePrimeBound F < Q) : bassTateIntConst F ^ e < Q := by
  obtain ⟨hC2, _⟩ := bassTateFieldConst_lt_intConst F
  have hpow4 : 1 ≤ 4 ^ Module.finrank ℚ F := Nat.one_le_pow _ 4 (by omega)
  have hpowC : bassTateIntConst F ^ e ≤ bassTateIntConst F ^ 6 := Nat.pow_le_pow_right (by omega) he
  have hmul := Nat.mul_le_mul hpow4 hpowC
  rw [one_mul] at hmul
  exact hmul.trans_lt
    ((Nat.le_add_right (4 ^ Module.finrank ℚ F * bassTateIntConst F ^ 6) 2).trans_lt hv)
private theorem exists_minkowski_prime_uniformizer_aux (F : Type u) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (hv : bassTatePrimeBound F < v.asIdeal.absNorm) :
    ∃ (β : 𝓞 F) (m : ℕ), β ≠ 0 ∧ 1 ≤ m ∧ m ^ Module.finrank ℚ F ≤ v.asIdeal.absNorm ∧
      v.intValuation β = WithZero.exp (-1 : ℤ) ∧
      (∀ φ : F →+* ℂ, ‖φ (algebraMap (𝓞 F) F β)‖ ≤ (m : ℝ) * bassTateBasisBound F φ) ∧
      ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v → β ∈ w.asIdeal →
        w.asIdeal.absNorm ≤ bassTatePrimeBound F := by
  classical
  let d : ℕ := Module.finrank ℚ F
  let Q : ℕ := v.asIdeal.absNorm
  obtain ⟨hQ_card, hQ2⟩ := absNorm_eq_natCard_quotient F v
  obtain ⟨m, hm1, hm_le, hQ_lt⟩ := exists_pow_step_bound Q d hQ2 Module.finrank_pos
  let I := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
  let b := RingOfIntegers.basis F
  have hcard_I : Fintype.card I = d :=
    (Module.finrank_eq_card_basis (NumberField.integralBasis F)).symm
  have _ : Finite (𝓞 F ⧸ v.asIdeal) := MinkowskiReduction.finite_quotient_asIdeal F v
  let _ : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  have hcard_lt : Fintype.card (𝓞 F ⧸ v.asIdeal) < Fintype.card (I → Fin (m + 1)) := by
    rw [← Nat.card_eq_fintype_card, ← hQ_card, Fintype.card_fun, Fintype.card_fin, hcard_I]
    exact hQ_lt
  obtain ⟨c₁, c₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun c : I → Fin (m + 1) ↦ Ideal.Quotient.mk v.asIdeal (∑ i : I, (c i : ℤ) • b i)) hcard_lt
  let diff : I → ℤ := fun i ↦ (c₁ i : ℤ) - (c₂ i : ℤ)
  let β : 𝓞 F := ∑ i : I, diff i • b i
  have hβ_ne0 : β ≠ 0 := fun h0 ↦ hne (funext fun i ↦
    Fin.ext (Nat.cast_injective (sub_eq_zero.mp ((basisSum_eq_zero_iff diff).mp h0 i))))
  have hβ_mem : β ∈ v.asIdeal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hsum_eq : β = (∑ i : I, (c₁ i : ℤ) • b i) - (∑ i : I, (c₂ i : ℤ) • b i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ sub_smul (c₁ i : ℤ) (c₂ i : ℤ) (b i)
    rw [hsum_eq, map_sub]
    exact sub_eq_zero.mpr heq
  have hdiff_le : ∀ i : I, (diff i).natAbs ≤ m := fun i ↦ by
    have h1 := Nat.lt_succ_iff.mp (c₁ i).isLt
    have h2 := Nat.lt_succ_iff.mp (c₂ i).isLt
    dsimp only [diff]
    omega
  have hφ_bound : ∀ φ : F →+* ℂ, ‖φ (algebraMap (𝓞 F) F β)‖ ≤ (m : ℝ) * bassTateBasisBound F φ :=
    norm_basisSum_le diff m hdiff_le
  have hN_real : ((Algebra.norm ℤ β).natAbs : ℝ) ≤ (m : ℝ) ^ d * bassTateFieldConst F := by
    simpa using natAbs_norm_le_of_embedding_mul_bound (e := 1) fun φ ↦ by simpa using hφ_bound φ
  obtain ⟨_, hC_lt⟩ := bassTateFieldConst_lt_intConst F
  have hm_real : (m : ℝ) ^ d ≤ (Q : ℝ) := by exact_mod_cast hm_le
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr (by omega : 0 < Q)
  have hN_lt_QC : ((Algebra.norm ℤ β).natAbs : ℝ) < (Q : ℝ) * (bassTateIntConst F : ℝ) :=
    hN_real.trans_lt ((mul_le_mul_of_nonneg_right hm_real
      (zero_le_one.trans (one_le_bassTateFieldConst F))).trans_lt
      (mul_lt_mul_of_pos_left hC_lt hQ_pos))
  have hN_nat_lt : (Algebra.norm ℤ β).natAbs < Q * bassTateIntConst F := by exact_mod_cast hN_lt_QC
  have hC_lt_Q : bassTateIntConst F < Q := by
    simpa using bassTateIntConst_pow_lt_of_primeBound (e := 1) (by omega) hv
  have hN_lt_sq : (Algebra.norm ℤ β).natAbs < Q ^ 2 := by
    simpa [sq] using hN_nat_lt.trans (Nat.mul_lt_mul_of_pos_left hC_lt_Q (by omega))
  obtain ⟨hval, hcof⟩ := intValuation_eq_exp_neg_one_and_absNorm_lt_of_norm_lt_sq hβ_ne0 hβ_mem
    hN_lt_sq
  have hC_le_Q0 : bassTateIntConst F ≤ bassTatePrimeBound F := by
    simpa using Nat.le_of_lt_succ (bassTateIntConst_pow_lt_of_primeBound (F := F) (e := 1)
      (by omega) (Nat.lt_succ_self (bassTatePrimeBound F)))
  refine ⟨β, m, hβ_ne0, hm1, hm_le, hval, hφ_bound, fun w hwv hβw ↦ ?_⟩
  have hmul_le := (hcof w hwv hβw).trans_lt hN_nat_lt
  rw [mul_comm] at hmul_le
  exact (le_of_lt (Nat.lt_of_mul_lt_mul_left hmul_le)).trans hC_le_Q0
/-- **One-Dimensional Minkowski–Pigeonhole Uniformizer Theorem**: for every $v$ with
$N(\mathfrak{p}_v) > Q_0(F)$, there exists $\beta \in \mathcal{O}_F \setminus \{0\}$ with
$v(\beta) = \exp(-1)$ and $N(\mathfrak{p}_w) \le Q_0(F)$ for all $w \ne v$ containing $\beta$
(`\label{thm:skce-btfg-minkowski-unif}`). -/
theorem exists_minkowski_prime_uniformizer (F : Type u) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (hv : bassTatePrimeBound F < v.asIdeal.absNorm) : ∃ β : 𝓞 F,
      β ≠ 0 ∧ v.intValuation β = WithZero.exp (-1 : ℤ) ∧
      ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v → β ∈ w.asIdeal →
        w.asIdeal.absNorm ≤ bassTatePrimeBound F := by
  obtain ⟨β, _, hβ0, _, _, hval, _, hcof⟩ := exists_minkowski_prime_uniformizer_aux F v hv
  exact ⟨β, hβ0, hval, hcof⟩
private theorem exists_thue_sqrtNorm_pair_aux (F : Type u) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (hv : bassTatePrimeBound F < v.asIdeal.absNorm)
    (u : (𝓞 F ⧸ v.asIdeal)ˣ) : ∃ (x y : 𝓞 F) (k : ℕ), x ∉ v.asIdeal ∧ y ∉ v.asIdeal ∧
      Ideal.Quotient.mk v.asIdeal x = (u : 𝓞 F ⧸ v.asIdeal) * Ideal.Quotient.mk v.asIdeal y ∧
      1 ≤ k ∧ k ^ (2 * Module.finrank ℚ F) ≤ v.asIdeal.absNorm ∧
      (Algebra.norm ℤ x).natAbs < v.asIdeal.absNorm ∧
      (Algebra.norm ℤ y).natAbs < v.asIdeal.absNorm ∧ ∀ φ : F →+* ℂ,
        ‖φ (algebraMap (𝓞 F) F x)‖ ≤ (k : ℝ) * bassTateBasisBound F φ ∧
        ‖φ (algebraMap (𝓞 F) F y)‖ ≤ (k : ℝ) * bassTateBasisBound F φ := by
  classical
  let d : ℕ := Module.finrank ℚ F
  have hd_pos : 1 ≤ d := Module.finrank_pos
  let Q : ℕ := v.asIdeal.absNorm
  obtain ⟨hQ_card, hQ2⟩ := absNorm_eq_natCard_quotient F v
  obtain ⟨k, hk1, hk_le, hQ_lt⟩ := exists_pow_step_bound Q (2 * d) hQ2 (by omega)
  let I := Module.Free.ChooseBasisIndex ℤ (𝓞 F)
  let b := RingOfIntegers.basis F
  have hcard_I : Fintype.card I = d :=
    (Module.finrank_eq_card_basis (NumberField.integralBasis F)).symm
  have _ : Finite (𝓞 F ⧸ v.asIdeal) := MinkowskiReduction.finite_quotient_asIdeal F v
  let _ : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  let Box := I → Fin (k + 1)
  have hcard_lt : Fintype.card (𝓞 F ⧸ v.asIdeal) < Fintype.card (Box × Box) := by
    rw [← Nat.card_eq_fintype_card, ← hQ_card, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, hcard_I, ← pow_add, ← two_mul]
    exact hQ_lt
  obtain ⟨p₁, p₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun p : Box × Box ↦ Ideal.Quotient.mk v.asIdeal (∑ i : I, (p.1 i : ℤ) • b i) -
      (u : 𝓞 F ⧸ v.asIdeal) * Ideal.Quotient.mk v.asIdeal (∑ i : I, (p.2 i : ℤ) • b i)) hcard_lt
  let dx : I → ℤ := fun i ↦ (p₁.1 i : ℤ) - (p₂.1 i : ℤ)
  let dy : I → ℤ := fun i ↦ (p₁.2 i : ℤ) - (p₂.2 i : ℤ)
  let x : 𝓞 F := ∑ i : I, dx i • b i
  let y : 𝓞 F := ∑ i : I, dy i • b i
  have hxy_not_both_zero : ¬ (x = 0 ∧ y = 0) := fun ⟨hx0, hy0⟩ ↦ hne (Prod.ext
      (funext fun i ↦ Fin.ext (Nat.cast_injective (sub_eq_zero.mp
        ((basisSum_eq_zero_iff dx).mp hx0 i))))
      (funext fun i ↦ Fin.ext (Nat.cast_injective (sub_eq_zero.mp
        ((basisSum_eq_zero_iff dy).mp hy0 i)))))
  have hcong : Ideal.Quotient.mk v.asIdeal x =
      (u : 𝓞 F ⧸ v.asIdeal) * Ideal.Quotient.mk v.asIdeal y := by
    have hx_eq : x = (∑ i : I, (p₁.1 i : ℤ) • b i) - (∑ i : I, (p₂.1 i : ℤ) • b i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ sub_smul (p₁.1 i : ℤ) (p₂.1 i : ℤ) (b i)
    have hy_eq : y = (∑ i : I, (p₁.2 i : ℤ) • b i) - (∑ i : I, (p₂.2 i : ℤ) • b i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ sub_smul (p₁.2 i : ℤ) (p₂.2 i : ℤ) (b i)
    have h0 := sub_eq_zero.mpr heq
    rw [hx_eq, hy_eq, map_sub, map_sub]
    linear_combination h0
  have hdx_le : ∀ i : I, (dx i).natAbs ≤ k := fun i ↦ by
    have h1 := Nat.lt_succ_iff.mp (p₁.1 i).isLt
    have h2 := Nat.lt_succ_iff.mp (p₂.1 i).isLt
    dsimp only [dx]
    omega
  have hdy_le : ∀ i : I, (dy i).natAbs ≤ k := fun i ↦ by
    have h1 := Nat.lt_succ_iff.mp (p₁.2 i).isLt
    have h2 := Nat.lt_succ_iff.mp (p₂.2 i).isLt
    dsimp only [dy]
    omega
  have hφ_x := norm_basisSum_le dx k hdx_le
  have hφ_y := norm_basisSum_le dy k hdy_le
  have hnorm_lt_Q : ∀ z : 𝓞 F,
      (∀ φ : F →+* ℂ, ‖φ (algebraMap (𝓞 F) F z)‖ ≤ (k : ℝ) * bassTateBasisBound F φ) →
      (Algebra.norm ℤ z).natAbs < Q := fun z hz ↦ by
    have hN_real : ((Algebra.norm ℤ z).natAbs : ℝ) ≤ (k : ℝ) ^ d * bassTateFieldConst F := by
      simpa using natAbs_norm_le_of_embedding_mul_bound (e := 1) fun φ ↦ by simpa using hz φ
    obtain ⟨_, hC_lt⟩ := bassTateFieldConst_lt_intConst F
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN_real 2
    have h2 : ((k : ℝ) ^ d * bassTateFieldConst F) ^ 2 =
        (k : ℝ) ^ (2 * d) * bassTateFieldConst F ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm d 2]
    have h3 := pow_le_pow_left₀ (zero_le_one.trans (one_le_bassTateFieldConst F)) hC_lt.le 2
    have hsq_real : (((Algebra.norm ℤ z).natAbs : ℝ)) ^ 2 ≤
        ((k : ℝ) ^ (2 * d)) * (bassTateIntConst F : ℝ) ^ 2 :=
      h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (pow_nonneg (Nat.cast_nonneg k) _))
    have hk_real : (k : ℝ) ^ (2 * d) ≤ (Q : ℝ) := by exact_mod_cast hk_le
    have hsq_nat : ((Algebra.norm ℤ z).natAbs) ^ 2 ≤ Q * bassTateIntConst F ^ 2 := by
      exact_mod_cast hsq_real.trans (mul_le_mul_of_nonneg_right hk_real (sq_nonneg _))
    have hC2_lt_Q := bassTateIntConst_pow_lt_of_primeBound (e := 2) (by omega) hv
    have hsq_lt : ((Algebra.norm ℤ z).natAbs) ^ 2 < Q ^ 2 := by
      simpa [sq] using lt_of_le_of_lt hsq_nat (Nat.mul_lt_mul_of_pos_left hC2_lt_Q (by omega))
    nlinarith
  have hNx := hnorm_lt_Q x hφ_x
  have hNy := hnorm_lt_Q y hφ_y
  have hy_not_mem : y ∉ v.asIdeal := fun hy_mem ↦ by
    have hx_mem : x ∈ v.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, hcong,
        Ideal.Quotient.eq_zero_iff_mem.mpr hy_mem, mul_zero]
    by_cases hy0 : y = 0
    · have hx0 : x ≠ 0 := fun hx0 ↦ hxy_not_both_zero ⟨hx0, hy0⟩
      have hle := Nat.le_of_dvd (one_le_natAbs_norm_int hx0) (absNorm_dvd_natAbs_norm_of_mem hx_mem)
      omega
    · have hle := Nat.le_of_dvd (one_le_natAbs_norm_int hy0) (absNorm_dvd_natAbs_norm_of_mem hy_mem)
      omega
  have hx_not_mem : x ∉ v.asIdeal := fun hx_mem ↦ by
    have h0 : (u : 𝓞 F ⧸ v.asIdeal) * Ideal.Quotient.mk v.asIdeal y = 0 :=
      hcong.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hx_mem)
    have hy_q0 : Ideal.Quotient.mk v.asIdeal y = 0 := by
      simpa [mul_assoc] using congrArg ((↑u⁻¹ : 𝓞 F ⧸ v.asIdeal) * ·) h0
    exact hy_not_mem (Ideal.Quotient.eq_zero_iff_mem.mp hy_q0)
  exact ⟨x, y, k, hx_not_mem, hy_not_mem, hcong, hk1, hk_le, hNx, hNy, fun φ ↦ ⟨hφ_x φ, hφ_y φ⟩⟩
/-- **Two-Dimensional Thue–Pigeonhole $\sqrt{Q}$ Rational-Residue Theorem in $\mathcal{O}_F^2$**:
for $N(\mathfrak{p}_v) > Q_0(F)$ and $u \in (\mathcal{O}_F / \mathfrak{p}_v)^\times$, there exist
$x, y \in \mathcal{O}_F \setminus \mathfrak{p}_v$ and $k \ge 1$ with
$\overline{x} = u \overline{y}$, $k^{2[F:\mathbb{Q}]} \le N(\mathfrak{p}_v)$, and
$|N_{F/\mathbb{Q}}(x)|, |N_{F/\mathbb{Q}}(y)| < N(\mathfrak{p}_v)$
(`\label{thm:skce-btfg-thue-sqrt}`). -/
theorem exists_thue_sqrtNorm_pair (F : Type u) [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (hv : bassTatePrimeBound F < v.asIdeal.absNorm)
    (u : (𝓞 F ⧸ v.asIdeal)ˣ) : ∃ (x y : 𝓞 F) (k : ℕ), x ∉ v.asIdeal ∧ y ∉ v.asIdeal ∧
      Ideal.Quotient.mk v.asIdeal x = (u : 𝓞 F ⧸ v.asIdeal) * Ideal.Quotient.mk v.asIdeal y ∧
      (1 ≤ k ∧ k ^ (2 * Module.finrank ℚ F) ≤ v.asIdeal.absNorm ∧
        (Algebra.norm ℤ x).natAbs < v.asIdeal.absNorm ∧
        (Algebra.norm ℤ y).natAbs < v.asIdeal.absNorm) := by
  obtain ⟨x, y, k, hx, hy, hcong, hk1, hk_le, hNx, hNy, -⟩ := exists_thue_sqrtNorm_pair_aux F v hv u
  exact ⟨x, y, k, hx, hy, hcong, hk1, hk_le, hNx, hNy⟩
end MinkowskiAndThuePigeonhole
section SteinbergThueDescent
private theorem isSteinbergSymbol_ofAdd_milnorSymbolTwo (K : Type*) [Field K] :
    TauCeti.IsSteinbergSymbol
      (fun a b : Kˣ ↦ Multiplicative.ofAdd (TauCeti.milnorSymbolTwo K a b)) :=
  TauCeti.isSteinbergSymbol_iff.mpr
    ⟨fun a₁ a₂ b ↦ by rw [TauCeti.milnorSymbolTwo_mul_left, ofAdd_add],
     fun a b₁ b₂ ↦ by rw [TauCeti.milnorSymbolTwo_mul_right, ofAdd_add],
     fun a ha ↦ by rw [TauCeti.milnorSymbolTwo_steinberg K a ha, ofAdd_zero]⟩
private theorem milnorSym2_one_left {K : Type*} [Field K] (b : Kˣ) :
    TauCeti.milnorSymbolTwo K 1 b = 0 :=
  Multiplicative.ofAdd.injective ((isSteinbergSymbol_ofAdd_milnorSymbolTwo K).map_one_left b)
private theorem milnorSym2_inv_left {K : Type*} [Field K] (a b : Kˣ) :
    TauCeti.milnorSymbolTwo K a⁻¹ b = -TauCeti.milnorSymbolTwo K a b :=
  Multiplicative.ofAdd.injective ((isSteinbergSymbol_ofAdd_milnorSymbolTwo K).map_inv_left a b)
private theorem milnorSym2_zpow_left {K : Type*} [Field K] (a b : Kˣ) (n : ℤ) :
    TauCeti.milnorSymbolTwo K (a ^ n) b = n • TauCeti.milnorSymbolTwo K a b :=
  Multiplicative.ofAdd.injective ((isSteinbergSymbol_ofAdd_milnorSymbolTwo K).map_zpow_left a b n)
private theorem milnorSym2_zpow_right {K : Type*} [Field K] (a b : Kˣ) (n : ℤ) :
    TauCeti.milnorSymbolTwo K a (b ^ n) = n • TauCeti.milnorSymbolTwo K a b :=
  Multiplicative.ofAdd.injective ((isSteinbergSymbol_ofAdd_milnorSymbolTwo K).map_zpow_right a b n)
private theorem milnorSym2_symm {K : Type*} [Field K] (a b : Kˣ) :
    TauCeti.milnorSymbolTwo K b a = -TauCeti.milnorSymbolTwo K a b :=
  Multiplicative.ofAdd.injective ((isSteinbergSymbol_ofAdd_milnorSymbolTwo K).map_symm a b)
private theorem milnorSym2_self {K : Type*} [Field K] (a : Kˣ) :
    TauCeti.milnorSymbolTwo K a a = TauCeti.milnorSymbolTwo K (-1) a := by
  have hs := Multiplicative.ofAdd.injective ((isSteinbergSymbol_ofAdd_milnorSymbolTwo K).map_self a)
  rw [hs, milnorSym2_symm (-1) a]
  have hsq : (-1 : Kˣ) ^ (2 : ℤ) = 1 := Units.ext (by simp)
  have h2 : (2 : ℤ) • TauCeti.milnorSymbolTwo K (-1) a = 0 := by
    rw [← milnorSym2_zpow_left, hsq, milnorSym2_one_left]
  exact (eq_neg_of_add_eq_zero_left (by simpa [two_zsmul] using h2)).symm
private def intUnit {F : Type u} [Field F] [NumberField F] {x : 𝓞 F} (hx : x ≠ 0) : Fˣ :=
  Units.mk0 (algebraMap (𝓞 F) F x)
    ((map_ne_zero_iff (algebraMap (𝓞 F) F) (IsFractionRing.injective (𝓞 F) F)).mpr hx)
private theorem notMem_ne_zero {R : Type*} [CommRing R] {I : Ideal R} {x : R} (hx : x ∉ I) :
    x ≠ 0 := fun h0 ↦ hx (h0 ▸ I.zero_mem)
private theorem intUnit_mem_unit_of_norm_le {F : Type u} [Field F] [NumberField F]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {M : ℕ} (hS : primeNormFinset F M ⊆ S)
    {x : 𝓞 F} (hx : x ≠ 0) (hNx : (Algebra.norm ℤ x).natAbs ≤ M) :
    intUnit hx ∈ (S : Set (HeightOneSpectrum (𝓞 F))).unit F := by
  rw [Set.mem_unit_iff]
  intro w hwS
  change w.valuation F (algebraMap (𝓞 F) F x) = 1
  rw [w.valuation_of_algebraMap, w.intValuation_eq_one_iff]
  intro hxw
  have hle := (Nat.le_of_dvd (one_le_natAbs_norm_int hx)
    (absNorm_dvd_natAbs_norm_of_mem hxw)).trans hNx
  exact hwS (Finset.mem_coe.mpr (hS (mem_primeNormFinset_iff.mpr hle)))
private theorem intUnit_uniformizer_mem_insert_unit {F : Type u} [Field F] [NumberField F]
    [DecidableEq (HeightOneSpectrum (𝓞 F))]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)} {M : ℕ}
    (hS : primeNormFinset F M ⊆ S) {β : 𝓞 F} (hβ0 : β ≠ 0)
    (hcof : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v → β ∈ w.asIdeal → w.asIdeal.absNorm ≤ M) :
    intUnit hβ0 ∈
      ((insert v S : Finset (HeightOneSpectrum (𝓞 F))) : Set (HeightOneSpectrum (𝓞 F))).unit F := by
  rw [Set.mem_unit_iff]
  intro w hw
  have hw_not_ins : w ∉ insert v S := fun h ↦ hw (Finset.mem_coe.mpr h)
  have hwv : w ≠ v := fun h ↦ hw_not_ins (h ▸ Finset.mem_insert_self v S)
  have hwS : w ∉ S := fun h ↦ hw_not_ins (Finset.mem_insert_of_mem h)
  change w.valuation F (algebraMap (𝓞 F) F β) = 1
  rw [w.valuation_of_algebraMap, w.intValuation_eq_one_iff]
  exact fun hβw ↦ hwS (hS (mem_primeNormFinset_iff.mpr (hcof w hwv hβw)))
private theorem steinberg_ratio_symbol_mem_sUnitSymbolSubgroup
    {F : Type u} [Field F] [NumberField F] [DecidableEq (HeightOneSpectrum (𝓞 F))]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)}
    (hlow : primeNormFinset F (v.asIdeal.absNorm - 1) ⊆ S)
    {β : 𝓞 F} (hβ0 : β ≠ 0) (hvβ : v.intValuation β = WithZero.exp (-1 : ℤ))
    (hβ_unit : intUnit hβ0 ∈
      ((insert v S : Finset (HeightOneSpectrum (𝓞 F))) : Set (HeightOneSpectrum (𝓞 F))).unit F)
    {A B : 𝓞 F} (hA : A ∉ v.asIdeal) (hB : B ∉ v.asIdeal)
    (hA_unit : intUnit (notMem_ne_zero hA) ∈ (S : Set (HeightOneSpectrum (𝓞 F))).unit F)
    (hB_unit : intUnit (notMem_ne_zero hB) ∈ (S : Set (HeightOneSpectrum (𝓞 F))).unit F)
    (hcong : Ideal.Quotient.mk v.asIdeal A = Ideal.Quotient.mk v.asIdeal B)
    (hΔ_norm : (Algebra.norm ℤ (A - B)).natAbs < v.asIdeal.absNorm ^ 2) : TauCeti.milnorSymbolTwo F
      (intUnit (notMem_ne_zero hB) * (intUnit (notMem_ne_zero hA))⁻¹) (intUnit hβ0) ∈
      sUnitSymbolSubgroup F S := by
  let uA := intUnit (notMem_ne_zero hA)
  let uB := intUnit (notMem_ne_zero hB)
  let uβ := intUnit hβ0
  change TauCeti.milnorSymbolTwo F (uB * uA⁻¹) uβ ∈ sUnitSymbolSubgroup F S
  by_cases hΔ0 : A - B = 0
  · have huEq : uB = uA := Units.ext (by simp [uA, uB, intUnit, sub_eq_zero.mp hΔ0])
    rw [huEq, mul_inv_cancel, milnorSym2_one_left]
    exact (sUnitSymbolSubgroup F S).zero_mem
  · have hΔv : A - B ∈ v.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
      exact sub_eq_zero.mpr hcong
    obtain ⟨hvΔ, hcofΔ⟩ := intValuation_eq_exp_neg_one_and_absNorm_lt_of_norm_lt_sq hΔ0 hΔv hΔ_norm
    have hcof_le : ∀ w : HeightOneSpectrum (𝓞 F), w ≠ v → A - B ∈ w.asIdeal →
        w.asIdeal.absNorm ≤ v.asIdeal.absNorm - 1 := fun w hwv hw ↦ by
      have hmul : w.asIdeal.absNorm * v.asIdeal.absNorm <
          v.asIdeal.absNorm * v.asIdeal.absNorm := by
        simpa [sq] using (hcofΔ w hwv hw).trans_lt hΔ_norm
      have hlt := Nat.lt_of_mul_lt_mul_right hmul
      omega
    let uΔ := intUnit hΔ0
    have huΔ_ins := intUnit_uniformizer_mem_insert_unit hlow hΔ0 hcof_le
    let q : Fˣ := uΔ * uβ⁻¹ * uA⁻¹
    have hqS : q ∈ (S : Set (HeightOneSpectrum (𝓞 F))).unit F := by
      rw [Set.mem_unit_iff]
      intro w hwS
      by_cases hwv : w = v
      · subst hwv
        have hv_uΔ : w.valuation F (uΔ : F) = WithZero.exp (-1 : ℤ) := by
          change w.valuation F (algebraMap (𝓞 F) F (A - B)) = _
          rw [w.valuation_of_algebraMap, hvΔ]
        have hv_uβ : w.valuation F (uβ : F) = WithZero.exp (-1 : ℤ) := by
          change w.valuation F (algebraMap (𝓞 F) F β) = _
          rw [w.valuation_of_algebraMap, hvβ]
        have hv_uA : w.valuation F (uA : F) = 1 := by
          change w.valuation F (algebraMap (𝓞 F) F A) = 1
          rw [w.valuation_of_algebraMap, w.intValuation_eq_one_iff]
          exact hA
        change w.valuation F ((uΔ * uβ⁻¹ * uA⁻¹ : Fˣ) : F) = 1
        rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
          map_mul, map_mul, map_inv₀, map_inv₀, hv_uΔ, hv_uβ, hv_uA, inv_one, mul_one,
          mul_inv_cancel₀ WithZero.exp_ne_zero]
      · have hw_ins : w ∉
            ((insert v S : Finset (HeightOneSpectrum (𝓞 F))) : Set (HeightOneSpectrum (𝓞 F))) :=
          fun h ↦ by
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp h) with rfl | hmem
            · exact hwv rfl
            · exact hwS (Finset.mem_coe.mpr hmem)
        have huA_ins := Set.unit_mono F (Finset.coe_subset.mpr (Finset.subset_insert v S)) hA_unit
        exact (Set.mem_unit_iff _ F).mp
          (Subgroup.mul_mem _ (Subgroup.mul_mem _ huΔ_ins (Subgroup.inv_mem _ hβ_unit))
            (Subgroup.inv_mem _ huA_ins)) w hw_ins
    have h1sub_eq : (1 : F) - ((q * uβ : Fˣ) : F) = ((uB * uA⁻¹ : Fˣ) : F) := by
      have hqβ : ((q * uβ : Fˣ) : F) = ((uΔ * uA⁻¹ : Fˣ) : F) := by
        congr 1
        dsimp only [q]
        rw [mul_right_comm uΔ uβ⁻¹ uA⁻¹, inv_mul_cancel_right]
      have hA_ne : algebraMap (𝓞 F) F A ≠ 0 := uA.ne_zero
      rw [hqβ]
      change (1 : F) - algebraMap (𝓞 F) F (A - B) * (algebraMap (𝓞 F) F A)⁻¹ =
        algebraMap (𝓞 F) F B * (algebraMap (𝓞 F) F A)⁻¹
      rw [map_sub]
      field_simp [hA_ne]
      ring
    have h1sub_ne : (1 : F) - ((q * uβ : Fˣ) : F) ≠ 0 := h1sub_eq ▸ (uB * uA⁻¹).ne_zero
    have hmk_eq : Units.mk0 ((1 : F) - ((q * uβ : Fˣ) : F)) h1sub_ne = uB * uA⁻¹ :=
      Units.ext h1sub_eq
    have hstein : TauCeti.milnorSymbolTwo F (q * uβ) (uB * uA⁻¹) = 0 := by
      rw [← hmk_eq]
      exact TauCeti.milnorSymbolTwo_steinberg F (q * uβ) h1sub_ne
    rw [TauCeti.milnorSymbolTwo_mul_left] at hstein
    rw [milnorSym2_symm uβ (uB * uA⁻¹), eq_neg_of_add_eq_zero_right hstein, neg_neg]
    exact AddSubgroup.subset_closure
      ⟨⟨q, hqS⟩, ⟨uB * uA⁻¹, Subgroup.mul_mem _ hB_unit (Subgroup.inv_mem _ hA_unit)⟩, rfl⟩
private theorem exists_fracNumDen (F : Type u) [Field F] [NumberField F] :
    ∃ (numOf denOf : Fˣ → 𝓞 F), ∀ x : Fˣ, numOf x ≠ 0 ∧ denOf x ≠ 0 ∧
      (x : F) = algebraMap (𝓞 F) F (numOf x) / algebraMap (𝓞 F) F (denOf x) := by
  have hall : ∀ x : Fˣ, ∃ n d : 𝓞 F, n ≠ 0 ∧ d ≠ 0 ∧
      (x : F) = algebraMap (𝓞 F) F n / algebraMap (𝓞 F) F d := fun x ↦ by
    obtain ⟨n, d, hd_mem, heq⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (x : F)
    have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd_mem
    have hn0 : n ≠ 0 := fun h0 ↦ x.ne_zero (by rw [← heq, h0, map_zero, zero_div])
    exact ⟨n, d, hn0, hd0, heq.symm⟩
  choose numOf denOf hspec using hall
  exact ⟨numOf, denOf, hspec⟩
private theorem pow_mul_const_lt {a K Q e : ℕ} (ha : a < Q) (hK : K ≤ Q ^ e) (hQ : 1 ≤ Q) :
    a * K < Q ^ (e + 1) :=
  (Nat.mul_le_mul_left a hK).trans_lt ((Nat.mul_lt_mul_of_pos_right ha (pow_pos hQ e)).trans_eq
    (by rw [pow_succ']))
private theorem prod_three_arch_bound {F : Type u} [Field F] [NumberField F]
    {a b c : 𝓞 F} {ka kb kc : ℕ} {φ : F →+* ℂ}
    (ha : ‖φ (algebraMap (𝓞 F) F a)‖ ≤ (ka : ℝ) * bassTateBasisBound F φ)
    (hb : ‖φ (algebraMap (𝓞 F) F b)‖ ≤ (kb : ℝ) * bassTateBasisBound F φ)
    (hc : ‖φ (algebraMap (𝓞 F) F c)‖ ≤ (kc : ℝ) * bassTateBasisBound F φ) :
    ‖φ (algebraMap (𝓞 F) F (a * b * c))‖ ≤
      ((ka * kb * kc : ℕ) : ℝ) * bassTateBasisBound F φ ^ 3 := by
  have hB0 : 0 ≤ bassTateBasisBound F φ := zero_le_one.trans (one_le_bassTateBasisBound F φ)
  rw [map_mul, map_mul, map_mul, map_mul, norm_mul, norm_mul]
  have h12 := mul_le_mul ha hb (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hB0)
  have h123 := mul_le_mul h12 hc (norm_nonneg _)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) (mul_nonneg (Nat.cast_nonneg _) hB0))
  push_cast
  linarith
private theorem exists_thueLift_for_prime
    {F : Type u} [Field F] [NumberField F] [DecidableEq (HeightOneSpectrum (𝓞 F))]
    {S : Finset (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)}
    (hQ_gt_Q0 : bassTatePrimeBound F < v.asIdeal.absNorm)
    (hS_low : primeNormFinset F (v.asIdeal.absNorm - 1) ⊆ S)
    {β_v : 𝓞 F} (hβv0 : β_v ≠ 0) (hvβ : v.intValuation β_v = WithZero.exp (-1 : ℤ))
    (hβv_ins : intUnit hβv0 ∈
      ((insert v S : Finset (HeightOneSpectrum (𝓞 F))) : Set (HeightOneSpectrum (𝓞 F))).unit F) :
    ∃ thueLift : (𝓞 F ⧸ v.asIdeal)ˣ → TauCeti.MilnorKGroup F 2,
      thueLift 1 ∈ sUnitSymbolSubgroup F S ∧ (∀ u₁ u₂ : (𝓞 F ⧸ v.asIdeal)ˣ,
        thueLift (u₁ * u₂) - thueLift u₁ - thueLift u₂ ∈ sUnitSymbolSubgroup F S) ∧
      (∀ (z : 𝓞 F) (hz : z ∉ v.asIdeal),
        intUnit (notMem_ne_zero hz) ∈ (S : Set (HeightOneSpectrum (𝓞 F))).unit F → ∀ K : ℕ, 1 ≤ K →
          4 ^ Module.finrank ℚ F * K ^ (2 * Module.finrank ℚ F) * bassTateIntConst F ^ 6 <
            v.asIdeal.absNorm ^ 3 →
          (∀ φ : F →+* ℂ, ‖φ (algebraMap (𝓞 F) F z)‖ ≤ (K : ℝ) * bassTateBasisBound F φ) →
          TauCeti.milnorSymbolTwo F (intUnit (notMem_ne_zero hz)) (intUnit hβv0) -
            thueLift (primeTameSymbol (𝓞 F) F v (intUnit (notMem_ne_zero hz)) (intUnit hβv0)) ∈
              sUnitSymbolSubgroup F S) ∧ (∀ u : (𝓞 F ⧸ v.asIdeal)ˣ, primeResidueUnitsEquiv (𝓞 F) v
          (Additive.toMul (heightOneTameHom (𝓞 F) F v (thueLift u))) = u) := by
  let Q := v.asIdeal.absNorm
  let d := Module.finrank ℚ F
  have hQ2 : 2 ≤ Q := (absNorm_eq_natCard_quotient F v).2
  have hC_lt : 4 ^ d * bassTateIntConst F ^ 6 < Q :=
    (Nat.le_add_right (4 ^ d * bassTateIntConst F ^ 6) 2).trans_lt hQ_gt_Q0
  have hex_thue : ∃ (xOf yOf : (𝓞 F ⧸ v.asIdeal)ˣ → 𝓞 F) (kOf : (𝓞 F ⧸ v.asIdeal)ˣ → ℕ),
      ∀ u : (𝓞 F ⧸ v.asIdeal)ˣ, xOf u ∉ v.asIdeal ∧ yOf u ∉ v.asIdeal ∧
        Ideal.Quotient.mk v.asIdeal (xOf u) =
          (u : 𝓞 F ⧸ v.asIdeal) * Ideal.Quotient.mk v.asIdeal (yOf u) ∧
        1 ≤ kOf u ∧ (kOf u) ^ (2 * d) ≤ Q ∧ (Algebra.norm ℤ (xOf u)).natAbs < Q ∧
        (Algebra.norm ℤ (yOf u)).natAbs < Q ∧ ∀ φ : F →+* ℂ,
          ‖φ (algebraMap (𝓞 F) F (xOf u))‖ ≤ (kOf u : ℝ) * bassTateBasisBound F φ ∧
          ‖φ (algebraMap (𝓞 F) F (yOf u))‖ ≤ (kOf u : ℝ) * bassTateBasisBound F φ := by
    choose x y k h using exists_thue_sqrtNorm_pair_aux F v hQ_gt_Q0
    exact ⟨x, y, k, h⟩
  obtain ⟨xOf, yOf, kOf, hthue_spec⟩ := hex_thue
  have hx_not (u) : xOf u ∉ v.asIdeal := (hthue_spec u).1
  have hy_not (u) : yOf u ∉ v.asIdeal := (hthue_spec u).2.1
  have hcong_u (u) := (hthue_spec u).2.2.1
  have hk_pow (u) : (kOf u) ^ (2 * d) ≤ Q := (hthue_spec u).2.2.2.2.1
  have hφ_u (u) := (hthue_spec u).2.2.2.2.2.2.2
  have hx_unit (u) : intUnit (notMem_ne_zero (hx_not u)) ∈
      (S : Set (HeightOneSpectrum (𝓞 F))).unit F := by
    have hNx : (Algebra.norm ℤ (xOf u)).natAbs ≤ Q - 1 := by
      have hlt : (Algebra.norm ℤ (xOf u)).natAbs < Q := (hthue_spec u).2.2.2.2.2.1
      omega
    exact intUnit_mem_unit_of_norm_le hS_low _ hNx
  have hy_unit (u) : intUnit (notMem_ne_zero (hy_not u)) ∈
      (S : Set (HeightOneSpectrum (𝓞 F))).unit F := by
    have hNy : (Algebra.norm ℤ (yOf u)).natAbs ≤ Q - 1 := by
      have hlt : (Algebra.norm ℤ (yOf u)).natAbs < Q := (hthue_spec u).2.2.2.2.2.2.1
      omega
    exact intUnit_mem_unit_of_norm_le hS_low _ hNy
  let uβ := intUnit hβv0
  let uxOf (u : (𝓞 F ⧸ v.asIdeal)ˣ) : Fˣ := intUnit (notMem_ne_zero (hx_not u))
  let uyOf (u : (𝓞 F ⧸ v.asIdeal)ˣ) : Fˣ := intUnit (notMem_ne_zero (hy_not u))
  let thueLift (u : (𝓞 F ⧸ v.asIdeal)ˣ) : TauCeti.MilnorKGroup F 2 :=
    TauCeti.milnorSymbolTwo F (uxOf u * (uyOf u)⁻¹) uβ
  have hnorm_sub_lt_Q2 : ∀ (A B : 𝓞 F) (K : ℕ),
      4 ^ d * K ^ (2 * d) * bassTateIntConst F ^ 6 < Q ^ 4 →
      (∀ φ : F →+* ℂ, ‖φ (algebraMap (𝓞 F) F A)‖ ≤ (K : ℝ) * bassTateBasisBound F φ ^ 3 ∧
        ‖φ (algebraMap (𝓞 F) F B)‖ ≤ (K : ℝ) * bassTateBasisBound F φ ^ 3) →
      (Algebra.norm ℤ (A - B)).natAbs < Q ^ 2 := fun A B K hK hAB ↦ by
    have hφ_diff : ∀ φ : F →+* ℂ,
        ‖φ (algebraMap (𝓞 F) F (A - B))‖ ≤ (2 * (K : ℝ)) * bassTateBasisBound F φ ^ 3 := fun φ ↦ by
      rw [map_sub, map_sub]
      have htri := norm_sub_le (φ (algebraMap (𝓞 F) F A)) (φ (algebraMap (𝓞 F) F B))
      obtain ⟨hAφ, hBφ⟩ := hAB φ
      linarith
    have hN_real := natAbs_norm_le_of_embedding_mul_bound (x := A - B) (R := 2 * (K : ℝ))
      (e := 3) hφ_diff
    obtain ⟨_, hC_lt_r⟩ := bassTateFieldConst_lt_intConst F
    have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hN_real 2
    have h2 : ((2 * (K : ℝ)) ^ d * bassTateFieldConst F ^ 3) ^ 2 =
        (4 : ℝ) ^ d * (K : ℝ) ^ (2 * d) * bassTateFieldConst F ^ 6 := by
      have h24 : ((2 : ℝ) ^ d) ^ 2 = (4 : ℝ) ^ d := by
        rw [← pow_mul, mul_comm d 2, pow_mul]
        norm_num
      have hK2 : ((K : ℝ) ^ d) ^ 2 = (K : ℝ) ^ (2 * d) := by rw [← pow_mul, mul_comm d 2]
      rw [mul_pow, mul_pow, mul_pow, h24, hK2, ← pow_mul]
    have h3 := pow_le_pow_left₀ (zero_le_one.trans (one_le_bassTateFieldConst F)) hC_lt_r.le 6
    have hsq_real : (((Algebra.norm ℤ (A - B)).natAbs : ℝ)) ^ 2 ≤
        (4 : ℝ) ^ d * (K : ℝ) ^ (2 * d) * (bassTateIntConst F : ℝ) ^ 6 :=
      h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3
        (mul_nonneg (pow_nonneg (by norm_num) d) (pow_nonneg (Nat.cast_nonneg K) _)))
    have hsq_nat : ((Algebra.norm ℤ (A - B)).natAbs) ^ 2 ≤
        4 ^ d * K ^ (2 * d) * bassTateIntConst F ^ 6 := by exact_mod_cast hsq_real
    have hlt4 : ((Algebra.norm ℤ (A - B)).natAbs) ^ 2 < (Q ^ 2) ^ 2 :=
      (lt_of_le_of_lt hsq_nat hK).trans_eq (by ring)
    nlinarith
  have h1φ_bound : ∀ φ : F →+* ℂ,
      ‖φ (algebraMap (𝓞 F) F 1)‖ ≤ ((1 : ℕ) : ℝ) * bassTateBasisBound F φ :=
    fun φ ↦ by
      rw [map_one, map_one, norm_one, Nat.cast_one, one_mul]
      exact one_le_bassTateBasisBound F φ
  refine ⟨thueLift, ?_, ?_, ?_, ?_⟩
  · have hcong1 : Ideal.Quotient.mk v.asIdeal (yOf 1) = Ideal.Quotient.mk v.asIdeal (xOf 1) := by
      simpa using (hcong_u 1).symm
    have hK4 : 4 ^ d * (kOf 1) ^ (2 * d) * bassTateIntConst F ^ 6 < Q ^ 4 := by
      have h2 := pow_mul_const_lt hC_lt (e := 1) (by simpa using hk_pow 1) (by omega)
      exact (show 4 ^ d * (kOf 1) ^ (2 * d) * bassTateIntConst F ^ 6 = _ by ring).trans_lt
        (h2.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))
    have hAB : ∀ φ : F →+* ℂ,
        ‖φ (algebraMap (𝓞 F) F (yOf 1))‖ ≤ (kOf 1 : ℝ) * bassTateBasisBound F φ ^ 3 ∧
        ‖φ (algebraMap (𝓞 F) F (xOf 1))‖ ≤ (kOf 1 : ℝ) * bassTateBasisBound F φ ^ 3 := fun φ ↦ by
      have hy3 := prod_three_arch_bound (h1φ_bound φ) (h1φ_bound φ) (hφ_u 1 φ).2
      have hx3 := prod_three_arch_bound (h1φ_bound φ) (h1φ_bound φ) (hφ_u 1 φ).1
      simpa using And.intro hy3 hx3
    exact steinberg_ratio_symbol_mem_sUnitSymbolSubgroup hS_low hβv0 hvβ hβv_ins
      (hy_not 1) (hx_not 1) (hy_unit 1) (hx_unit 1) hcong1
      (hnorm_sub_lt_Q2 (yOf 1) (xOf 1) (kOf 1) hK4 hAB)
  · intro u₁ u₂
    let A := xOf u₁ * xOf u₂ * yOf (u₁ * u₂)
    let B := xOf (u₁ * u₂) * yOf u₁ * yOf u₂
    have hA_not : A ∉ v.asIdeal := fun hmem ↦ (v.isPrime.mem_or_mem hmem).elim
        (fun h12 ↦ (v.isPrime.mem_or_mem h12).elim (hx_not u₁) (hx_not u₂)) (hy_not (u₁ * u₂))
    have hB_not : B ∉ v.asIdeal := fun hmem ↦ (v.isPrime.mem_or_mem hmem).elim
        (fun h12 ↦ (v.isPrime.mem_or_mem h12).elim (hx_not (u₁ * u₂)) (hy_not u₁)) (hy_not u₂)
    have hA_ueq : intUnit (notMem_ne_zero hA_not) = uxOf u₁ * uxOf u₂ * uyOf (u₁ * u₂) :=
      Units.ext (by simp [A, uxOf, uyOf, intUnit, map_mul])
    have hB_ueq : intUnit (notMem_ne_zero hB_not) = uxOf (u₁ * u₂) * uyOf u₁ * uyOf u₂ :=
      Units.ext (by simp [B, uxOf, uyOf, intUnit, map_mul])
    have hA_unit : intUnit (notMem_ne_zero hA_not) ∈ (S : Set (HeightOneSpectrum (𝓞 F))).unit F :=
      hA_ueq ▸ Subgroup.mul_mem _ (Subgroup.mul_mem _ (hx_unit u₁) (hx_unit u₂)) (hy_unit (u₁ * u₂))
    have hB_unit : intUnit (notMem_ne_zero hB_not) ∈ (S : Set (HeightOneSpectrum (𝓞 F))).unit F :=
      hB_ueq ▸ Subgroup.mul_mem _ (Subgroup.mul_mem _ (hx_unit (u₁ * u₂)) (hy_unit u₁)) (hy_unit u₂)
    have hcong : Ideal.Quotient.mk v.asIdeal A = Ideal.Quotient.mk v.asIdeal B := by
      dsimp only [A, B]
      rw [map_mul, map_mul, map_mul, map_mul, hcong_u u₁, hcong_u u₂, hcong_u (u₁ * u₂),
        Units.val_mul]
      ring
    let K := kOf u₁ * kOf u₂ * kOf (u₁ * u₂)
    have hK4 : 4 ^ d * K ^ (2 * d) * bassTateIntConst F ^ 6 < Q ^ 4 := by
      have hK_pow : K ^ (2 * d) ≤ Q ^ 3 := by
        dsimp only [K]
        rw [mul_pow, mul_pow, show Q ^ 3 = Q * Q * Q by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul (hk_pow u₁) (hk_pow u₂)) (hk_pow (u₁ * u₂))
      exact (show 4 ^ d * K ^ (2 * d) * bassTateIntConst F ^ 6 = _ by ring).trans_lt
        (pow_mul_const_lt hC_lt hK_pow (by omega))
    have hAB : ∀ φ : F →+* ℂ, ‖φ (algebraMap (𝓞 F) F A)‖ ≤ (K : ℝ) * bassTateBasisBound F φ ^ 3 ∧
        ‖φ (algebraMap (𝓞 F) F B)‖ ≤ (K : ℝ) * bassTateBasisBound F φ ^ 3 := fun φ ↦ by
      have hA3 := prod_three_arch_bound (hφ_u u₁ φ).1 (hφ_u u₂ φ).1 (hφ_u (u₁ * u₂) φ).2
      have hB3 := prod_three_arch_bound (hφ_u (u₁ * u₂) φ).1 (hφ_u u₁ φ).2 (hφ_u u₂ φ).2
      have hK_comm : kOf (u₁ * u₂) * kOf u₁ * kOf u₂ = K := by
        dsimp only [K]
        ring
      rw [hK_comm] at hB3
      exact ⟨hA3, hB3⟩
    have hmem := steinberg_ratio_symbol_mem_sUnitSymbolSubgroup hS_low hβv0 hvβ hβv_ins
      hA_not hB_not hA_unit hB_unit hcong (hnorm_sub_lt_Q2 A B K hK4 hAB)
    have hratio_eq : intUnit (notMem_ne_zero hB_not) * (intUnit (notMem_ne_zero hA_not))⁻¹ =
        (uxOf (u₁ * u₂) * (uyOf (u₁ * u₂))⁻¹) *
          (uxOf u₁ * (uyOf u₁)⁻¹)⁻¹ * (uxOf u₂ * (uyOf u₂)⁻¹)⁻¹ := by
      rw [hA_ueq, hB_ueq]
      simp only [mul_inv_rev, inv_inv]
      ac_rfl
    change TauCeti.milnorSymbolTwo F
      (intUnit (notMem_ne_zero hB_not) * (intUnit (notMem_ne_zero hA_not))⁻¹) uβ ∈ _ at hmem
    rw [hratio_eq, TauCeti.milnorSymbolTwo_mul_left, TauCeti.milnorSymbolTwo_mul_left,
      milnorSym2_inv_left, milnorSym2_inv_left, ← sub_eq_add_neg, ← sub_eq_add_neg] at hmem
    exact hmem
  · intro z hz hz_unit K hK1 hK3 hzφ
    let u := residueUnitOfNotMem (𝓞 F) v hz
    have hρz : primeTameSymbol (𝓞 F) F v (intUnit (notMem_ne_zero hz)) uβ = u :=
      primeTameSymbol_notMem_uniformizer (𝓞 F) F v hz hvβ _ _
    let A := xOf u
    let B := z * yOf u
    have hA_not : A ∉ v.asIdeal := hx_not u
    have hB_not : B ∉ v.asIdeal := fun hmem ↦ (v.isPrime.mem_or_mem hmem).elim hz (hy_not u)
    have hB_ueq : intUnit (notMem_ne_zero hB_not) = intUnit (notMem_ne_zero hz) * uyOf u :=
      Units.ext (by simp [B, uyOf, intUnit, map_mul])
    have hB_unit : intUnit (notMem_ne_zero hB_not) ∈ (S : Set (HeightOneSpectrum (𝓞 F))).unit F :=
      hB_ueq ▸ Subgroup.mul_mem _ hz_unit (hy_unit u)
    have hcong : Ideal.Quotient.mk v.asIdeal A = Ideal.Quotient.mk v.asIdeal B := by
      dsimp only [A, B]
      rw [map_mul, hcong_u u, coe_residueUnitOfNotMem]
    let K' := K * kOf u
    have hK4 : 4 ^ d * K' ^ (2 * d) * bassTateIntConst F ^ 6 < Q ^ 4 := by
      dsimp only [K']
      rw [mul_pow]
      exact (show 4 ^ d * (K ^ (2 * d) * (kOf u) ^ (2 * d)) * bassTateIntConst F ^ 6 =
        (4 ^ d * K ^ (2 * d) * bassTateIntConst F ^ 6) * (kOf u) ^ (2 * d) by ring).trans_lt
        ((Nat.mul_le_mul_left _ (hk_pow u)).trans_lt
          ((Nat.mul_lt_mul_of_pos_right hK3 (by omega)).trans_eq (by ring)))
    have hAB : ∀ φ : F →+* ℂ, ‖φ (algebraMap (𝓞 F) F A)‖ ≤ (K' : ℝ) * bassTateBasisBound F φ ^ 3 ∧
        ‖φ (algebraMap (𝓞 F) F B)‖ ≤ (K' : ℝ) * bassTateBasisBound F φ ^ 3 := fun φ ↦ by
      have hKφ : ‖φ (algebraMap (𝓞 F) F 1)‖ ≤ (K : ℝ) * bassTateBasisBound F φ := by
        rw [map_one, map_one, norm_one]
        have hK1_r : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
        have hB1 := one_le_bassTateBasisBound F φ
        nlinarith
      have hA_mul := prod_three_arch_bound hKφ (h1φ_bound φ) (hφ_u u φ).1
      have hB_mul := prod_three_arch_bound (hzφ φ) (hφ_u u φ).2 (h1φ_bound φ)
      simpa [A, B, K'] using And.intro hA_mul hB_mul
    have hmem := steinberg_ratio_symbol_mem_sUnitSymbolSubgroup hS_low hβv0 hvβ hβv_ins
      hA_not hB_not (hx_unit u) hB_unit hcong (hnorm_sub_lt_Q2 A B K' hK4 hAB)
    have hratio_eq : intUnit (notMem_ne_zero hB_not) * (intUnit (notMem_ne_zero hA_not))⁻¹ =
        intUnit (notMem_ne_zero hz) * (uxOf u * (uyOf u)⁻¹)⁻¹ := by
      rw [hB_ueq]
      simp only [mul_inv_rev, inv_inv]
      ac_rfl
    change TauCeti.milnorSymbolTwo F
      (intUnit (notMem_ne_zero hB_not) * (intUnit (notMem_ne_zero hA_not))⁻¹) uβ ∈ _ at hmem
    rw [hρz]
    rw [hratio_eq, TauCeti.milnorSymbolTwo_mul_left, milnorSym2_inv_left, ← sub_eq_add_neg] at hmem
    exact hmem
  · intro u
    dsimp only [thueLift]
    rw [heightOneTameHom_milnorSymbolTwo, toMul_ofMul,
      ← primeTameSymbol_def, primeTameSymbol_mul_left, primeTameSymbol_inv_left]
    dsimp only [uxOf, uyOf, uβ, intUnit]
    rw [primeTameSymbol_notMem_uniformizer (𝓞 F) F v (hx_not u) hvβ _ _,
      primeTameSymbol_notMem_uniformizer (𝓞 F) F v (hy_not u) hvβ _ _]
    ext
    rw [Units.val_mul, coe_residueUnitOfNotMem, hcong_u u, mul_assoc]
    have hy_inv : Ideal.Quotient.mk v.asIdeal (yOf u) *
        (((residueUnitOfNotMem (𝓞 F) v (hy_not u))⁻¹ :
          (𝓞 F ⧸ v.asIdeal)ˣ) : 𝓞 F ⧸ v.asIdeal) = 1 := by
      rw [← coe_residueUnitOfNotMem (𝓞 F) v (hy_not u), ← Units.val_mul,
        mul_inv_cancel, Units.val_one]
    rw [hy_inv, mul_one]
private theorem sUnitSymbolSubgroup_insert_inf_tameKernel_le
    {F : Type u} [Field F] [NumberField F] [DecidableEq (HeightOneSpectrum (𝓞 F))]
    {G₀ : Finset
      ((primeNormFinset F (bassTatePrimeBound F) : Set (HeightOneSpectrum (𝓞 F))).unit F)}
    (hG₀ : Submonoid.closure
      (G₀ : Set ((primeNormFinset F (bassTatePrimeBound F) : Set (HeightOneSpectrum (𝓞 F))).unit F))
      = ⊤) (numOf denOf : Fˣ → 𝓞 F) (hfrac : ∀ x : Fˣ, numOf x ≠ 0 ∧ denOf x ≠ 0 ∧
      (x : F) = algebraMap (𝓞 F) F (numOf x) / algebraMap (𝓞 F) F (denOf x))
    {R M₀ : ℕ} (hR1 : 1 ≤ R) (hQ0_le : bassTatePrimeBound F ≤ M₀)
    (hR_le : 4 ^ Module.finrank ℚ F * R ^ (2 * Module.finrank ℚ F) *
      bassTateIntConst F ^ 6 + 2 ≤ M₀) (hN_le : ∀ g ∈ G₀, (Algebra.norm ℤ (numOf g.1)).natAbs ≤ M₀ ∧
      (Algebra.norm ℤ (denOf g.1)).natAbs ≤ M₀) (hArch_le : ∀ g ∈ G₀, ∀ φ : F →+* ℂ,
      ‖φ (algebraMap (𝓞 F) F (numOf g.1))‖ ≤ (R : ℝ) * bassTateBasisBound F φ ∧
      ‖φ (algebraMap (𝓞 F) F (denOf g.1))‖ ≤ (R : ℝ) * bassTateBasisBound F φ)
    {S : Finset (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)}
    (hS_base : primeNormFinset F M₀ ⊆ S) (hS_low : primeNormFinset F (v.asIdeal.absNorm - 1) ⊆ S)
    (hS_top : S ⊆ primeNormFinset F v.asIdeal.absNorm) (hvS : v ∉ S) :
    sUnitSymbolSubgroup F (insert v S) ⊓ tameKernel (𝓞 F) F (S : Set (HeightOneSpectrum (𝓞 F))) ≤
      sUnitSymbolSubgroup F S := by
  let Q := v.asIdeal.absNorm
  let d := Module.finrank ℚ F
  let S₀ := primeNormFinset F (bassTatePrimeBound F)
  have hQ2 : 2 ≤ Q := (absNorm_eq_natCard_quotient F v).2
  have hQ_gt_M0 : M₀ < Q := by
    by_contra hle
    exact hvS (hS_base (mem_primeNormFinset_iff.mpr (not_lt.mp hle)))
  have hQ_gt_Q0 : bassTatePrimeBound F < Q := lt_of_le_of_lt hQ0_le hQ_gt_M0
  have hC_lt : 4 ^ d * bassTateIntConst F ^ 6 < Q :=
    (Nat.le_add_right (4 ^ d * bassTateIntConst F ^ 6) 2).trans_lt hQ_gt_Q0
  have hex_unif : ∃ (unifβ : ∀ w : HeightOneSpectrum (𝓞 F),
        bassTatePrimeBound F < w.asIdeal.absNorm → 𝓞 F)
      (unifM : ∀ w : HeightOneSpectrum (𝓞 F), bassTatePrimeBound F < w.asIdeal.absNorm → ℕ),
      ∀ w hw, unifβ w hw ≠ 0 ∧ 1 ≤ unifM w hw ∧
        (unifM w hw) ^ Module.finrank ℚ F ≤ w.asIdeal.absNorm ∧
        w.intValuation (unifβ w hw) = WithZero.exp (-1 : ℤ) ∧ (∀ φ : F →+* ℂ,
          ‖φ (algebraMap (𝓞 F) F (unifβ w hw))‖ ≤ (unifM w hw : ℝ) * bassTateBasisBound F φ) ∧
        ∀ u : HeightOneSpectrum (𝓞 F), u ≠ w → unifβ w hw ∈ u.asIdeal →
          u.asIdeal.absNorm ≤ bassTatePrimeBound F := by
    choose b m h using exists_minkowski_prime_uniformizer_aux F
    exact ⟨b, m, h⟩
  obtain ⟨unifβ, unifM, hunif_spec⟩ := hex_unif
  let β_v := unifβ v hQ_gt_Q0
  have hβv0 : β_v ≠ 0 := (hunif_spec v hQ_gt_Q0).1
  have hvβ : v.intValuation β_v = WithZero.exp (-1 : ℤ) := (hunif_spec v hQ_gt_Q0).2.2.2.1
  have hS₀_le_S : S₀ ⊆ S := (primeNormFinset_mono F hQ0_le).trans hS_base
  have hβv_ins := intUnit_uniformizer_mem_insert_unit hS₀_le_S hβv0
    (hunif_spec v hQ_gt_Q0).2.2.2.2.2
  let uβ := intUnit hβv0
  obtain ⟨thueLift, hthue_one, hthue_mul, hgen_single, heval_u⟩ :=
    exists_thueLift_for_prime hQ_gt_Q0 hS_low hβv0 hvβ hβv_ins
  let ρ : Fˣ →* (𝓞 F ⧸ v.asIdeal)ˣ :=
    { toFun := fun a ↦ primeTameSymbol (𝓞 F) F v a uβ
      map_one' := primeTameSymbol_one_left (𝓞 F) F v uβ
      map_mul' := fun a₁ a₂ ↦ primeTameSymbol_mul_left (𝓞 F) F v a₁ a₂ uβ }
  let πS := QuotientAddGroup.mk' (sUnitSymbolSubgroup F S)
  let Φ : (𝓞 F ⧸ v.asIdeal)ˣ →*
      Multiplicative (TauCeti.MilnorKGroup F 2 ⧸ sUnitSymbolSubgroup F S) :=
    { toFun := fun u ↦ Multiplicative.ofAdd (πS (thueLift u))
      map_one' := by
        have h0 : πS (thueLift 1) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hthue_one
        rw [h0, ofAdd_zero]
      map_mul' := fun u₁ u₂ ↦ by
        rw [← ofAdd_add]
        congr 1
        have h0 : πS (thueLift (u₁ * u₂) - thueLift u₁ - thueLift u₂) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr (hthue_mul u₁ u₂)
        rw [map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add] at h0
        rw [h0, add_comm] }
  let Ψ : Fˣ →* Multiplicative (TauCeti.MilnorKGroup F 2 ⧸ sUnitSymbolSubgroup F S) :=
    { toFun := fun a ↦ Multiplicative.ofAdd (πS (TauCeti.milnorSymbolTwo F a uβ - thueLift (ρ a)))
      map_one' := by
        rw [milnorSym2_one_left, map_one, zero_sub, map_neg,
          show πS (thueLift 1) = 0 from (QuotientAddGroup.eq_zero_iff _).mpr hthue_one,
          neg_zero, ofAdd_zero]
      map_mul' := fun a₁ a₂ ↦ by
        rw [← ofAdd_add]
        congr 1
        have hmul_thue : πS (thueLift (ρ (a₁ * a₂))) =
            πS (thueLift (ρ a₁)) + πS (thueLift (ρ a₂)) := by
          rw [map_mul]
          exact Multiplicative.ofAdd.injective (Φ.map_mul (ρ a₁) (ρ a₂))
        rw [TauCeti.milnorSymbolTwo_mul_left, map_sub, map_add, hmul_thue, map_sub, map_sub]
        abel }
  let goodSub : Subgroup ((S : Set (HeightOneSpectrum (𝓞 F))).unit F) :=
    (Ψ.comp (Subgroup.subtype ((S : Set (HeightOneSpectrum (𝓞 F))).unit F))).ker
  have hnot_v : ∀ (z : 𝓞 F) (hz0 : z ≠ 0),
      intUnit hz0 ∈ (S : Set (HeightOneSpectrum (𝓞 F))).unit F → z ∉ v.asIdeal :=
    fun z hz0 hzS hzv ↦ by
      have hv1 := (Set.mem_unit_iff _ F).mp hzS v fun h ↦ hvS (Finset.mem_coe.mp h)
      change v.valuation F (algebraMap (𝓞 F) F z) = 1 at hv1
      rw [v.valuation_of_algebraMap, v.intValuation_eq_one_iff] at hv1
      exact hv1 hzv
  have hgood_top : goodSub = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro α
    let D : Finset (HeightOneSpectrum (𝓞 F)) := S \ S₀
    have hmem_gt : ∀ w ∈ D, bassTatePrimeBound F < w.asIdeal.absNorm := fun w hw ↦ by
      have hnot := (Finset.mem_sdiff.mp hw).2
      rw [mem_primeNormFinset_iff] at hnot
      omega
    have hβ_in_S : ∀ (w : HeightOneSpectrum (𝓞 F)) (hwD : w ∈ D),
        intUnit (hunif_spec w (hmem_gt w hwD)).1 ∈ (S : Set (HeightOneSpectrum (𝓞 F))).unit F :=
      fun w hwD ↦ Set.unit_mono F (Finset.coe_subset.mpr
          (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hwD).1, hS₀_le_S⟩))
        (intUnit_uniformizer_mem_insert_unit (Finset.Subset.refl S₀)
          (hunif_spec w (hmem_gt w hwD)).1 (hunif_spec w (hmem_gt w hwD)).2.2.2.2.2)
    have hβ_good : ∀ (w : HeightOneSpectrum (𝓞 F)) (hwD : w ∈ D),
        (⟨intUnit (hunif_spec w (hmem_gt w hwD)).1, hβ_in_S w hwD⟩ :
          (S : Set (HeightOneSpectrum (𝓞 F))).unit F) ∈ goodSub := fun w hwD ↦ by
      have hspec := hunif_spec w (hmem_gt w hwD)
      have hwS : w ∈ S := (Finset.mem_sdiff.mp hwD).1
      have hm2d : (unifM w (hmem_gt w hwD)) ^ (2 * d) ≤ Q ^ 2 := by
        rw [mul_comm 2 d, pow_mul]
        exact Nat.pow_le_pow_left (hspec.2.2.1.trans (mem_primeNormFinset_iff.mp (hS_top hwS))) 2
      have hm_pow : 4 ^ d * (unifM w (hmem_gt w hwD)) ^ (2 * d) * bassTateIntConst F ^ 6 < Q ^ 3 :=
        (show 4 ^ d * (unifM w (hmem_gt w hwD)) ^ (2 * d) * bassTateIntConst F ^ 6 = _ by
          ring).trans_lt (pow_mul_const_lt hC_lt hm2d (by omega))
      have hm := hgen_single (unifβ w (hmem_gt w hwD))
        (hnot_v _ hspec.1 (hβ_in_S w hwD)) (hβ_in_S w hwD) (unifM w (hmem_gt w hwD)) hspec.2.1
        hm_pow hspec.2.2.2.2.1
      exact Multiplicative.ofAdd.injective (congrArg Multiplicative.ofAdd
        ((QuotientAddGroup.eq_zero_iff _).mpr hm))
    let factor : (w : {w // w ∈ D}) → (S : Set (HeightOneSpectrum (𝓞 F))).unit F := fun w ↦
      ⟨intUnit (hunif_spec w.1 (hmem_gt w.1 w.2)).1, hβ_in_S w.1 w.2⟩ ^ (primeAddVal (𝓞 F) w.1 α.1)
    let prodFactor : (S : Set (HeightOneSpectrum (𝓞 F))).unit F := ∏ w : {w // w ∈ D}, factor w
    have hprod_H : prodFactor ∈ goodSub := Subgroup.prod_mem goodSub fun w _ ↦
      Subgroup.zpow_mem goodSub (hβ_good w.1 w.2) _
    let α₀ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F := α * prodFactor⁻¹
    have hα₀_S₀ : α₀.1 ∈ (S₀ : Set (HeightOneSpectrum (𝓞 F))).unit F := by
      rw [Set.mem_unit_iff]
      intro w hwS₀
      by_cases hwS : w ∈ S
      · have hwD : w ∈ D := Finset.mem_sdiff.mpr ⟨hwS, fun h ↦ hwS₀ (Finset.mem_coe.mpr h)⟩
        rw [← primeAddVal_eq_zero_iff_valuation_eq_one (𝓞 F)]
        have hhom : ∀ s : Finset {u // u ∈ D}, primeAddVal (𝓞 F) w ((∏ u ∈ s, factor u).1) =
              ∑ u ∈ s, primeAddVal (𝓞 F) w (factor u).1 := fun s ↦ by
          induction s using Finset.induction_on with
          | empty =>
            rw [Finset.prod_empty, Finset.sum_empty]
            exact primeAddVal_one (𝓞 F) w
          | @insert u s hu ih =>
            rw [Finset.prod_insert hu, Finset.sum_insert hu, Subgroup.coe_mul, primeAddVal_mul, ih]
        have hval_prod : primeAddVal (𝓞 F) w prodFactor.1 = primeAddVal (𝓞 F) w α.1 := by
          rw [hhom Finset.univ, Finset.sum_eq_single (⟨w, hwD⟩ : {u // u ∈ D})]
          · change primeAddVal (𝓞 F) w ((intUnit (hunif_spec w (hmem_gt w hwD)).1) ^
                (primeAddVal (𝓞 F) w α.1)) = _
            rw [primeAddVal_zpow]
            dsimp only [intUnit]
            rw [primeAddVal_uniformizer (𝓞 F) w (hunif_spec w (hmem_gt w hwD)).2.2.2.1 _, mul_one]
          · intro u _ huw
            have hu_ne : u.1 ≠ w := fun h ↦ huw (Subtype.ext h)
            change primeAddVal (𝓞 F) w ((intUnit (hunif_spec u.1 (hmem_gt u.1 u.2)).1) ^ _) = 0
            rw [primeAddVal_zpow]
            have hnot_mem : unifβ u.1 (hmem_gt u.1 u.2) ∉ w.asIdeal := fun hmem ↦
              hwS₀ (Finset.mem_coe.mpr (mem_primeNormFinset_iff.mpr
                ((hunif_spec u.1 (hmem_gt u.1 u.2)).2.2.2.2.2 w hu_ne.symm hmem)))
            dsimp only [intUnit]
            rw [primeAddVal_of_notMem (𝓞 F) w hnot_mem _, mul_zero]
          · exact fun h ↦ False.elim (h (Finset.mem_univ _))
        change primeAddVal (𝓞 F) w (α.1 * prodFactor.1⁻¹) = 0
        rw [primeAddVal_mul, primeAddVal_inv, hval_prod, add_neg_cancel]
      · exact (Set.mem_unit_iff _ F).mp α₀.2 w fun h ↦ hwS (Finset.mem_coe.mp h)
    let incl : (S₀ : Set (HeightOneSpectrum (𝓞 F))).unit F →*
        (S : Set (HeightOneSpectrum (𝓞 F))).unit F :=
      Subgroup.inclusion (Set.unit_mono F (Finset.coe_subset.mpr hS₀_le_S))
    have hα₀_mcl : (⟨α₀.1, hα₀_S₀⟩ : (S₀ : Set (HeightOneSpectrum (𝓞 F))).unit F) ∈
        Submonoid.closure (G₀ : Set ((S₀ : Set (HeightOneSpectrum (𝓞 F))).unit F)) := by
      rw [hG₀]
      exact Submonoid.mem_top _
    have hα₀_H : incl ⟨α₀.1, hα₀_S₀⟩ ∈ goodSub := by
      refine Submonoid.closure_induction (hx := hα₀_mcl) (fun g hg ↦ ?_) (by
          rw [map_one]
          exact goodSub.one_mem)
        (fun x y _ _ ihx ihy ↦ by
          rw [map_mul]
          exact goodSub.mul_mem ihx ihy)
      obtain ⟨hn0, hd0, hnd_eq⟩ := hfrac g.1
      obtain ⟨hp1_norm, hp2_norm⟩ := hN_le g hg
      have hnumS := intUnit_mem_unit_of_norm_le hS_base hn0 hp1_norm
      have hdenS := intUnit_mem_unit_of_norm_le hS_base hd0 hp2_norm
      have hR_pow : 4 ^ d * R ^ (2 * d) * bassTateIntConst F ^ 6 < Q ^ 3 := by
        dsimp only [Q, d] at *
        have hlt_Q : 4 ^ Module.finrank ℚ F * R ^ (2 * Module.finrank ℚ F) *
            bassTateIntConst F ^ 6 < v.asIdeal.absNorm := by omega
        have hQ3 : v.asIdeal.absNorm ≤ v.asIdeal.absNorm ^ 3 := by
          simpa using Nat.pow_le_pow_right (show 1 ≤ v.asIdeal.absNorm by omega) (by omega : 1 ≤ 3)
        exact hlt_Q.trans_le hQ3
      have hm1 := hgen_single (numOf g.1) (hnot_v (numOf g.1) hn0 hnumS) hnumS R hR1 hR_pow
        fun φ ↦ (hArch_le g hg φ).1
      have hm2 := hgen_single (denOf g.1) (hnot_v (denOf g.1) hd0 hdenS) hdenS R hR1 hR_pow
        fun φ ↦ (hArch_le g hg φ).2
      have hnumH : (⟨intUnit hn0, hnumS⟩ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) ∈ goodSub :=
        Multiplicative.ofAdd.injective (congrArg Multiplicative.ofAdd
          ((QuotientAddGroup.eq_zero_iff _).mpr hm1))
      have hdenH : (⟨intUnit hd0, hdenS⟩ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) ∈ goodSub :=
        Multiplicative.ofAdd.injective (congrArg Multiplicative.ofAdd
          ((QuotientAddGroup.eq_zero_iff _).mpr hm2))
      have hg_eq : incl g = ⟨intUnit hn0, hnumS⟩ * (⟨intUnit hd0, hdenS⟩)⁻¹ := by
        ext
        change (g.1 : F) = algebraMap (𝓞 F) F (numOf g.1) * (algebraMap (𝓞 F) F (denOf g.1))⁻¹
        rw [← div_eq_mul_inv]
        exact hnd_eq
      rw [hg_eq]
      exact goodSub.mul_mem hnumH (goodSub.inv_mem hdenH)
    have hα_eq : α = incl ⟨α₀.1, hα₀_S₀⟩ * prodFactor :=
      Subtype.ext (Units.ext (congrArg Units.val (inv_mul_cancel_right α.1 prodFactor.1).symm))
    rw [hα_eq]
    exact goodSub.mul_mem hα₀_H hprod_H
  have hS_unit_good : ∀ α : Fˣ, α ∈ (S : Set (HeightOneSpectrum (𝓞 F))).unit F →
      πS (TauCeti.milnorSymbolTwo F α uβ) = πS (thueLift (ρ α)) := fun α hα ↦ by
    have hker : (⟨α, hα⟩ : (S : Set (HeightOneSpectrum (𝓞 F))).unit F) ∈ goodSub :=
      hgood_top ▸ Subgroup.mem_top _
    have h0 : πS (TauCeti.milnorSymbolTwo F α uβ - thueLift (ρ α)) = 0 :=
      Multiplicative.ofAdd.injective hker
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  have h_ins_decomp : ∀ γ : Fˣ,
      γ ∈ ((insert v S : Finset (HeightOneSpectrum (𝓞 F))) : Set (HeightOneSpectrum (𝓞 F))).unit F →
      ∃ α₀ : Fˣ, α₀ ∈ (S : Set (HeightOneSpectrum (𝓞 F))).unit F ∧ ∃ n : ℤ, γ = α₀ * uβ ^ n :=
    fun γ hγ ↦ by
      let n := primeAddVal (𝓞 F) v γ
      refine ⟨γ * (uβ ^ n)⁻¹, ?_, n, (inv_mul_cancel_right γ (uβ ^ n)).symm⟩
      rw [Set.mem_unit_iff]
      intro w hwS
      by_cases hwv : w = v
      · subst hwv
        rw [← primeAddVal_eq_zero_iff_valuation_eq_one (𝓞 F), primeAddVal_mul, primeAddVal_inv,
          primeAddVal_zpow]
        dsimp only [uβ, intUnit]
        rw [primeAddVal_uniformizer (𝓞 F) w hvβ _, mul_one, add_neg_cancel]
      · have hw_ins : w ∉
            ((insert v S : Finset (HeightOneSpectrum (𝓞 F))) : Set (HeightOneSpectrum (𝓞 F))) :=
          fun h ↦ by
            rcases Finset.mem_insert.mp (Finset.mem_coe.mp h) with rfl | hm
            · exact hwv rfl
            · exact hwS (Finset.mem_coe.mpr hm)
        exact (Set.mem_unit_iff _ F).mp
          (Subgroup.mul_mem _ hγ (Subgroup.inv_mem _ (Subgroup.zpow_mem _ hβv_ins n))) w hw_ins
  have hneg1_S : (-1 : Fˣ) ∈ (S : Set (HeightOneSpectrum (𝓞 F))).unit F := by
    rw [Set.mem_unit_iff]
    intro w _
    rw [← primeAddVal_eq_zero_iff_valuation_eq_one (𝓞 F)]
    exact primeAddVal_neg_one (𝓞 F) w
  have hpure_in_range : ∀ a b : Fˣ,
      a ∈ ((insert v S : Finset (HeightOneSpectrum (𝓞 F))) : Set (HeightOneSpectrum (𝓞 F))).unit F →
      b ∈ ((insert v S : Finset (HeightOneSpectrum (𝓞 F))) : Set (HeightOneSpectrum (𝓞 F))).unit F →
      ∃ u : (𝓞 F ⧸ v.asIdeal)ˣ, πS (TauCeti.milnorSymbolTwo F a b) = πS (thueLift u) :=
    fun a b ha hb ↦ by
      obtain ⟨a₀, ha₀, n₁, rfl⟩ := h_ins_decomp a ha
      obtain ⟨b₀, hb₀, n₂, rfl⟩ := h_ins_decomp b hb
      let γ : Fˣ := a₀ ^ n₂ * b₀ ^ (-n₁) * (-1 : Fˣ) ^ (n₁ * n₂)
      have hγS : γ ∈ (S : Set (HeightOneSpectrum (𝓞 F))).unit F := Subgroup.mul_mem _
        (Subgroup.mul_mem _ (Subgroup.zpow_mem _ ha₀ n₂) (Subgroup.zpow_mem _ hb₀ (-n₁)))
        (Subgroup.zpow_mem _ hneg1_S (n₁ * n₂))
      refine ⟨ρ γ, ?_⟩
      have hπ_ab : πS (TauCeti.milnorSymbolTwo F a₀ b₀) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr
          (AddSubgroup.subset_closure ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, rfl⟩)
      have hexpand : TauCeti.milnorSymbolTwo F (a₀ * uβ ^ n₁) (b₀ * uβ ^ n₂) =
          TauCeti.milnorSymbolTwo F a₀ b₀ + TauCeti.milnorSymbolTwo F γ uβ := by
        dsimp only [γ]
        rw [TauCeti.milnorSymbolTwo_mul_left, TauCeti.milnorSymbolTwo_mul_right,
          TauCeti.milnorSymbolTwo_mul_right, milnorSym2_zpow_left, milnorSym2_zpow_right,
          milnorSym2_zpow_right, milnorSym2_zpow_left, milnorSym2_symm b₀ uβ, milnorSym2_self uβ,
          TauCeti.milnorSymbolTwo_mul_left, TauCeti.milnorSymbolTwo_mul_left,
          milnorSym2_zpow_left, milnorSym2_zpow_left, milnorSym2_zpow_left, smul_neg,
          neg_zsmul, smul_smul, mul_comm n₂ n₁]
        abel
      rw [hexpand, map_add, hπ_ab, zero_add]
      exact hS_unit_good γ hγS
  have hall_in_range : ∀ ξ ∈ sUnitSymbolSubgroup F (insert v S),
      ∃ u : (𝓞 F ⧸ v.asIdeal)ˣ, πS ξ = πS (thueLift u) := fun ξ hξ ↦ by
    rw [sUnitSymbolSubgroup_def] at hξ
    refine AddSubgroup.closure_induction (hx := hξ)
      (fun _ ⟨a, b, hab⟩ ↦ hab ▸ hpure_in_range a.1 b.1 a.2 b.2)
      ⟨1, (map_zero πS).trans ((QuotientAddGroup.eq_zero_iff _).mpr hthue_one).symm⟩
      (fun _ _ _ _ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ ↦ ⟨u₁ * u₂, by
        rw [map_add, hu₁, hu₂]
        exact (Multiplicative.ofAdd.injective (Φ.map_mul u₁ u₂)).symm⟩)
      (fun _ _ ⟨u, hu⟩ ↦ ⟨u⁻¹, by
        rw [map_neg, hu]
        exact (Multiplicative.ofAdd.injective (Φ.map_inv u)).symm⟩)
  rintro ξ ⟨hξ_ins, hξ_tame⟩
  obtain ⟨u, hu_eq⟩ := hall_in_range ξ hξ_ins
  have hdiff_S : ξ - thueLift u ∈ sUnitSymbolSubgroup F S :=
    (QuotientAddGroup.eq_zero_iff (ξ - thueLift u)).mp
      (show πS (ξ - thueLift u) = 0 by rw [map_sub, hu_eq, sub_self])
  have hSigma_le_tame : sUnitSymbolSubgroup F S ≤
      tameKernel (𝓞 F) F (S : Set (HeightOneSpectrum (𝓞 F))) := by
    rw [sUnitSymbolSubgroup_def, AddSubgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    exact milnorSymbolTwo_mem_tameKernel_of_mem_unit (𝓞 F) F a.2 b.2
  have hv_not_coe : v ∉ (S : Set (HeightOneSpectrum (𝓞 F))) := fun h ↦ hvS (Finset.mem_coe.mp h)
  have htame_ξ := (mem_tameKernel_iff (𝓞 F) F).mp hξ_tame v hv_not_coe
  have htame_diff := (mem_tameKernel_iff (𝓞 F) F).mp (hSigma_le_tame hdiff_S) v hv_not_coe
  have htame_thue : heightOneTameHom (𝓞 F) F v (thueLift u) = 0 := by
    rwa [map_sub, htame_ξ, zero_sub, neg_eq_zero] at htame_diff
  have hu1 : u = 1 := by
    have hev := heval_u u
    rw [htame_thue, toMul_zero, map_one] at hev
    exact hev.symm
  rw [hu1] at hdiff_S
  have hsum := (sUnitSymbolSubgroup F S).add_mem hdiff_S hthue_one
  rwa [sub_add_cancel] at hsum
private theorem unit_mem_primeNormFinset_of_le {F : Type u} [Field F] [NumberField F]
    {a : Fˣ} {M : ℕ} (hsup : ((finite_valuation_ne_one (𝓞 F) F a).toFinset.sup
      fun v ↦ v.asIdeal.absNorm) ≤ M) :
    a ∈ (primeNormFinset F M : Set (HeightOneSpectrum (𝓞 F))).unit F := by
  rw [Set.mem_unit_iff]
  intro v hv
  by_contra hne
  let sa := finite_valuation_ne_one (𝓞 F) F a
  have hmem : v ∈ sa.toFinset := sa.mem_toFinset.mpr hne
  have hle : v.asIdeal.absNorm ≤ M :=
    (Finset.le_sup (f := fun w : HeightOneSpectrum (𝓞 F) ↦ w.asIdeal.absNorm) hmem).trans hsup
  exact hv (Finset.mem_coe.mpr (mem_primeNormFinset_iff.mpr hle))
private theorem iSup_sUnitSymbolSubgroup_primeNormFinset (F : Type u) [Field F] [NumberField F] :
    (⨆ M : ℕ, sUnitSymbolSubgroup F (primeNormFinset F M)) = ⊤ := by
  refine addSubgroup_eq_top_of_milnorSymbolTwo_mem _ fun a b ↦ ?_
  let sa := finite_valuation_ne_one (𝓞 F) F a
  let sb := finite_valuation_ne_one (𝓞 F) F b
  let M : ℕ := max (sa.toFinset.sup fun v ↦ v.asIdeal.absNorm)
    (sb.toFinset.sup fun v ↦ v.asIdeal.absNorm)
  exact AddSubgroup.mem_iSup_of_mem M (AddSubgroup.subset_closure
    ⟨⟨a, unit_mem_primeNormFinset_of_le (le_max_left _ _)⟩,
     ⟨b, unit_mem_primeNormFinset_of_le (le_max_right _ _)⟩, rfl⟩)
/-- **Bass–Tate Tame-Kernel Stabilization Theorem**: over every number field $F$, there exists
$M_0 \ge 2$ such that `tameKernel (𝓞 F) F (primeNormFinset F M) = sUnitSymbolSubgroup F
(primeNormFinset F M)` for all $M \ge M_0$ (`\label{thm:skce-btfg-stabilization}`). -/
theorem exists_finset_tameKernel_eq_sUnitSymbolSubgroup (F : Type u) [Field F] [NumberField F] :
    ∃ M₀ : ℕ, 2 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M → tameKernel (𝓞 F) F
            (primeNormFinset F M : Set (HeightOneSpectrum (𝓞 F))) =
          sUnitSymbolSubgroup F (primeNormFinset F M) := by
  classical
  obtain ⟨numOf, denOf, hfrac⟩ := exists_fracNumDen F
  let S₀ := primeNormFinset F (bassTatePrimeBound F)
  let U₀ := (S₀ : Set (HeightOneSpectrum (𝓞 F))).unit F
  have _ : IsMulFG U₀ := Group.fg_iff_monoid_fg.mp inferInstance
  obtain ⟨T₀, hT₀, hT₀_fin⟩ := (Submonoid.fg_iff (⊤ : Submonoid U₀)).mp inferInstance
  let G₀ : Finset U₀ := hT₀_fin.toFinset
  have hG₀ : Submonoid.closure (G₀ : Set U₀) = ⊤ := by rwa [Set.Finite.coe_toFinset]
  let R : ℕ := 1 + G₀.sup fun g ↦ (Finset.univ : Finset (F →+* ℂ)).sup fun φ ↦
      max ⌈‖φ (algebraMap (𝓞 F) F (numOf g.1))‖⌉₊ ⌈‖φ (algebraMap (𝓞 F) F (denOf g.1))‖⌉₊
  let N_init : ℕ := G₀.sup fun g ↦
    max (Algebra.norm ℤ (numOf g.1)).natAbs (Algebra.norm ℤ (denOf g.1)).natAbs
  let M₀ : ℕ := max (bassTatePrimeBound F)
    (max N_init (4 ^ Module.finrank ℚ F * R ^ (2 * Module.finrank ℚ F) *
      bassTateIntConst F ^ 6 + 2))
  have hQ0_le : bassTatePrimeBound F ≤ M₀ := le_max_left _ _
  have hM0_ge2 : 2 ≤ M₀ := (two_le_bassTatePrimeBound F).trans hQ0_le
  have hR1 : 1 ≤ R := by omega
  have hR_le : 4 ^ Module.finrank ℚ F * R ^ (2 * Module.finrank ℚ F) *
      bassTateIntConst F ^ 6 + 2 ≤ M₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hN_le : ∀ g ∈ G₀, (Algebra.norm ℤ (numOf g.1)).natAbs ≤ M₀ ∧
      (Algebra.norm ℤ (denOf g.1)).natAbs ≤ M₀ := fun g hg ↦ by
    have hsup := Finset.le_sup (f := fun u : U₀ ↦
      max (Algebra.norm ℤ (numOf u.1)).natAbs (Algebra.norm ℤ (denOf u.1)).natAbs) hg
    have hN_M0 : N_init ≤ M₀ := le_trans (le_max_left _ _) (le_max_right _ _)
    exact ⟨(le_max_left _ _).trans (hsup.trans hN_M0), (le_max_right _ _).trans (hsup.trans hN_M0)⟩
  have hArch_le : ∀ g ∈ G₀, ∀ φ : F →+* ℂ,
      ‖φ (algebraMap (𝓞 F) F (numOf g.1))‖ ≤ (R : ℝ) * bassTateBasisBound F φ ∧
      ‖φ (algebraMap (𝓞 F) F (denOf g.1))‖ ≤ (R : ℝ) * bassTateBasisBound F φ :=
    fun g hg φ ↦ by
      have hsup_φ := Finset.le_sup (f := fun ψ : F →+* ℂ ↦
        max ⌈‖ψ (algebraMap (𝓞 F) F (numOf g.1))‖⌉₊
          ⌈‖ψ (algebraMap (𝓞 F) F (denOf g.1))‖⌉₊) (Finset.mem_univ φ)
      have hsup_g := Finset.le_sup (f := fun u : U₀ ↦ (Finset.univ : Finset (F →+* ℂ)).sup fun ψ ↦
          max ⌈‖ψ (algebraMap (𝓞 F) F (numOf u.1))‖⌉₊ ⌈‖ψ (algebraMap (𝓞 F) F (denOf u.1))‖⌉₊) hg
      have hc1 := (le_max_left _ _).trans (hsup_φ.trans hsup_g)
      have hc2 := (le_max_right _ _).trans (hsup_φ.trans hsup_g)
      have h1 : ⌈‖φ (algebraMap (𝓞 F) F (numOf g.1))‖⌉₊ ≤ R := by omega
      have h2 : ⌈‖φ (algebraMap (𝓞 F) F (denOf g.1))‖⌉₊ ≤ R := by omega
      have hB1 := one_le_bassTateBasisBound F φ
      have hr1 : ‖φ (algebraMap (𝓞 F) F (numOf g.1))‖ ≤ (R : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have hr2 : ‖φ (algebraMap (𝓞 F) F (denOf g.1))‖ ≤ (R : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast h2)
      exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨M₀, hM0_ge2, fun M hM ↦ le_antisymm ?_ ?_⟩
  · have hdescend : ∀ k : ℕ, sUnitSymbolSubgroup F (primeNormFinset F (M + k)) ⊓ tameKernel (𝓞 F) F
            (primeNormFinset F M : Set (HeightOneSpectrum (𝓞 F))) ≤
          sUnitSymbolSubgroup F (primeNormFinset F M) := by
      intro k
      induction k with
      | zero =>
        rw [Nat.add_zero]
        exact inf_le_left
      | succ k ih =>
        let Q := M + k + 1
        let Slow := primeNormFinset F (M + k)
        let PQ := primeNormFinset F Q \ Slow
        have hstep_finset : ∀ E : Finset (HeightOneSpectrum (𝓞 F)), E ⊆ PQ →
            sUnitSymbolSubgroup F (Slow ∪ E) ⊓ tameKernel (𝓞 F) F
                (primeNormFinset F M : Set (HeightOneSpectrum (𝓞 F))) ≤
              sUnitSymbolSubgroup F Slow := by
          intro E
          induction E using Finset.induction_on with
          | empty =>
            intro _
            rw [Finset.union_empty]
            exact inf_le_left
          | @insert v E' hvE' ihE =>
            intro hE_sub
            have hv_PQ : v ∈ PQ := hE_sub (Finset.mem_insert_self v E')
            have hE'_sub : E' ⊆ PQ := (Finset.subset_insert v E').trans hE_sub
            let S := Slow ∪ E'
            have hv_norm : v.asIdeal.absNorm = Q := by
              have hle := mem_primeNormFinset_iff.mp (Finset.mem_sdiff.mp hv_PQ).1
              have hgt := (Finset.mem_sdiff.mp hv_PQ).2
              rw [mem_primeNormFinset_iff] at hgt
              omega
            have hv_not_S : v ∉ S := fun h ↦ by
              rcases Finset.mem_union.mp h with h1 | h2
              · exact (Finset.mem_sdiff.mp hv_PQ).2 h1
              · exact hvE' h2
            have hM_S : primeNormFinset F M ⊆ S :=
              (primeNormFinset_mono F (Nat.le_add_right M k)).trans Finset.subset_union_left
            have hbase_S : primeNormFinset F M₀ ⊆ S := (primeNormFinset_mono F hM).trans hM_S
            have hlow_S : primeNormFinset F (v.asIdeal.absNorm - 1) ⊆ S := by
              have hsub1 : v.asIdeal.absNorm - 1 = M + k := by omega
              rw [hsub1]
              exact Finset.subset_union_left
            have htop_S : S ⊆ primeNormFinset F v.asIdeal.absNorm := by
              rw [hv_norm]
              have hMk_le_Q : M + k ≤ Q := by omega
              exact Finset.union_subset (primeNormFinset_mono F hMk_le_Q)
                (hE'_sub.trans Finset.sdiff_subset)
            have hunion_eq : Slow ∪ insert v E' = insert v S := by
              ext w
              simp only [S, Finset.mem_union, Finset.mem_insert]
              tauto
            rw [hunion_eq]
            rintro ξ ⟨hξ_ins, hξ_tame0⟩
            have hξ_tameS := tameKernel_mono (𝓞 F) F (Finset.coe_subset.mpr hM_S) hξ_tame0
            have hξ_S := sUnitSymbolSubgroup_insert_inf_tameKernel_le hG₀ numOf denOf hfrac
              hR1 hQ0_le hR_le hN_le hArch_le hbase_S hlow_S htop_S hv_not_S ⟨hξ_ins, hξ_tameS⟩
            exact ihE hE'_sub ⟨hξ_S, hξ_tame0⟩
        have hMk_le_Q : M + k ≤ Q := by omega
        have hunion_PQ : Slow ∪ PQ = primeNormFinset F Q :=
          Finset.union_sdiff_of_subset (primeNormFinset_mono F hMk_le_Q)
        rintro ξ ⟨hξ_Q, hξ_tame0⟩
        have hQ_eq : M + (k + 1) = Q := by omega
        rw [hQ_eq, ← hunion_PQ] at hξ_Q
        exact ih ⟨hstep_finset PQ (Finset.Subset.refl PQ) ⟨hξ_Q, hξ_tame0⟩, hξ_tame0⟩
    intro ξ hξ
    have hdir : Directed (· ≤ ·) (fun N : ℕ ↦ sUnitSymbolSubgroup F (primeNormFinset F N)) :=
      fun N₁ N₂ ↦ ⟨max N₁ N₂, sUnitSymbolSubgroup_mono (primeNormFinset_mono F (le_max_left N₁ N₂)),
        sUnitSymbolSubgroup_mono (primeNormFinset_mono F (le_max_right N₁ N₂))⟩
    have htop : ξ ∈ ⨆ N : ℕ, sUnitSymbolSubgroup F (primeNormFinset F N) := by
      rw [iSup_sUnitSymbolSubgroup_primeNormFinset F]
      exact AddSubgroup.mem_top ξ
    obtain ⟨N, hξN⟩ := (AddSubgroup.mem_iSup_of_directed hdir).mp htop
    have hξ_sum := sUnitSymbolSubgroup_mono (primeNormFinset_mono F (Nat.le_add_left N M)) hξN
    exact hdescend N ⟨hξ_sum, hξ⟩
  · rw [sUnitSymbolSubgroup_def, AddSubgroup.closure_le]
    rintro _ ⟨a, b, rfl⟩
    exact milnorSymbolTwo_mem_tameKernel_of_mem_unit (𝓞 F) F a.2 b.2
/-- **Bass–Tate Theorem (`AddGroup.FG` on Milnor Tame Kernels)**: `integralTameKernel (𝓞 F) F` and
every finite-$S$ `tameKernel (𝓞 F) F S` are finitely generated (`\label{thm:skce-btfg-main-fg}`). -/
theorem fg_integralTameKernel_numberField (F : Type u) [Field F] [NumberField F] :
    AddGroup.FG (integralTameKernel (𝓞 F) F) ∧ ∀ S : Finset (HeightOneSpectrum (𝓞 F)),
        AddGroup.FG (tameKernel (𝓞 F) F (S : Set (HeightOneSpectrum (𝓞 F)))) := by
  obtain ⟨M₀, _, hstab⟩ := exists_finset_tameKernel_eq_sUnitSymbolSubgroup F
  have hfg_base : AddGroup.FG (tameKernel (𝓞 F) F
        (primeNormFinset F M₀ : Set (HeightOneSpectrum (𝓞 F)))) := by
    rw [hstab M₀ le_rfl]
    exact fg_sUnitSymbolSubgroup F (primeNormFinset F M₀)
  have hint := (TameKernelFinite.fg_numberField_tameKernel_iff_integral F
    (primeNormFinset F M₀)).mp hfg_base
  exact ⟨hint, fun S ↦ (TameKernelFinite.fg_numberField_tameKernel_iff_integral F S).mpr hint⟩
/-- **Bass–Tate Theorem (`AddGroup.FG` on Algebraic $K_2$ Tame Kernels)**: `algebraicK2TameKernel
(𝓞 F) F` and every finite-$S$ `algebraicK2STameKernel (𝓞 F) F S` are finitely generated
(`\label{thm:skce-btfg-main-fg}`). -/
theorem fg_algebraicK2TameKernel_numberField (F : Type u) [Field F] [NumberField F] :
    AddGroup.FG (algebraicK2TameKernel (𝓞 F) F) ∧ ∀ S : Finset (HeightOneSpectrum (𝓞 F)),
        AddGroup.FG (algebraicK2STameKernel (𝓞 F) F (S : Set (HeightOneSpectrum (𝓞 F)))) := by
  obtain ⟨hint, hS⟩ := fg_integralTameKernel_numberField F
  let e0 := (algebraicK2TameKernelEquivMilnor (𝓞 F) F).symm
  refine ⟨@AddGroup.fg_of_surjective _ _ _ _ hint e0.toAddMonoidHom e0.surjective, fun S ↦ ?_⟩
  let eS := (algebraicK2STameKernelEquivMilnor (𝓞 F) F (S : Set (HeightOneSpectrum (𝓞 F)))).symm
  exact @AddGroup.fg_of_surjective _ _ _ _ (hS S) eS.toAddMonoidHom eS.surjective
end SteinbergThueDescent
section EquivalencesWitnessesAndSharpness
/-- **Totally-Real Signature Vanishing & Degree-One Unconditional Tame-Kernel Finiteness**
(`\label{thm:skce-btfg-rank-equiv}`). -/
theorem totallyReal_nrComplexPlaces_zero_and_degree_one_finite
    (F : Type u) [Field F] [NumberField F] [hTR : NumberField.IsTotallyReal F] :
    NumberField.InfinitePlace.nrComplexPlaces F = 0 ∧ (Module.finrank ℚ F = 1 →
        Finite (integralTameKernel (𝓞 F) F) ∧ Nontrivial (integralTameKernel (𝓞 F) F)) := by
  refine ⟨NumberField.nrComplexPlaces_eq_zero_iff.mpr hTR, fun hd1 ↦ ?_⟩
  have hdim_eq : Module.finrank ℚ ℚ = Module.finrank ℚ F := (Module.finrank_self ℚ).trans hd1.symm
  have hlin_surj : Function.Surjective (Algebra.linearMap ℚ F) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp
      (RingHom.injective (algebraMap ℚ F))
  have hbij : Function.Bijective (algebraMap ℚ F) := ⟨RingHom.injective (algebraMap ℚ F), hlin_surj⟩
  let eField : ℚ ≃+* F := RingEquiv.ofBijective (algebraMap ℚ F) hbij
  let eMil : TauCeti.MilnorKGroup ℚ 2 ≃+ TauCeti.MilnorKGroup F 2 := AddMonoidHom.toAddEquiv
      (SteinbergSymbolBridge.milnorKTwoMap eField.toRingHom)
      (SteinbergSymbolBridge.milnorKTwoMap eField.symm.toRingHom)
      (milnorKGroupTwo_hom_ext fun a b ↦ by
        rw [AddMonoidHom.comp_apply, SteinbergSymbolBridge.milnorKTwoMap_milnorSymbolTwo,
          SteinbergSymbolBridge.milnorKTwoMap_milnorSymbolTwo, AddMonoidHom.id_apply]
        exact congrArg₂ (TauCeti.milnorSymbolTwo ℚ) (Units.ext (eField.symm_apply_apply (a : ℚ)))
          (Units.ext (eField.symm_apply_apply (b : ℚ))))
      (milnorKGroupTwo_hom_ext fun a b ↦ by
        rw [AddMonoidHom.comp_apply, SteinbergSymbolBridge.milnorKTwoMap_milnorSymbolTwo,
          SteinbergSymbolBridge.milnorKTwoMap_milnorSymbolTwo, AddMonoidHom.id_apply]
        exact congrArg₂ (TauCeti.milnorSymbolTwo F) (Units.ext (eField.apply_symm_apply (a : F)))
          (Units.ext (eField.apply_symm_apply (b : F))))
  let eK2 : Additive (AlgebraicK2 ℚ) ≃+ Additive (AlgebraicK2 F) :=
    (algebraicK2FieldAddEquivMilnor ℚ).trans (eMil.trans (algebraicK2FieldAddEquivMilnor F).symm)
  have htorsF : Module.IsTorsion ℤ (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) :=
    (DedekindRank.subsingleton_ratTensor_iff_isTorsion _).mp
      ((DedekindRank.ratTensorCongr eK2).toEquiv.subsingleton_congr.mp
        ((DedekindRank.subsingleton_ratTensor_iff_isTorsion _).mpr
          isTorsion_and_infinite_algebraicK2_rat.1))
  have hmod : Module.Finite ℤ (algebraicK2TameKernel (𝓞 F) F) :=
    Module.Finite.iff_addGroup_fg.mpr (fg_algebraicK2TameKernel_numberField F).1
  have hrk0 : DedekindRank.rationalRank (algebraicK2TameKernel (𝓞 F) F) = 0 :=
    (@DedekindRank.isTorsion_iff_rationalRank_eq_zero _ _ hmod).mp
      ((isTorsion_algebraicK2_iff_tameKernel F).mp htorsF)
  have hfinF := (algebraicK2TameKernelEquivMilnor (𝓞 F) F).toEquiv.finite_iff.mp
    ((@DedekindRank.finite_iff_rationalRank_eq_zero _ _ hmod).mpr hrk0)
  have hmem_neg1 : TauCeti.milnorSymbolTwo F (-1) (-1) ∈ integralTameKernel (𝓞 F) F := by
    rw [show (-1 : Fˣ) = Units.map (algebraMap (𝓞 F) F : 𝓞 F →* F) (-1 : (𝓞 F)ˣ) from
      Units.ext (by simp)]
    exact milnorSymbolTwo_algebraMap_units_mem_integralTameKernel (𝓞 F) F (-1) (-1)
  have hne_neg1 : TauCeti.milnorSymbolTwo F (-1) (-1) ≠ 0 := fun h0 ↦ by
    have hmap := congrArg (SteinbergSymbolBridge.milnorKTwoMap eField.symm.toRingHom) h0
    rw [map_zero, SteinbergSymbolBridge.milnorKTwoMap_milnorSymbolTwo,
      show Units.map (eField.symm.toRingHom : F →* ℚ) (-1 : Fˣ) = (-1 : ℚˣ) from
        Units.ext (by simp)] at hmap
    exact milnorSymbolTwo_rat_neg_one_ne_zero hmap
  exact ⟨hfinF, ⟨⟨⟨TauCeti.milnorSymbolTwo F (-1) (-1), hmem_neg1⟩, 0,
    fun h ↦ hne_neg1 (congrArg Subtype.val h)⟩⟩⟩
/-- **Concrete 2D Thue $\sqrt{13}$ Witness vs. 1D Representative Lower Bound**: $(2, 3)$ satisfies
$2 \equiv 5 \cdot 3 \pmod{13}$ with $2^2, 3^2 < 13$, whereas every $x \equiv \pm 5 \pmod{13}$ has
$25 \le x^2$ (`\label{thm:skce-btfg-witnesses}`). -/
private theorem thue_mod_thirteen_five_witness_and_oneDim_sharpness :
    ((2 : ℤ) ^ 2 < 13 ∧ (3 : ℤ) ^ 2 < 13 ∧
      ((2 : ℤ) : ZMod 13) = (5 : ZMod 13) * ((3 : ℤ) : ZMod 13)) ∧
    (∀ x : ℤ, ((x : ZMod 13) = (5 : ZMod 13) ∨ (x : ZMod 13) = -(5 : ZMod 13)) → 25 ≤ x ^ 2) := by
  refine ⟨⟨by norm_num, by norm_num, ?_⟩, fun x hx ↦ ?_⟩
  · rw [show (5 : ZMod 13) * ((3 : ℤ) : ZMod 13) = ((15 : ℤ) : ZMod 13) by norm_num]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub 2 15 13).mpr ⟨1, by norm_num⟩
  · have hbound : ∀ a : ℤ, a ^ 2 = 25 → -5 ≤ a → a ≤ 5 → (x : ZMod 13) = (a : ZMod 13) →
        25 ≤ x ^ 2 := fun a ha2 hlo hhi hxa ↦ by
      rcases (ZMod.intCast_eq_intCast_iff_dvd_sub a x 13).mp hxa.symm with ⟨q, hq⟩
      have hq' : x - a = 13 * q := by simpa using hq
      rcases lt_trichotomy q 0 with hlt | rfl | hgt
      · nlinarith [show x ≤ -8 by omega]
      · nlinarith [show x = a by omega]
      · nlinarith [show 8 ≤ x by omega]
    rcases hx with hpos | hneg
    · exact hbound 5 (by norm_num) (by norm_num) (by norm_num) hpos
    · rw [show -(5 : ZMod 13) = ((-5 : ℤ) : ZMod 13) by norm_num] at hneg
      exact hbound (-5) (by norm_num) (by norm_num) (by norm_num) hneg
/-- **Closed Ground Tame-Kernel Realizations ($\mathbb{Q}$, $\mathbb{Z}[i]$) & Infinite-$S$
Sharpness** (`\label{thm:skce-btfg-witnesses}`). -/
private theorem rat_and_gaussian_tameKernel_ground_witness :
    (Nat.card (integralTameKernel (𝓞 ℚ) ℚ) = 2 ∧
      Nat.card (integralTameKernel GaussianInt (FractionRing GaussianInt)) = 1) ∧
      (2 ≤ bassTatePrimeBound ℚ ∧ primeNormFinset ℚ 1 = ∅) ∧
      ¬ AddGroup.FG (tameKernel ℤ ℚ Set.univ) :=
  ⟨⟨TameKernelFinite.card_integralTameKernel_ringOfIntegers_rat,
      TameKernelFinite.card_integralTameKernel_gaussianInt⟩,
    ⟨two_le_bassTatePrimeBound ℚ, primeNormFinset_one_eq_empty ℚ⟩,
    TameKernelFinite.not_fg_tameKernel_int_rat_univ⟩
end EquivalencesWitnessesAndSharpness
end PaperLib.NumberTheory.Iwasawa
