module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.LSeries.Basic

/-!
# All-Rank Contragredient Duality, Mirabolic Eisenstein Poles, and the Jacquet–Shalika Criterion
All-rank ($n, m \ge 1$) simple-pole criterion at $s = 1$, following H. Jacquet and J. A. Shalika
(1981), *Amer. J. Math.* 103, 499–558, and J. W. Cogdell (2004), *Fields Inst. Monogr.* 20, 1–96.

## Boundary sharpness
Explicit rank-two unit-line and unequal-rank witnesses included below.
-/
@[expose] public section
namespace NumberTheory.Automorphic.ContragredientPole
open Complex Filter Finset MeasureTheory Topology
open scoped Matrix
/-- Contragredient involution $\tilde{\alpha}_i = \alpha_i^{-1}$ on rank-$n$ Satake tuples. -/
def satakeContragredient {n : ℕ} (α : Fin n → ℂˣ) : Fin n → ℂˣ := fun i ↦ (α i)⁻¹
@[scoped simp] theorem satakeContragredient_apply {n : ℕ} (α : Fin n → ℂˣ) (i : Fin n) :
  satakeContragredient α i = (α i)⁻¹ := rfl
@[scoped simp] theorem satakeContragredient_involutive {n : ℕ} (α : Fin n → ℂˣ) :
  satakeContragredient (satakeContragredient α) = α := funext fun i ↦ inv_inv (α i)
/-- Place-indexed contragredient family $\tilde{A}_p = \widetilde{A_p}$ of rank $n$. -/
def familyContragredient {ι : Type*} {n : ℕ} (A : ι → Fin n → ℂˣ) : ι → Fin n → ℂˣ := fun v ↦
  satakeContragredient (A v)
@[scoped simp] theorem familyContragredient_apply {ι : Type*} {n : ℕ} (A : ι → Fin n → ℂˣ) (v : ι) :
  familyContragredient A v = satakeContragredient (A v) := rfl
/-- Unordered Satake multiset $[\alpha] \subseteq \mathbb{C}^\times$ of a rank-$n$ parameter. -/
def satakeMultiset {n : ℕ} (α : Fin n → ℂˣ) : Multiset ℂˣ := (Finset.univ : Finset (Fin n)).val.map
  α
@[scoped simp] theorem card_satakeMultiset {n : ℕ} (α : Fin n → ℂˣ) :
    (satakeMultiset α).card = n := by simp [satakeMultiset]
/-- $k$-th spherical Hecke power trace $p_k(\alpha) = \sum_{i=1}^n \alpha_i^k$. -/
def satakePowerTrace {n : ℕ} (α : Fin n → ℂˣ) (k : ℕ) : ℂ := ∑ i : Fin n, ((α i : ℂ) ^ k)
theorem satakePowerTrace_eq_multiset_sum {n : ℕ} (α : Fin n → ℂˣ) (k : ℕ) :
    satakePowerTrace α k = ((satakeMultiset α).map fun z : ℂˣ ↦ (z : ℂ) ^ k).sum := by
  rw [satakePowerTrace, satakeMultiset, Multiset.map_map]
  rfl
theorem satakePowerTrace_eq_of_satakeMultiset_eq {n m : ℕ} {α : Fin n → ℂˣ} {β : Fin m → ℂˣ}
    (h : satakeMultiset α = satakeMultiset β) (k : ℕ) :
    satakePowerTrace α k = satakePowerTrace β k := by
  rw [satakePowerTrace_eq_multiset_sum, satakePowerTrace_eq_multiset_sum, h]
/-- Unitary (generalized Ramanujan) regime $|\alpha_i| = 1$ for all $1 \le i \le n$. -/
def IsUnitarySatake {n : ℕ} (α : Fin n → ℂˣ) : Prop := ∀ i : Fin n, ‖(α i : ℂ)‖ = 1
/-- Jacquet–Shalika exponent bound $q > 1$ and $|\log |\alpha_i| / \log q| < 1/2$. -/
def IsJacquetShalikaBounded {n : ℕ} (q : ℝ) (α : Fin n → ℂˣ) : Prop := 1 < q ∧ ∀ i : Fin n,
  |Real.log ‖(α i : ℂ)‖ / Real.log q| < 1 / 2
/-- Local contragredient relation $[\alpha] = [\tilde{\beta}]$ across arbitrary ranks $n, m$. -/
def IsLocalContragredient {n m : ℕ} (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) : Prop := satakeMultiset α =
  satakeMultiset (satakeContragredient β)
/-- Global contragredient relation outside a finite prime set $S \subset \mathbb{N}$. -/
def IsContragredientOutside {n m : ℕ} (S : Finset ℕ) (A : ℕ → Fin n → ℂˣ) (B : ℕ → Fin m → ℂˣ) :
  Prop := ∀ p : ℕ, p.Prime → p ∉ S → IsLocalContragredient (A p) (B p)
/-- Unit complex exponential $e^{\mathrm{i}\theta} \in \mathbb{C}^\times$. -/
noncomputable def expImagUnit (θ : ℝ) : ℂˣ := Units.mk0 (Complex.exp (θ * Complex.I))
  (Complex.exp_ne_zero _)
/-- Rank-$n$ unitary Satake tuple $(e^{\mathrm{i}\theta_1}, \dots, e^{\mathrm{i}\theta_n})$. -/
noncomputable def unitaryPhaseSatake {n : ℕ} (θ : Fin n → ℝ) : Fin n → ℂˣ := fun i ↦ expImagUnit (θ
  i)
/-- Imaginary unit $\mathrm{i} \in \mathbb{C}^\times$. -/
noncomputable def imagUnit : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
/-- Negative imaginary unit $-\mathrm{i} \in \mathbb{C}^\times$. -/
noncomputable def negImagUnit : ℂˣ := Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)
/-- Concrete rank-$2$ unitary Satake tuple $(\mathrm{i}, 1) \in (\mathbb{C}^\times)^2$. -/
noncomputable def rankTwoImagSatake : Fin 2 → ℂˣ := ![imagUnit, 1]
/-- Contragredient rank-$2$ unitary Satake tuple $(-\mathrm{i}, 1) \in (\mathbb{C}^\times)^2$. -/
noncomputable def rankTwoNegImagSatake : Fin 2 → ℂˣ := ![negImagUnit, 1]
/-- Positive real power $q^\theta \in \mathbb{C}^\times$ for $q > 0$. -/
noncomputable def realRpowUnit (q : ℝ) (hq : 0 < q) (θ : ℝ) : ℂˣ := Units.mk0 ((q ^ θ : ℝ) : ℂ)
  (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq θ).ne')
/-- Rank-$2$ complementary-series Satake pair $(q^\theta, q^{-\theta})$. -/
noncomputable def rankTwoComplementarySatake (q : ℝ) (hq : 0 < q) (θ : ℝ) : Fin 2 → ℂˣ :=
  ![realRpowUnit q hq θ, realRpowUnit q hq (-θ)]
theorem isUnitarySatake_unitaryPhaseSatake {n : ℕ} (θ : Fin n → ℝ) :
    IsUnitarySatake (unitaryPhaseSatake θ) := fun i ↦ by simp [unitaryPhaseSatake, expImagUnit]
theorem isUnitarySatake_rankTwoImagSatake : IsUnitarySatake rankTwoImagSatake := fun i ↦ by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simp [rankTwoImagSatake, imagUnit]
  · simp [rankTwoImagSatake]
theorem isUnitarySatake_rankTwoNegImagSatake : IsUnitarySatake rankTwoNegImagSatake := fun i ↦ by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · simp [rankTwoNegImagSatake, negImagUnit]
  · simp [rankTwoNegImagSatake]
theorem IsUnitarySatake.contragredient {n : ℕ} {α : Fin n → ℂˣ} (hα : IsUnitarySatake α) :
    IsUnitarySatake (satakeContragredient α) := fun i ↦ by
  rw [satakeContragredient_apply, Units.val_inv_eq_inv_val, norm_inv, hα i, inv_one]
theorem IsUnitarySatake.coe_contragredient_eq_conj {n : ℕ} {α : Fin n → ℂˣ}
    (hα : IsUnitarySatake α) (i : Fin n) :
    ((satakeContragredient α i : ℂˣ) : ℂ) = starRingEnd ℂ (α i : ℂ) := by
  have hnorm : Complex.normSq (α i : ℂ) = 1 := by rw [Complex.normSq_eq_norm_sq, hα i, one_pow]
  simp [satakeContragredient_apply, Units.val_inv_eq_inv_val, Complex.inv_def, hnorm]
theorem IsUnitarySatake.satakePowerTrace_contragredient {n : ℕ} {α : Fin n → ℂˣ}
    (hα : IsUnitarySatake α) (k : ℕ) :
    satakePowerTrace (satakeContragredient α) k = starRingEnd ℂ (satakePowerTrace α k) := by
  simp only [satakePowerTrace, map_sum, map_pow]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hα.coe_contragredient_eq_conj i]
theorem isJacquetShalikaBounded_iff_rpow {n : ℕ} {q : ℝ} (hq : 1 < q) (α : Fin n → ℂˣ) :
    IsJacquetShalikaBounded q α ↔
      ∀ i : Fin n, q ^ (-(1 / 2 : ℝ)) < ‖(α i : ℂ)‖ ∧ ‖(α i : ℂ)‖ < q ^ (1 / 2 : ℝ) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlogq : 0 < Real.log q := Real.log_pos hq
  refine ⟨fun ⟨_, hbd⟩ i ↦ ?_, fun hrpow ↦ ⟨hq, fun i ↦ ?_⟩⟩
  · have hi := hbd i
    rw [abs_div, abs_of_pos hlogq, div_lt_iff₀ hlogq, abs_lt] at hi
    rw [Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos hq0,
      ← Real.exp_log (norm_pos_iff.mpr (Units.ne_zero (α i)))]
    exact ⟨Real.exp_lt_exp.mpr (by linarith [hi.1]), Real.exp_lt_exp.mpr (by linarith [hi.2])⟩
  · have hpos : 0 < ‖(α i : ℂ)‖ := norm_pos_iff.mpr (Units.ne_zero (α i))
    have h1 := (Real.log_lt_log_iff (Real.rpow_pos_of_pos hq0 _) hpos).mpr (hrpow i).1
    have h2 := (Real.log_lt_log_iff hpos (Real.rpow_pos_of_pos hq0 _)).mpr (hrpow i).2
    rw [Real.log_rpow hq0] at h1 h2
    rw [abs_div, abs_of_pos hlogq, div_lt_iff₀ hlogq, abs_lt]
    exact ⟨by linarith, by linarith⟩
theorem IsUnitarySatake.isJacquetShalikaBounded {n : ℕ} {q : ℝ} (hq : 1 < q) {α : Fin n → ℂˣ}
    (hα : IsUnitarySatake α) : IsJacquetShalikaBounded q α :=
  ⟨hq, fun i ↦ by norm_num [hα i]⟩
theorem isJacquetShalikaBounded_unitaryPhaseSatake {n : ℕ} {q : ℝ} (hq : 1 < q) (θ : Fin n → ℝ) :
  IsJacquetShalikaBounded q (unitaryPhaseSatake θ) := (isUnitarySatake_unitaryPhaseSatake
  θ).isJacquetShalikaBounded hq
theorem isJacquetShalikaBounded_rankTwoImag : IsJacquetShalikaBounded 2 rankTwoImagSatake :=
  isUnitarySatake_rankTwoImagSatake.isJacquetShalikaBounded one_lt_two
private theorem norm_realRpowUnit {q : ℝ} (hq0 : 0 < q) (θ : ℝ) :
    ‖((realRpowUnit q hq0 θ : ℂˣ) : ℂ)‖ = q ^ θ := by
  simp [realRpowUnit, abs_of_pos (Real.rpow_pos_of_pos hq0 θ)]
theorem isJacquetShalikaBounded_rankTwoComplementary {q θ : ℝ} (hq : 1 < q) (hθ : |θ| < 1 / 2) :
    IsJacquetShalikaBounded q (rankTwoComplementarySatake q (zero_lt_one.trans hq) θ) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlogq : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  refine ⟨hq, fun i ↦ ?_⟩
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
  · rwa [show rankTwoComplementarySatake q hq0 θ 0 = realRpowUnit q hq0 θ by
        simp [rankTwoComplementarySatake],
      norm_realRpowUnit, Real.log_rpow hq0, mul_div_cancel_right₀ θ hlogq]
  · rwa [show rankTwoComplementarySatake q hq0 θ 1 = realRpowUnit q hq0 (-θ) by
        simp [rankTwoComplementarySatake],
      norm_realRpowUnit, Real.log_rpow hq0, mul_div_cancel_right₀ (-θ) hlogq, abs_neg]
theorem IsJacquetShalikaBounded.contragredient {n : ℕ} {q : ℝ} {α : Fin n → ℂˣ}
    (hα : IsJacquetShalikaBounded q α) : IsJacquetShalikaBounded q (satakeContragredient α) := by
  refine ⟨hα.1, fun i ↦ ?_⟩
  rw [satakeContragredient_apply, Units.val_inv_eq_inv_val, norm_inv, Real.log_inv, neg_div,
    abs_neg]
  exact hα.2 i
/-- Degree-$nm$ local inverse Euler polynomial $\prod_{i,j} (1 - \alpha_i \beta_j q^{-s})$. -/
noncomputable def localInverseEulerFactor {n m : ℕ} (q : ℝ) (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) (s :
  ℂ) : ℂ := ∏ i : Fin n, ∏ j : Fin m, (1 - (α i : ℂ) * (β j : ℂ) * (q : ℂ) ^ (-s))
/-- Degree-$nm$ local Rankin–Selberg Euler factor $P_q(s, \alpha \times \beta)^{-1}$. -/
noncomputable def localEulerFactor {n m : ℕ} (q : ℝ) (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) (s : ℂ) : ℂ
  := (localInverseEulerFactor q α β s)⁻¹
/-- Log-derivative series $(\log q) \sum_{k \ge 0} p_{k+1}(\alpha) p_{k+1}(\beta) q^{-(k+1)s}$. -/
noncomputable def localLogDerivSeries {n m : ℕ} (q : ℝ) (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) (s : ℂ) :
  ℂ := (Real.log q : ℂ) * ∑' k : ℕ, satakePowerTrace α (k + 1) * satakePowerTrace β (k + 1) * (q :
  ℂ) ^ (-(((k + 1 : ℕ) : ℂ) * s))
/-- Zero-extension of a function on $u \subseteq \iota$ to $\iota \to \mathbb{N}$. -/
def extendMultiIndex {ι : Type*} [DecidableEq ι] (u : Finset ι) (f : ∀ x ∈ u, ℕ) (x : ι) : ℕ := if
  hx : x ∈ u then f x hx else 0
/-- Finite set of exponent multi-indices supported on $u \subseteq \iota$ with sum $k$. -/
def finsetMultiIndices {ι : Type*} [DecidableEq ι] (u : Finset ι) (k : ℕ) : Finset (ι → ℕ) :=
  (u.pi fun _ ↦ Finset.range (k + 1)).map
    ⟨extendMultiIndex u, fun _ _ hf ↦ funext fun x ↦ funext fun hx ↦ by
      have h := congrFun hf x
      simpa [extendMultiIndex, hx] using h⟩
  |>.filter fun E ↦ ∑ x ∈ u, E x = k
/-- Local prime-power Rankin–Selberg Dirichlet coefficient $c_{\alpha \times \beta}(k)$. -/
def localRankinDirichletCoeff {n m : ℕ} (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) (k : ℕ) : ℂ := ∑ E ∈
  finsetMultiIndices (Finset.univ : Finset (Fin n × Fin m)) k, ∏ ij : Fin n × Fin m, (((α ij.1 : ℂ)
  * (β ij.2 : ℂ)) ^ (E ij))
theorem mem_finsetMultiIndices_iff {ι : Type*} [DecidableEq ι] {u : Finset ι} {k : ℕ} {E : ι → ℕ} :
    E ∈ finsetMultiIndices u k ↔ (∀ x, x ∉ u → E x = 0) ∧ ∑ x ∈ u, E x = k := by
  rw [finsetMultiIndices, Finset.mem_filter, Finset.mem_map]
  refine ⟨?_, fun ⟨hout, hsum⟩ ↦ ⟨⟨fun x _ ↦ E x, Finset.mem_pi.mpr fun x hx ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hx).trans hsum.le)), ?_⟩, hsum⟩⟩
  · rintro ⟨⟨f, _, rfl⟩, hs⟩
    refine ⟨fun x hx ↦ ?_, hs⟩
    change extendMultiIndex u f x = 0
    simp [extendMultiIndex, hx]
  · ext x
    change extendMultiIndex u (fun x _ ↦ E x) x = E x
    by_cases hx : x ∈ u
    · simp [extendMultiIndex, hx]
    · simp [extendMultiIndex, hx, hout x hx]
theorem localRankinDirichletCoeff_one {n m : ℕ} (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) :
    localRankinDirichletCoeff α β 1 = satakePowerTrace α 1 * satakePowerTrace β 1 := by
  classical
  have hbij : finsetMultiIndices (Finset.univ : Finset (Fin n × Fin m)) 1 =
      (Finset.univ : Finset (Fin n × Fin m)).image (fun p x ↦ if x = p then 1 else 0) := by
    ext E
    rw [mem_finsetMultiIndices_iff, Finset.mem_image]
    refine ⟨fun ⟨_, hsum⟩ ↦ ?_, fun ⟨p, _, hpE⟩ ↦
      hpE ▸ ⟨fun _ hx ↦ absurd (Finset.mem_univ _) hx, by simp⟩⟩
    obtain ⟨p, _, hp⟩ : ∃ p ∈ (Finset.univ : Finset (Fin n × Fin m)), E p ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by omega)
    have hsp := Finset.add_sum_erase Finset.univ E (Finset.mem_univ p)
    have hrest0 := Finset.sum_eq_zero_iff.mp (by omega : ∑ x ∈ Finset.univ.erase p, E x = 0)
    refine ⟨p, Finset.mem_univ p, funext fun x ↦ ?_⟩
    by_cases hxp : x = p
    · subst hxp
      simp only [↓reduceIte]
      omega
    · simp [hxp, hrest0 x (Finset.mem_erase.mpr ⟨hxp, Finset.mem_univ x⟩)]
  rw [localRankinDirichletCoeff, hbij, Finset.sum_image]
  · have hprod : ∀ p : Fin n × Fin m, (∏ ij : Fin n × Fin m,
        (((α ij.1 : ℂ) * (β ij.2 : ℂ)) ^ (if ij = p then 1 else 0))) = (α p.1 : ℂ) * (β p.2 : ℂ) :=
      fun p ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p),
          Finset.prod_eq_one fun x hx ↦ by simp [(Finset.mem_erase.mp hx).1]]
        simp
    simp only [hprod, Fintype.sum_prod_type, satakePowerTrace, Finset.sum_mul, pow_one]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  · intro p₁ _ p₂ _ heq
    by_contra hne
    have hval := congrFun heq p₁
    simp [hne] at hval
theorem norm_root_mul_cpow_lt_one_of_re_ge_one {n m : ℕ} {q : ℝ} {α : Fin n → ℂˣ}
    {β : Fin m → ℂˣ} (hα : IsJacquetShalikaBounded q α) (hβ : IsJacquetShalikaBounded q β)
    {s : ℂ} (hs : 1 ≤ s.re) (i : Fin n) (j : Fin m) :
    ‖(α i : ℂ) * (β j : ℂ) * (q : ℂ) ^ (-s)‖ < 1 := by
  have hq : 1 < q := hα.1
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hmul := mul_lt_mul'' ((isJacquetShalikaBounded_iff_rpow hq α).mp hα i).2
    ((isJacquetShalikaBounded_iff_rpow hq β).mp hβ j).2 (norm_nonneg _) (norm_nonneg _)
  rw [← Real.rpow_add hq0] at hmul
  norm_num at hmul
  have hprod_lt : ‖(α i : ℂ)‖ * ‖(β j : ℂ)‖ < q := by simpa [Real.rpow_one] using hmul
  have hcpow : ‖(q : ℂ) ^ (-s)‖ ≤ q⁻¹ := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.neg_re, ← Real.rpow_neg_one q]
    exact Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
  rw [norm_mul, norm_mul]
  exact (mul_le_mul_of_nonneg_left hcpow (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_lt
    ((mul_lt_mul_of_pos_right hprod_lt (inv_pos.mpr hq0)).trans_eq (mul_inv_cancel₀ hq0.ne'))
theorem localInverseEulerFactor_ne_zero_of_re_ge_one {n m : ℕ} {q : ℝ} {α : Fin n → ℂˣ}
    {β : Fin m → ℂˣ} (hα : IsJacquetShalikaBounded q α) (hβ : IsJacquetShalikaBounded q β)
    {s : ℂ} (hs : 1 ≤ s.re) : localInverseEulerFactor q α β s ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ hzero ↦ ?_
  have hlt := norm_root_mul_cpow_lt_one_of_re_ge_one hα hβ hs i j
  rw [(sub_eq_zero.mp hzero).symm, norm_one] at hlt
  exact lt_irrefl 1 hlt
theorem localEulerFactor_ne_zero_of_re_ge_one {n m : ℕ} {q : ℝ} {α : Fin n → ℂˣ} {β : Fin m → ℂˣ}
  (hα : IsJacquetShalikaBounded q α) (hβ : IsJacquetShalikaBounded q β) {s : ℂ} (hs : 1 ≤ s.re) :
  localEulerFactor q α β s ≠ 0 := inv_ne_zero (localInverseEulerFactor_ne_zero_of_re_ge_one hα hβ
  hs)
private theorem ofReal_pos_cpow_pow {q : ℝ} (hq : 0 < q) (w : ℂ) (k : ℕ) :
    ((q : ℂ) ^ w) ^ k = (q : ℂ) ^ ((k : ℂ) * w) := by
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← Complex.cpow_add _ _ hqc]
    congr 1
    push_cast
    ring
private theorem sum_finsetMultiIndices_empty {ι : Type*} [DecidableEq ι] (z : ι → ℂ) (k : ℕ) :
    (∑ E ∈ finsetMultiIndices (∅ : Finset ι) k, ∏ x ∈ (∅ : Finset ι), z x ^ E x) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    have hs : finsetMultiIndices (∅ : Finset ι) 0 = {0} := Finset.ext fun E ↦ by
      rw [mem_finsetMultiIndices_iff, Finset.mem_singleton]
      exact ⟨fun ⟨h, _⟩ ↦ funext fun x ↦ h x (Finset.notMem_empty x),
        fun h ↦ h ▸ ⟨fun _ _ ↦ rfl, by simp⟩⟩
    simp [hs]
  · have hs : finsetMultiIndices (∅ : Finset ι) k = ∅ :=
      Finset.ext fun _ ↦ by simp [mem_finsetMultiIndices_iff, Ne.symm hk]
    simp [hk, hs]
private theorem sum_finsetMultiIndices_insert {ι : Type*} [DecidableEq ι] {a : ι} {s : Finset ι}
    (ha : a ∉ s) (z : ι → ℂ) (k : ℕ) :
    (∑ E ∈ finsetMultiIndices (insert a s) k, ∏ x ∈ insert a s, z x ^ E x) =
      ∑ rm ∈ Finset.antidiagonal k,
        z a ^ rm.1 * (∑ E ∈ finsetMultiIndices s rm.2, ∏ x ∈ s, z x ^ E x) := by
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sigma (Finset.antidiagonal k) (fun rm ↦ finsetMultiIndices s rm.2)
    (fun p ↦ z a ^ p.1.1 * ∏ x ∈ s, z x ^ p.2 x)]
  refine Finset.sum_bij (fun E _ ↦ ⟨(E a, k - E a), fun x ↦ if x = a then 0 else E x⟩)
    ?_ ?_ ?_ ?_
  · intro E hE
    rw [mem_finsetMultiIndices_iff] at hE
    have hsum := hE.2
    rw [Finset.sum_insert ha] at hsum
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, mem_finsetMultiIndices_iff]
    dsimp only
    refine ⟨by omega, fun x hx ↦ ?_, ?_⟩
    · by_cases hxa : x = a
      · simp [hxa]
      · simp [hxa, hE.1 x (Finset.mem_insert.not.mpr (not_or.mpr ⟨hxa, hx⟩))]
    · have heq_s : ∑ x ∈ s, (if x = a then 0 else E x) = ∑ x ∈ s, E x :=
        Finset.sum_congr rfl fun x hx ↦ by simp [ne_of_mem_of_not_mem hx ha]
      change ∑ x ∈ s, (if x = a then 0 else E x) = k - E a
      rw [heq_s]
      omega
  · intro E₁ _ E₂ _ hEq
    have hsnd := eq_of_heq (Sigma.ext_iff.mp hEq).2
    ext x
    by_cases hxa : x = a
    · exact hxa ▸ congrArg (fun p ↦ p.1.1) hEq
    · simpa [hxa] using congrFun hsnd x
  · rintro ⟨⟨r, m⟩, F⟩ hmem
    rw [Finset.mem_sigma, Finset.mem_antidiagonal, mem_finsetMultiIndices_iff] at hmem
    dsimp only at hmem
    refine ⟨fun x ↦ if x = a then r else F x, mem_finsetMultiIndices_iff.mpr ⟨fun x hx ↦ ?_, ?_⟩,
      Sigma.ext (Prod.ext (by simp) (by simp [← hmem.1])) (heq_of_eq ?_)⟩
    · have hxa : x ≠ a := fun h ↦ hx (h ▸ Finset.mem_insert_self a s)
      simp [hxa, hmem.2.1 x fun h ↦ hx (Finset.mem_insert_of_mem h)]
    · rw [Finset.sum_insert ha, Finset.sum_congr rfl fun x hx ↦
        show (if x = a then r else F x) = F x by simp [ne_of_mem_of_not_mem hx ha]]
      simp [hmem.2.2, hmem.1]
    · ext x
      dsimp only
      by_cases hxa : x = a
      · subst hxa
        simp [hmem.2.1 x ha]
      · simp [hxa]
  · intro E _
    dsimp only
    rw [Finset.prod_insert ha]
    exact congrArg (z a ^ E a * ·) (Finset.prod_congr rfl fun x hx ↦ by
      simp [ne_of_mem_of_not_mem hx ha])
private theorem hasSum_and_summable_norm_multiIndices {ι : Type*} [DecidableEq ι] (u : Finset ι)
    (z : ι → ℂ) (hz : ∀ x ∈ u, ‖z x‖ < 1) :
    (Summable fun k : ℕ ↦ ‖∑ E ∈ finsetMultiIndices u k, ∏ x ∈ u, z x ^ E x‖) ∧
      HasSum (fun k : ℕ ↦ ∑ E ∈ finsetMultiIndices u k, ∏ x ∈ u, z x ^ E x)
        (∏ x ∈ u, (1 - z x)⁻¹) := by
  induction u using Finset.induction_on with
  | empty =>
    simp_rw [sum_finsetMultiIndices_empty z]
    rw [Finset.prod_empty]
    exact ⟨summable_of_ne_finset_zero (s := {0}) fun b hb ↦
      by simp [Finset.mem_singleton.not.mp hb], hasSum_ite_eq 0 1⟩
  | @insert a s ha ih =>
    have hza : ‖z a‖ < 1 := hz a (Finset.mem_insert_self a s)
    rcases ih (fun x hx ↦ hz x (Finset.mem_insert_of_mem hx)) with ⟨hns, hgs⟩
    have hna : Summable fun r : ℕ ↦ ‖z a ^ r‖ := by
      simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg (z a)) hza
    simp_rw [sum_finsetMultiIndices_insert ha z]
    have hnorm_sum := summable_norm_sum_mul_antidiagonal_of_summable_norm hna hns
    have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hna hns
    rw [(hasSum_geometric_of_norm_lt_one hza).tsum_eq, hgs.tsum_eq] at htsum
    rw [Finset.prod_insert ha]
    exact ⟨hnorm_sum, htsum ▸ hnorm_sum.of_norm.hasSum⟩
theorem hasSum_localRankinDirichletCoeff {n m : ℕ} {q : ℝ} {α : Fin n → ℂˣ} {β : Fin m → ℂˣ}
    (hα : IsJacquetShalikaBounded q α) (hβ : IsJacquetShalikaBounded q β) {s : ℂ} (hs : 1 ≤ s.re) :
    HasSum (fun k : ℕ ↦ localRankinDirichletCoeff α β k * (q : ℂ) ^ (-(k : ℂ) * s))
      (localEulerFactor q α β s) := by
  have hq0 : 0 < q := zero_lt_one.trans hα.1
  let z : Fin n × Fin m → ℂ := fun ij ↦ (α ij.1 : ℂ) * (β ij.2 : ℂ) * (q : ℂ) ^ (-s)
  have hmain := (hasSum_and_summable_norm_multiIndices (Finset.univ : Finset (Fin n × Fin m)) z
    fun ij _ ↦ norm_root_mul_cpow_lt_one_of_re_ge_one hα hβ hs ij.1 ij.2).2
  have hrhs : (∏ ij : Fin n × Fin m, (1 - z ij)⁻¹) = localEulerFactor q α β s := by
    rw [localEulerFactor, localInverseEulerFactor, Fintype.prod_prod_type]
    simp only [z, Finset.prod_inv_distrib]
  rw [hrhs] at hmain
  refine hmain.congr_fun fun k ↦ ?_
  rw [localRankinDirichletCoeff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  simp_rw [show ∀ ij : Fin n × Fin m,
      z ij ^ E ij = ((α ij.1 : ℂ) * (β ij.2 : ℂ)) ^ E ij * ((q : ℂ) ^ (-s)) ^ E ij from
    fun _ ↦ mul_pow _ _ _, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    (mem_finsetMultiIndices_iff.mp hE).2, ofReal_pos_cpow_pow hq0 (-s) k,
    show (k : ℂ) * (-s) = -(k : ℂ) * s by ring]
private theorem hasDerivAt_localInverseEulerFactor {n m : ℕ} {q : ℝ} (hq0 : 0 < q)
    (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) (s : ℂ) : HasDerivAt (localInverseEulerFactor q α β)
      (∑ ij : Fin n × Fin m, (∏ kl ∈ (Finset.univ : Finset (Fin n × Fin m)).erase ij,
          (1 - (α kl.1 : ℂ) * (β kl.2 : ℂ) * (q : ℂ) ^ (-s))) *
        ((Real.log q : ℂ) * ((α ij.1 : ℂ) * (β ij.2 : ℂ) * (q : ℂ) ^ (-s)))) s := by
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  let g : Fin n × Fin m → ℂ → ℂ := fun ij w ↦ 1 - (α ij.1 : ℂ) * (β ij.2 : ℂ) * (q : ℂ) ^ (-w)
  have hfeq : localInverseEulerFactor q α β = fun w ↦ ∏ ij : Fin n × Fin m, g ij w :=
    funext fun w ↦ by simp [localInverseEulerFactor, g, Fintype.prod_prod_type]
  have hgderiv : ∀ ij : Fin n × Fin m, HasDerivAt (g ij)
      ((Real.log q : ℂ) * ((α ij.1 : ℂ) * (β ij.2 : ℂ) * (q : ℂ) ^ (-s))) s := fun ij ↦ by
    have hsub : HasDerivAt (g ij)
        (0 - (α ij.1 : ℂ) * (β ij.2 : ℂ) * ((q : ℂ) ^ (-s) * Complex.log (q : ℂ) * (-1))) s :=
      (hasDerivAt_const s (1 : ℂ)).sub
        (((hasDerivAt_id s).neg.const_cpow (c := (q : ℂ)) (Or.inl hqc)).const_mul
          ((α ij.1 : ℂ) * (β ij.2 : ℂ)))
    rw [← Complex.ofReal_log hq0.le] at hsub
    exact (show 0 - (α ij.1 : ℂ) * (β ij.2 : ℂ) * ((q : ℂ) ^ (-s) * (Real.log q : ℂ) * (-1)) =
      (Real.log q : ℂ) * ((α ij.1 : ℂ) * (β ij.2 : ℂ) * (q : ℂ) ^ (-s)) by ring) ▸ hsub
  have hprod := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin n × Fin m)))
    fun ij _ ↦ hgderiv ij
  rw [hfeq]
  simpa only [smul_eq_mul, g] using hprod
theorem logDeriv_localInverseEulerFactor {n m : ℕ} {q : ℝ} {α : Fin n → ℂˣ} {β : Fin m → ℂˣ}
    (hα : IsJacquetShalikaBounded q α) (hβ : IsJacquetShalikaBounded q β) {s : ℂ} (hs : 1 ≤ s.re) :
    deriv (localInverseEulerFactor q α β) s / localInverseEulerFactor q α β s =
      localLogDerivSeries q α β s := by
  have hq0 : 0 < q := zero_lt_one.trans hα.1
  let g : Fin n × Fin m → ℂ := fun ij ↦ 1 - (α ij.1 : ℂ) * (β ij.2 : ℂ) * (q : ℂ) ^ (-s)
  have hgne : ∀ ij : Fin n × Fin m, g ij ≠ 0 := fun ij hzero ↦ by
    have hlt := norm_root_mul_cpow_lt_one_of_re_ge_one hα hβ hs ij.1 ij.2
    rw [(sub_eq_zero.mp hzero).symm, norm_one] at hlt
    exact lt_irrefl 1 hlt
  rw [(hasDerivAt_localInverseEulerFactor hq0 α β s).deriv,
    show localInverseEulerFactor q α β s = ∏ ij : Fin n × Fin m, g ij by
      simp [localInverseEulerFactor, g, Fintype.prod_prod_type]]
  have hquot : (∑ ij : Fin n × Fin m,
        (∏ kl ∈ (Finset.univ : Finset (Fin n × Fin m)).erase ij, g kl) *
          ((Real.log q : ℂ) * ((α ij.1 : ℂ) * (β ij.2 : ℂ) * (q : ℂ) ^ (-s)))) /
        (∏ ij : Fin n × Fin m, g ij) =
      (Real.log q : ℂ) * ∑ ij : Fin n × Fin m,
        ((α ij.1 : ℂ) * (β ij.2 : ℂ) * (q : ℂ) ^ (-s)) / g ij := by
    rw [Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    have hrest_ne : (∏ kl ∈ Finset.univ.erase ij, g kl) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun kl _ ↦ hgne kl
    rw [(Finset.mul_prod_erase Finset.univ g (Finset.mem_univ ij)).symm]
    field_simp [hgne ij, hrest_ne]
  rw [hquot, localLogDerivSeries]
  congr 1
  have hgeom : ∀ ij : Fin n × Fin m,
      HasSum (fun k : ℕ ↦ ((α ij.1 : ℂ) * (β ij.2 : ℂ) * (q : ℂ) ^ (-s)) ^ (k + 1))
        (((α ij.1 : ℂ) * (β ij.2 : ℂ) * (q : ℂ) ^ (-s)) / g ij) := fun ij ↦ by
    simpa [pow_succ', div_eq_mul_inv, g] using
      (hasSum_geometric_of_norm_lt_one
        (norm_root_mul_cpow_lt_one_of_re_ge_one hα hβ hs ij.1 ij.2)).mul_left
        ((α ij.1 : ℂ) * (β ij.2 : ℂ) * (q : ℂ) ^ (-s))
  have hsum_ij := hasSum_sum (s := (Finset.univ : Finset (Fin n × Fin m))) fun ij _ ↦ hgeom ij
  rw [← hsum_ij.tsum_eq]
  congr 1
  ext k
  rw [Fintype.sum_prod_type, satakePowerTrace, satakePowerTrace]
  simp_rw [show ∀ (i : Fin n) (j : Fin m),
      ((α i : ℂ) * (β j : ℂ) * (q : ℂ) ^ (-s)) ^ (k + 1) =
        (α i : ℂ) ^ (k + 1) * (β j : ℂ) ^ (k + 1) * (q : ℂ) ^ (-(((k + 1 : ℕ) : ℂ) * s)) from
    fun i j ↦ by
      rw [mul_pow, mul_pow, ofReal_pos_cpow_pow hq0 (-s) (k + 1),
        show ((k + 1 : ℕ) : ℂ) * (-s) = -(((k + 1 : ℕ) : ℂ) * s) by ring]]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
theorem neg_logDeriv_localEulerFactor {n m : ℕ} {q : ℝ} {α : Fin n → ℂˣ} {β : Fin m → ℂˣ}
    (hα : IsJacquetShalikaBounded q α) (hβ : IsJacquetShalikaBounded q β) {s : ℂ} (hs : 1 ≤ s.re) :
    -deriv (localEulerFactor q α β) s / localEulerFactor q α β s = localLogDerivSeries q α β s := by
  have hP := hasDerivAt_localInverseEulerFactor (zero_lt_one.trans hα.1) α β s
  have hPne := localInverseEulerFactor_ne_zero_of_re_ge_one hα hβ hs
  have hL : HasDerivAt (localEulerFactor q α β)
      (-deriv (localInverseEulerFactor q α β) s / localInverseEulerFactor q α β s ^ 2) s :=
    hP.deriv ▸ hP.inv hPne
  rw [hL.deriv, localEulerFactor, ← logDeriv_localInverseEulerFactor hα hβ hs]
  field_simp [hPne]
theorem localInverseEulerFactor_rankTwo_boundary_eq_zero {q : ℝ} (hq : 1 < q) :
    let αb := rankTwoComplementarySatake q (zero_lt_one.trans hq) (1 / 2)
    (∀ i : Fin 2, |Real.log ‖((αb i : ℂˣ) : ℂ)‖ / Real.log q| ≤ 1 / 2) ∧
      localInverseEulerFactor q αb αb 1 = 0 ∧ ¬ IsUnit (localInverseEulerFactor q αb αb 1) := by
  intro αb
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlogq : Real.log q ≠ 0 := (Real.log_pos hq).ne'
  have hbd : ∀ i : Fin 2, |Real.log ‖((αb i : ℂˣ) : ℂ)‖ / Real.log q| ≤ 1 / 2 := fun i ↦ by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [show αb 0 = realRpowUnit q hq0 (1 / 2) by simp [αb, rankTwoComplementarySatake],
        norm_realRpowUnit, Real.log_rpow hq0, mul_div_cancel_right₀ _ hlogq,
        abs_of_pos (by norm_num)]
    · rw [show αb 1 = realRpowUnit q hq0 (-(1 / 2)) by simp [αb, rankTwoComplementarySatake],
        norm_realRpowUnit, Real.log_rpow hq0, mul_div_cancel_right₀ _ hlogq, abs_neg,
        abs_of_pos (by norm_num)]
  have hzero : localInverseEulerFactor q αb αb 1 = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2))
      (Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)) ?_)
    have h0 : ((αb 0 : ℂˣ) : ℂ) = ((q ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      simp [αb, rankTwoComplementarySatake, realRpowUnit]
    rw [h0, ← Complex.ofReal_mul, ← Real.rpow_add hq0]
    norm_num
    rw [Complex.cpow_neg_one, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hq0.ne'), sub_self]
  exact ⟨hbd, hzero, fun hu ↦ hu.ne_zero hzero⟩
/-- Unramified $S$-partial Rankin–Selberg Dirichlet coefficients $a^S_{A \times B}(d)$. -/
def partialRankinCoeff {n m : ℕ} (S : Finset ℕ) (A : ℕ → Fin n → ℂˣ) (B : ℕ → Fin m → ℂˣ) (d : ℕ) :
  ℂ := if d = 0 then 0 else if Disjoint d.primeFactors S then ∏ p ∈ d.primeFactors,
  localRankinDirichletCoeff (A p) (B p) (d.factorization p) else 0
/-- Global $S$-partial Rankin–Selberg Dirichlet series $L^S(s, A \times B)$. -/
noncomputable def partialRankinLSeries {n m : ℕ} (S : Finset ℕ) (A : ℕ → Fin n → ℂˣ) (B : ℕ → Fin m
  → ℂˣ) (s : ℂ) : ℂ := LSeries (partialRankinCoeff S A B) s
@[scoped simp] theorem partialRankinCoeff_one {n m : ℕ} (S : Finset ℕ) (A : ℕ → Fin n → ℂˣ)
    (B : ℕ → Fin m → ℂˣ) : partialRankinCoeff S A B 1 = 1 := by simp [partialRankinCoeff]
theorem partialRankinCoeff_prime_of_not_mem {n m : ℕ} (S : Finset ℕ) (A : ℕ → Fin n → ℂˣ)
    (B : ℕ → Fin m → ℂˣ) {p : ℕ} (hp : p.Prime) (hpS : p ∉ S) :
    partialRankinCoeff S A B p = satakePowerTrace (A p) 1 * satakePowerTrace (B p) 1 := by
  simp [partialRankinCoeff, hp.ne_zero, hp.primeFactors, hpS, hp.factorization_self,
    localRankinDirichletCoeff_one]
theorem partialRankinCoeff_mul_of_coprime {n m : ℕ} (S : Finset ℕ) (A : ℕ → Fin n → ℂˣ)
    (B : ℕ → Fin m → ℂˣ) {d₁ d₂ : ℕ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) (hcop : Nat.Coprime d₁ d₂) :
    partialRankinCoeff S A B (d₁ * d₂) =
      partialRankinCoeff S A B d₁ * partialRankinCoeff S A B d₂ := by
  have hmul0 : d₁ * d₂ ≠ 0 := mul_ne_zero hd₁ hd₂
  have hpdisj : Disjoint d₁.primeFactors d₂.primeFactors := hcop.disjoint_primeFactors
  simp only [partialRankinCoeff, hd₁, hd₂, hmul0, ↓reduceIte, hcop.primeFactors_mul,
    Finset.disjoint_union_left]
  by_cases h1 : Disjoint d₁.primeFactors S
  · by_cases h2 : Disjoint d₂.primeFactors S
    · simp only [h1, h2, and_self, ↓reduceIte]
      rw [Finset.prod_union hpdisj, Nat.factorization_mul hd₁ hd₂]
      exact congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun p hp ↦ by
          simp [Finsupp.add_apply, Finsupp.notMem_support_iff.mp
            (Nat.support_factorization d₂ ▸ Finset.disjoint_left.mp hpdisj hp)])
        (Finset.prod_congr rfl fun p hp ↦ by
          simp [Finsupp.add_apply, Finsupp.notMem_support_iff.mp
            (Nat.support_factorization d₁ ▸ Finset.disjoint_right.mp hpdisj hp)])
    · simp [h1, h2]
  · simp [h1]
private theorem summable_pi_rpow {ι : Type*} [Fintype ι] {σ : ℝ} (hσ : 1 < σ) :
    Summable fun u : ι → ℕ ↦ ∏ x : ι, (u x : ℝ) ^ (-σ) := by
  classical
  have hg_nn : ∀ k : ℕ, 0 ≤ (k : ℝ) ^ (-σ) := fun k ↦ Real.rpow_nonneg (Nat.cast_nonneg k) _
  have hg_sum : Summable fun k : ℕ ↦ (k : ℝ) ^ (-σ) := Real.summable_nat_rpow.mpr (by linarith)
  suffices hfin : ∀ N : ℕ, Summable fun v : Fin N → ℕ ↦ ∏ r : Fin N, (v r : ℝ) ^ (-σ) by
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    refine ((Equiv.arrowCongr e (Equiv.refl ℕ)).summable_iff.mpr
      (hfin (Fintype.card ι))).congr fun u ↦ ?_
    dsimp only [Function.comp_def, Equiv.arrowCongr_apply, Equiv.refl_apply]
    exact Equiv.prod_comp e.symm fun x ↦ (u x : ℝ) ^ (-σ)
  intro N
  induction N with
  | zero => exact (hasSum_fintype _).summable
  | succ N ih =>
    have hprod := Summable.mul_of_nonneg hg_sum ih hg_nn
      (fun v ↦ Finset.prod_nonneg fun r _ ↦ hg_nn (v r))
    refine (((Fin.consEquiv fun _ ↦ ℕ).symm).summable_iff.mpr hprod).congr fun v ↦ ?_
    rw [Fin.prod_univ_succ]
    rfl
private theorem real_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (p : ℝ) : (∏ x ∈ s, f x) ^ p = ∏ x ∈ s, f x ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)),
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]
private theorem real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) : ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx)))
      (Finset.prod_nonneg fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))
theorem lSeriesSummable_partialRankinCoeff_of_unitary {n m : ℕ} (S : Finset ℕ)
    {A : ℕ → Fin n → ℂˣ} {B : ℕ → Fin m → ℂˣ}
    (hA : ∀ p : ℕ, p.Prime → p ∉ S → IsUnitarySatake (A p))
    (hB : ∀ p : ℕ, p.Prime → p ∉ S → IsUnitarySatake (B p))
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (partialRankinCoeff S A B) s := by
  classical
  let ι := Fin n × Fin m
  let w : (ι → ℕ) → ℝ := fun u ↦ ∏ x : ι, (u x : ℝ) ^ (-s.re)
  have hw_nn : ∀ u : ι → ℕ, 0 ≤ w u :=
    fun u ↦ Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hw_sum : Summable w := summable_pi_rpow hs
  rw [LSeriesSummable, ← summable_norm_iff]
  refine summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := ∑' u : ι → ℕ, w u) fun F ↦ ?_
  let fiber : ℕ → Finset (ι → ℕ) := fun d ↦ if d = 0 then ∅
    else (Fintype.piFinset fun _ : ι ↦ Finset.Icc 1 d).filter fun u ↦ (∏ x : ι, u x) = d
  have hdisj : (F : Set ℕ).PairwiseDisjoint fiber := fun d₁ _ d₂ _ hne ↦
    Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ hne (if hd₁ : d₁ = 0 then by simp [fiber, hd₁] at hu₁
      else if hd₂ : d₂ = 0 then by simp [fiber, hd₂] at hu₂ else by
        simp only [fiber, hd₁, hd₂, ↓reduceIte, Finset.mem_filter] at hu₁ hu₂
        exact hu₁.2.symm.trans hu₂.2)
  have hterm_le : ∀ d ∈ F, ‖LSeries.term (partialRankinCoeff S A B) s d‖ ≤ ∑ u ∈ fiber d, w u := by
    intro d _
    by_cases hd0 : d = 0
    · simp [hd0, fiber]
    · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
      rw [LSeries.term_of_ne_zero hd0, norm_div, Complex.norm_natCast_cpow_of_pos hdpos,
        div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg d)]
      by_cases hdisjS : Disjoint d.primeFactors S
      · have hc_le : ‖partialRankinCoeff S A B d‖ ≤ (fiber d).card := by
          simp only [partialRankinCoeff, hd0, hdisjS, ↓reduceIte, norm_prod]
          have hcard_loc : ∀ p ∈ d.primeFactors,
              ‖localRankinDirichletCoeff (A p) (B p) (d.factorization p)‖ ≤
                ((finsetMultiIndices (Finset.univ : Finset ι) (d.factorization p)).card : ℝ) :=
            fun p hp ↦ by
              have hnotS := Finset.disjoint_left.mp hdisjS hp
              have hAp := hA p (Nat.prime_of_mem_primeFactors hp) hnotS
              have hBp := hB p (Nat.prime_of_mem_primeFactors hp) hnotS
              refine (norm_sum_le _ _).trans (le_of_eq ((Finset.sum_congr rfl fun E _ ↦ ?_).trans
                (by rw [Finset.sum_const, nsmul_eq_mul, mul_one])))
              rw [norm_prod]
              exact Finset.prod_eq_one fun ij _ ↦ by
                rw [norm_pow, norm_mul, hAp ij.1, hBp ij.2, mul_one, one_pow]
          refine (real_prod_le_prod _ _ _ (fun _ _ ↦ norm_nonneg _) hcard_loc).trans ?_
          rw [← Nat.cast_prod, ← Finset.card_pi]
          let phi : (∀ p ∈ d.primeFactors, ι → ℕ) → (ι → ℕ) := fun fam x ↦
            ∏ p ∈ d.primeFactors, p ^ (if hp : p ∈ d.primeFactors then fam p hp x else 0)
          exact_mod_cast Finset.card_le_card_of_injOn phi
            (fun fam hfam ↦ by
              have hfam' := Finset.mem_pi.mp (Finset.mem_coe.mp hfam)
              simp only [fiber, hd0, ↓reduceIte, Finset.mem_coe, Finset.mem_filter,
                Fintype.mem_piFinset, Finset.mem_Icc]
              have hprod_eq : (∏ x : ι, phi fam x) = d := by
                dsimp [phi]
                rw [Finset.prod_comm]
                refine (Finset.prod_congr rfl fun p hp ↦ ?_).trans
                  ((Nat.prod_factorization_eq_prod_primeFactors (· ^ ·)).symm.trans
                    (Nat.prod_factorization_pow_eq_self hd0))
                simp only [hp, ↓reduceDIte, Finset.prod_pow_eq_pow_sum,
                  (mem_finsetMultiIndices_iff.mp (hfam' p hp)).2]
              exact ⟨fun x ↦ ⟨Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp ↦
                pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero),
                Nat.le_of_dvd hdpos (hprod_eq ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ x))⟩,
                hprod_eq⟩)
            (fun fam₁ _ fam₂ _ heq ↦ by
              ext p hp x
              have hfact : ∀ fam : ∀ q ∈ d.primeFactors, ι → ℕ,
                  (phi fam x).factorization p = fam p hp x := fun fam ↦ by
                dsimp [phi]
                rw [Nat.factorization_prod fun q hq ↦
                  pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero,
                  Finsupp.finsetSum_apply, Finset.sum_eq_single p]
                · simp [hp, (Nat.prime_of_mem_primeFactors hp).factorization_pow]
                · exact fun q hq hqp ↦ by
                    simp [hq, (Nat.prime_of_mem_primeFactors hq).factorization_pow,
                      Finsupp.single_eq_of_ne hqp.symm]
                · exact fun hpnot ↦ absurd hp hpnot
              rw [← hfact fam₁, ← hfact fam₂, congrFun heq x])
        have hd_nn : 0 ≤ (d : ℝ) ^ (-s.re) := Real.rpow_nonneg (Nat.cast_nonneg d) _
        have hfw : ∀ u ∈ fiber d, w u = (d : ℝ) ^ (-s.re) := fun u hu ↦ by
          simp only [fiber, hd0, ↓reduceIte, Finset.mem_filter] at hu
          dsimp [w]
          rw [← hu.2, Nat.cast_prod, real_prod_rpow _ _ fun _ _ ↦ Nat.cast_nonneg _]
        refine (mul_le_mul_of_nonneg_right hc_le hd_nn).trans_eq ?_
        rw [Finset.sum_congr rfl hfw, Finset.sum_const, nsmul_eq_mul]
      · simp only [partialRankinCoeff, hd0, hdisjS, ↓reduceIte, norm_zero, zero_mul]
        exact Finset.sum_nonneg fun u _ ↦ hw_nn u
  exact (Finset.sum_le_sum hterm_le).trans
    ((Finset.sum_biUnion hdisj).symm.le.trans
      (hw_sum.sum_le_tsum (F.biUnion fiber) fun u _ ↦ hw_nn u))
theorem isLocalContragredient_iff_powerTrace_eq {n m : ℕ} (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) :
    IsLocalContragredient α β ↔ ∀ k : ℕ, 1 ≤ k → k ≤ n + m →
        satakePowerTrace α k = satakePowerTrace (satakeContragredient β) k := by
  classical
  refine ⟨fun h k _ _ ↦ satakePowerTrace_eq_of_satakeMultiset_eq h k, fun hpow ↦ ?_⟩
  rw [IsLocalContragredient, Multiset.ext]
  let U : Finset ℂˣ := Finset.univ.image α ∪ Finset.univ.image (satakeContragredient β)
  have hcardU : U.card ≤ n + m := (Finset.card_union_le _ _).trans
    ((add_le_add Finset.card_image_le Finset.card_image_le).trans (by simp))
  let e : Fin U.card ≃ U := (Finset.equivFin U).symm
  let v : Fin U.card → ℂ := fun r ↦ ((e r).1 : ℂ)
  have hv_inj : Function.Injective v := fun _ _ hv ↦ e.injective (Subtype.ext (Units.ext hv))
  let c : Fin U.card → ℂ := fun r ↦
    (((Multiset.count (e r).1 (satakeMultiset α) : ℕ) : ℂ) -
      ((Multiset.count (e r).1 (satakeMultiset (satakeContragredient β)) : ℕ) : ℂ)) * v r
  have hmulVec : (Matrix.vandermonde v).transpose *ᵥ c = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    have htrace := hpow ((j : ℕ) + 1) (Nat.succ_le_succ (Nat.zero_le _))
      (le_trans (Nat.succ_le_of_lt j.2) hcardU)
    have hsum_m : ∀ {rk : ℕ} (γ : Fin rk → ℂˣ) (hγ : ∀ i : Fin rk, γ i ∈ U),
        satakePowerTrace γ ((j : ℕ) + 1) =
          ∑ r : Fin U.card, ((Multiset.count (e r).1 (satakeMultiset γ) : ℕ) : ℂ) *
            v r ^ ((j : ℕ) + 1) := fun γ hγ ↦ by
      have hsup : (satakeMultiset γ).toFinset ⊆ U := fun z hz ↦ by
        rcases Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz) with ⟨i, _, rfl⟩
        exact hγ i
      rw [satakePowerTrace_eq_multiset_sum, Finset.sum_multiset_map_count,
        Finset.sum_subset hsup fun z _ hznot ↦ by
          simp [Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hznot)]]
      simp only [nsmul_eq_mul]
      rw [← Finset.sum_attach U]
      exact (Finset.univ_eq_attach U ▸ Equiv.sum_comp e fun z : U ↦
        ((Multiset.count z.1 (satakeMultiset γ) : ℕ) : ℂ) * (z.1 : ℂ) ^ ((j : ℕ) + 1)).symm
    have hdiff := sub_eq_zero.mpr htrace
    rw [hsum_m α fun i ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem α (Finset.mem_univ i)),
      hsum_m (satakeContragredient β) fun i ↦
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      ← Finset.sum_sub_distrib] at hdiff
    rw [← hdiff]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [c, pow_succ]
    ring
  have hdet : ((Matrix.vandermonde v).transpose).det ≠ 0 :=
    (Matrix.det_transpose (Matrix.vandermonde v)) ▸ Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj
  have hc0 : c = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmulVec
  intro z
  by_cases hzU : z ∈ U
  · have hcr : c (e.symm ⟨z, hzU⟩) = 0 := congrFun hc0 (e.symm ⟨z, hzU⟩)
    simp only [c, v, Equiv.apply_symm_apply] at hcr
    exact Nat.cast_injective
      (sub_eq_zero.mp ((mul_eq_zero.mp hcr).resolve_right (Units.ne_zero z)))
  · have hnot : ∀ {rk : ℕ} (γ : Fin rk → ℂˣ), (∀ i, γ i ∈ U) → z ∉ satakeMultiset γ :=
      fun _ h hm ↦ by
        rcases Multiset.mem_map.mp hm with ⟨i, _, rfl⟩
        exact hzU (h i)
    rw [Multiset.count_eq_zero.mpr (hnot α fun i ↦
        Finset.mem_union_left _ (Finset.mem_image_of_mem α (Finset.mem_univ i))),
      Multiset.count_eq_zero.mpr (hnot (satakeContragredient β) fun i ↦
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))]
theorem isLocalContragredient_iff_forall_powerTrace_eq {n m : ℕ} (α : Fin n → ℂˣ) (β : Fin m → ℂˣ) :
  IsLocalContragredient α β ↔ ∀ k : ℕ, 1 ≤ k → satakePowerTrace α k = satakePowerTrace
  (satakeContragredient β) k := ⟨fun h k _ ↦ satakePowerTrace_eq_of_satakeMultiset_eq h k, fun hall
  ↦ (isLocalContragredient_iff_powerTrace_eq α β).mpr fun k hk _ ↦ hall k hk⟩
theorem IsLocalContragredient.rank_eq {n m : ℕ} {α : Fin n → ℂˣ} {β : Fin m → ℂˣ}
    (h : IsLocalContragredient α β) : n = m := by
  simpa [card_satakeMultiset] using congrArg Multiset.card h
theorem IsLocalContragredient.symm {n m : ℕ} {α : Fin n → ℂˣ} {β : Fin m → ℂˣ}
    (h : IsLocalContragredient α β) : IsLocalContragredient β α := by
  rw [IsLocalContragredient, satakeMultiset, satakeMultiset] at h ⊢
  have hinv := congrArg (Multiset.map fun z : ℂˣ ↦ z⁻¹) h
  have hfn : ((fun z : ℂˣ ↦ z⁻¹) ∘ satakeContragredient β) = β := funext fun j ↦ inv_inv (β j)
  rw [Multiset.map_map, Multiset.map_map, hfn] at hinv
  exact hinv.symm
theorem IsContragredientOutside.rank_eq {n m : ℕ} {S : Finset ℕ} {A : ℕ → Fin n → ℂˣ}
    {B : ℕ → Fin m → ℂˣ} (h : IsContragredientOutside S A B) : n = m := by
  obtain ⟨p, hp_le, hp_prime⟩ := Nat.exists_infinite_primes (S.sup id + 1)
  refine (h p hp_prime fun hmem ↦ ?_).rank_eq
  have hle : p ≤ S.sup id := Finset.le_sup (f := id) hmem
  omega
theorem IsContragredientOutside.symm {n m : ℕ} {S : Finset ℕ} {A : ℕ → Fin n → ℂˣ} {B : ℕ → Fin m →
  ℂˣ} (h : IsContragredientOutside S A B) : IsContragredientOutside S B A := fun p hp hpS ↦ (h p hp
  hpS).symm
theorem isLocalContragredient_satakeContragredient {n : ℕ} (α : Fin n → ℂˣ) :
    IsLocalContragredient α (satakeContragredient α) := by simp [IsLocalContragredient]
theorem isLocalContragredient_of_perm {n : ℕ} (α : Fin n → ℂˣ) (σ : Equiv.Perm (Fin n)) :
    IsLocalContragredient α (fun i ↦ (α (σ i))⁻¹) := by
  unfold IsLocalContragredient satakeMultiset
  conv_lhs => rw [← congrArg Finset.val (Finset.map_univ_equiv σ), Finset.map_val, Multiset.map_map]
  exact congrArg (Multiset.map · Finset.univ.val) (funext fun i ↦ (inv_inv (α (σ i))).symm)
theorem isLocalContragredient_rankTwo_imag :
    IsLocalContragredient rankTwoImagSatake rankTwoNegImagSatake := by
  have hcont : satakeContragredient rankTwoNegImagSatake = rankTwoImagSatake := funext fun i ↦ by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · exact Units.ext (by
        simp [satakeContragredient, rankTwoNegImagSatake, rankTwoImagSatake, negImagUnit, imagUnit])
    · exact Units.ext (by simp [satakeContragredient, rankTwoNegImagSatake, rankTwoImagSatake])
  rw [IsLocalContragredient, hcont]
theorem isContragredientOutside_familyContragredient {n : ℕ} (S : Finset ℕ) (A : ℕ → Fin n → ℂˣ) :
  IsContragredientOutside S A (familyContragredient A) := fun p _ _ ↦
  isLocalContragredient_satakeContragredient (A p)
theorem isContragredientOutside_rankTwo_imag (S : Finset ℕ) : IsContragredientOutside S (fun _ ↦
  rankTwoImagSatake) (fun _ ↦ rankTwoNegImagSatake) := fun _ _ _ ↦
  isLocalContragredient_rankTwo_imag
theorem isContragredientOutside_of_perm_family {n : ℕ} (S : Finset ℕ) (A : ℕ → Fin n → ℂˣ) (σ : ℕ →
  Equiv.Perm (Fin n)) : IsContragredientOutside S A (fun p i ↦ (A p (σ p i))⁻¹) := fun p _ _ ↦
  isLocalContragredient_of_perm (A p) (σ p)
/-- Rapid upper-tail kernel on $(1, \infty)$ satisfying $|\psi(t)| \le C e^{-c t}$ for $t > 1$. -/
def IsRapidUpperTail (ψ : ℝ → ℂ) : Prop := AEStronglyMeasurable ψ (volume.restrict (Set.Ioi (1 :
  ℝ))) ∧ ∃ C > 0, ∃ c > 0, ∀ t : ℝ, 1 < t → ‖ψ t‖ ≤ C * Real.exp (-c * t)
/-- Upper-tail Mellin transform $\mathcal{M}_+(\psi, s) = \int_1^\infty \psi(t) t^{s-1}\,dt$. -/
noncomputable def upperMellin (ψ : ℝ → ℂ) (s : ℂ) : ℂ := ∫ t : ℝ in Set.Ioi (1 : ℝ), ψ t * (t : ℂ) ^
  (s - 1)
/-- Completed mirabolic Eisenstein integral with poles at $s = 1$ and $s = 0$. -/
noncomputable def mirabolicEisenstein (F F_dual : ℝ → ℂ) (vol Φ₀ Φ_hat₀ s : ℂ) : ℂ := upperMellin F
  s + upperMellin F_dual (1 - s) + vol * Φ_hat₀ / (s - 1) - vol * Φ₀ / s
/-- Simple pole at $z_0$: $\lim_{s \to z_0, s \ne z_0} (s - z_0) f(s) = R \ne 0$. -/
def HasSimplePoleAt (z₀ : ℂ) (f : ℂ → ℂ) : Prop := ∃ R : ℂ, R ≠ 0 ∧ Tendsto (fun s : ℂ ↦ (s - z₀) *
  f s) (𝓝[≠] z₀) (𝓝 R)
/-- Vanishing punctured $(s - z_0)$-limit $\lim_{s \to z_0, s \ne z_0} (s - z_0) f(s) = 0$. -/
def HasZeroSimpleResidueAt (z₀ : ℂ) (f : ℂ → ℂ) : Prop := Tendsto (fun s : ℂ ↦ (s - z₀) * f s) (𝓝[≠]
  z₀) (𝓝 0)
theorem isRapidUpperTail_zero : IsRapidUpperTail 0 :=
  ⟨aestronglyMeasurable_zero, 1, zero_lt_one, 1, zero_lt_one, fun _ _ ↦ by
    simp [le_of_lt (Real.exp_pos _)]⟩
theorem isRapidUpperTail_exp_neg {c : ℝ} (hc : 0 < c) :
    IsRapidUpperTail (fun t : ℝ ↦ ((Real.exp (-c * t) : ℝ) : ℂ)) :=
  ⟨(Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).aestronglyMeasurable,
    1, zero_lt_one, c, hc, fun _ _ ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]⟩
theorem isRapidUpperTail_exp_neg_one : IsRapidUpperTail (fun t : ℝ ↦ ((Real.exp (-1 * t) : ℝ) : ℂ))
  := isRapidUpperTail_exp_neg zero_lt_one
private theorem rapid_indicator_isBigO {ψ : ℝ → ℂ} (hψ : IsRapidUpperTail ψ) (s : ℂ) :
    let g := Set.indicator (Set.Ioi (1 : ℝ)) ψ
    LocallyIntegrableOn g (Set.Ioi (0 : ℝ)) volume ∧
      g =O[atTop] (· ^ (-(s.re + 1))) ∧ g =O[𝓝[>] (0 : ℝ)] (· ^ (-(s.re - 1))) := by
  intro g
  rcases hψ with ⟨hmeas, C, hC, c, hc, hbd⟩
  have hm0 : AEStronglyMeasurable g volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr hmeas
  refine ⟨(locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr fun K _ hKcomp ↦ ?_, ?_, ?_⟩
  · refine (integrableOn_const (hs := hKcomp.measure_lt_top.ne) (C := C)).mono' hm0.restrict ?_
    rw [ae_restrict_iff' hKcomp.measurableSet]
    filter_upwards with t _
    by_cases ht1 : 1 < t
    · simp only [g, Set.mem_Ioi.mpr ht1, Set.indicator_of_mem]
      exact (hbd t ht1).trans ((mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.mpr (by nlinarith)) hC.le).trans_eq (mul_one C))
    · simp only [g, show t ∉ Set.Ioi (1 : ℝ) from ht1, not_false_eq_true,
        Set.indicator_of_notMem, norm_zero]
      exact hC.le
  · refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [Filter.eventually_gt_atTop (1 : ℝ),
      (isLittleO_rpow_exp_pos_mul_atTop (s.re + 1) hc).bound zero_lt_one] with t ht1 hxp
    have ht0 : 0 < t := zero_lt_one.trans ht1
    rw [one_mul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht0 _),
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hxp
    simp only [g, Set.mem_Ioi.mpr ht1, Set.indicator_of_mem,
      Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    refine (hbd t ht1).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rwa [Real.rpow_neg ht0.le, le_inv_comm₀ (Real.exp_pos _) (Real.rpow_pos_of_pos ht0 _),
      ← Real.exp_neg, show -(-c * t) = c * t by ring]
  · refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    simp [g, Set.mem_Ioi, not_lt.mpr ht.2.le]
private theorem integrableOn_upperMellin {ψ : ℝ → ℂ} (hψ : IsRapidUpperTail ψ) (s : ℂ) :
    IntegrableOn (fun t : ℝ ↦ ψ t * (t : ℂ) ^ (s - 1)) (Set.Ioi (1 : ℝ)) volume := by
  rcases rapid_indicator_isBigO hψ s with ⟨hloc, htop, hbot⟩
  have hmc : MellinConvergent (Set.indicator (Set.Ioi (1 : ℝ)) ψ) s :=
    mellinConvergent_of_isBigO_rpow hloc htop (by linarith) hbot (by linarith)
  refine (hmc.mono_set (Set.Ioi_subset_Ioi zero_le_one)).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  simp [Set.mem_Ioi.mp ht, mul_comm]
theorem upperMellin_eq_mellin_indicator (ψ : ℝ → ℂ) (s : ℂ) :
    upperMellin ψ s = mellin (Set.indicator (Set.Ioi (1 : ℝ)) ψ) s := by
  rw [upperMellin, mellin]
  have hind : (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • Set.indicator (Set.Ioi (1 : ℝ)) ψ t) =
      Set.indicator (Set.Ioi (1 : ℝ)) (fun t : ℝ ↦ ψ t * (t : ℂ) ^ (s - 1)) := funext fun t ↦ by
    by_cases ht : t ∈ Set.Ioi (1 : ℝ)
    · simp [ht, mul_comm]
    · simp [ht]
  rw [hind, MeasureTheory.integral_indicator measurableSet_Ioi,
    MeasureTheory.Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi zero_le_one)]
theorem differentiable_upperMellin {ψ : ℝ → ℂ} (hψ : IsRapidUpperTail ψ) :
    Differentiable ℂ (upperMellin ψ) := fun s ↦ by
  rw [funext fun w ↦ upperMellin_eq_mellin_indicator ψ w]
  rcases rapid_indicator_isBigO hψ s with ⟨hloc, htop, hbot⟩
  exact mellin_differentiableAt_of_isBigO_rpow hloc htop (by linarith) hbot (by linarith)
theorem upperMellin_bounded_on_strip {ψ : ℝ → ℂ} (hψ : IsRapidUpperTail ψ) (σ₁ σ₂ : ℝ) :
    ∃ M > 0, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → ‖upperMellin ψ s‖ ≤ M := by
  rcases hψ with ⟨_, C, hC, c, hc, hbd⟩
  have hint_n : IntegrableOn
      (fun t : ℝ ↦ C * ‖((Real.exp (-c * t) : ℝ) : ℂ) * (t : ℂ) ^ ((σ₂ : ℂ) - 1)‖)
      (Set.Ioi (1 : ℝ)) volume :=
    (integrableOn_upperMellin (isRapidUpperTail_exp_neg hc) (σ₂ : ℂ)).norm.const_mul C
  have hint : IntegrableOn (fun t : ℝ ↦ C * (Real.exp (-c * t) * t ^ (σ₂ - 1)))
      (Set.Ioi (1 : ℝ)) volume := hint_n.congr_fun (fun t ht ↦ by
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), Complex.sub_re,
      Complex.ofReal_re, Complex.one_re]) measurableSet_Ioi
  let I := ∫ t : ℝ in Set.Ioi (1 : ℝ), C * (Real.exp (-c * t) * t ^ (σ₂ - 1))
  refine ⟨max I 0 + 1, by positivity, fun s _ hs₂ ↦ (norm_integral_le_integral_norm _).trans
    ((integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hint ?_).trans
      (by linarith [le_max_left I 0]))⟩
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_)
  have ht0 : 0 < t := zero_lt_one.trans ht
  dsimp only
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re]
  exact (mul_le_mul (hbd t ht)
    (Real.rpow_le_rpow_of_exponent_le (Set.mem_Ioi.mp ht).le (by linarith : s.re - 1 ≤ σ₂ - 1))
    (Real.rpow_nonneg ht0.le _) (by positivity)).trans_eq (by ring)
theorem mellin_eq_mirabolicEisenstein_of_poisson {F F_dual : ℝ → ℂ} (hF : IsRapidUpperTail F)
    (hFd : IsRapidUpperTail F_dual) (vol Φ₀ Φ_hat₀ : ℂ) (hpoisson : ∀ t : ℝ, 1 < t →
      F t⁻¹ = (t : ℂ) * F_dual t + vol * Φ_hat₀ * (t : ℂ) - vol * Φ₀) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ ↦ F t * (t : ℂ) ^ (s - 1)) (Set.Ioi (0 : ℝ)) volume ∧
      (∫ t : ℝ in Set.Ioi (0 : ℝ), F t * (t : ℂ) ^ (s - 1)) =
        mirabolicEisenstein F F_dual vol Φ₀ Φ_hat₀ s := by
  have hint_upper := integrableOn_upperMellin hF s
  have hint_dual : IntegrableOn (fun u : ℝ ↦ F_dual u * (u : ℂ) ^ (-s)) (Set.Ioi (1 : ℝ)) volume :=
    (integrableOn_upperMellin hFd (1 - s)).congr_fun
      (fun _ _ ↦ by rw [show (1 : ℂ) - s - 1 = -s by ring]) measurableSet_Ioi
  have hre_s : (-s).re < -1 := by linarith [Complex.neg_re s]
  have hre_s1 : (-s - 1).re < -1 := by
    linarith [Complex.sub_re (-s) 1, Complex.neg_re s, Complex.one_re]
  have hint_s := integrableOn_Ioi_cpow_of_lt hre_s zero_lt_one
  have hint_s1 := integrableOn_Ioi_cpow_of_lt hre_s1 zero_lt_one
  have hcongr : ∀ u ∈ Set.Ioi (1 : ℝ), F u⁻¹ * (u : ℂ) ^ (-s - 1) =
      F_dual u * (u : ℂ) ^ (-s) + vol * Φ_hat₀ * (u : ℂ) ^ (-s) -
        vol * Φ₀ * (u : ℂ) ^ (-s - 1) := fun u hu ↦ by
    have hu0 : 0 < u := zero_lt_one.trans hu
    rw [hpoisson u hu]
    have hpow1 : (u : ℂ) * (u : ℂ) ^ (-s - 1) = (u : ℂ) ^ (-s) := by
      calc (u : ℂ) * (u : ℂ) ^ (-s - 1) = (u : ℂ) ^ (1 : ℂ) * (u : ℂ) ^ (-s - 1) := by
            rw [Complex.cpow_one]
        _ = (u : ℂ) ^ ((1 : ℂ) + (-s - 1)) :=
            (Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu0.ne')).symm
        _ = (u : ℂ) ^ (-s) := by rw [show (1 : ℂ) + (-s - 1) = -s by ring]
    linear_combination (F_dual u + vol * Φ_hat₀) * hpow1
  have hint_inv_upper : IntegrableOn (fun u : ℝ ↦ F u⁻¹ * (u : ℂ) ^ (-s - 1))
      (Set.Ioi (1 : ℝ)) volume :=
    (((hint_dual.add (hint_s.const_mul (vol * Φ_hat₀))).sub
      (hint_s1.const_mul (vol * Φ₀)))).congr_fun (fun u hu ↦ (hcongr u hu).symm) measurableSet_Ioi
  let g := Set.indicator (Set.Ioo (0 : ℝ) 1) F
  have hind2 : ∀ u ∈ Set.Ioi (0 : ℝ), (u : ℂ) ^ (-s - 1) • g u⁻¹ =
      Set.indicator (Set.Ioi (1 : ℝ)) (fun x : ℝ ↦ F x⁻¹ * (x : ℂ) ^ (-s - 1)) u := fun u hu ↦ by
    by_cases hu1 : 1 < u
    · simp [g, hu1, inv_pos.mpr hu, inv_lt_one_of_one_lt₀ hu1, mul_comm]
    · have hnot1 : u⁻¹ ∉ Set.Ioo (0 : ℝ) 1 := fun hm ↦ hu1 ((inv_lt_one₀ hu).mp hm.2)
      dsimp only [g]
      rw [Set.indicator_of_notMem hnot1, smul_zero, Set.indicator_of_notMem hu1]
  have hmc_g : MellinConvergent g s := by
    have hmc_inv : MellinConvergent (fun u : ℝ ↦ g (u ^ (-1 : ℝ))) (-s) :=
      (((integrable_indicator_iff measurableSet_Ioi).mpr hint_inv_upper).integrableOn).congr_fun
        (fun u hu ↦ by
          dsimp only
          rw [Real.rpow_neg_one, ← hind2 u hu]) measurableSet_Ioi
    have hdiv : (-s) / ((-1 : ℝ) : ℂ) = s := by
      rw [Complex.ofReal_neg, Complex.ofReal_one, div_neg, div_one, neg_neg]
    exact hdiv ▸ (MellinConvergent.comp_rpow (a := -1) (by norm_num)).mp hmc_inv
  have hint_lower : IntegrableOn (fun t : ℝ ↦ F t * (t : ℂ) ^ (s - 1))
      (Set.Ioo (0 : ℝ) 1) volume :=
    (hmc_g.mono_set Set.Ioo_subset_Ioi_self).congr_fun
      (fun t ht ↦ by
        dsimp only [g]
        rw [smul_eq_mul, Set.indicator_of_mem ht, mul_comm]) measurableSet_Ioo
  have hint_Ioc := hint_lower.congr_set_ae Ioo_ae_eq_Ioc.symm
  refine ⟨Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1) ▸ hint_Ioc.union hint_upper, ?_⟩
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1),
    MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint_Ioc hint_upper,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hlow_eq : (∫ t : ℝ in Set.Ioo (0 : ℝ) 1, F t * (t : ℂ) ^ (s - 1)) =
      ∫ u : ℝ in Set.Ioi (1 : ℝ), F u⁻¹ * (u : ℂ) ^ (-s - 1) := by
    have hm1 : (∫ t : ℝ in Set.Ioo (0 : ℝ) 1, F t * (t : ℂ) ^ (s - 1)) = mellin g s := by
      rw [mellin]
      have hind : (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • g t) =
          Set.indicator (Set.Ioo (0 : ℝ) 1) (fun t : ℝ ↦ F t * (t : ℂ) ^ (s - 1)) :=
        funext fun t ↦ by
        by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
        · simp [g, ht, mul_comm]
        · simp [g, ht]
      rw [hind, MeasureTheory.integral_indicator measurableSet_Ioo,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioo,
        Set.inter_eq_left.mpr Set.Ioo_subset_Ioi_self]
    have hm2 := (mellin_comp_inv g (-s)).symm
    rw [neg_neg] at hm2
    rw [hm1, hm2, mellin,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hind2,
      MeasureTheory.integral_indicator measurableSet_Ioi,
      MeasureTheory.Measure.restrict_restrict measurableSet_Ioi,
      Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi zero_le_one)]
  have hsplit : (∫ u : ℝ in Set.Ioi (1 : ℝ), F_dual u * (u : ℂ) ^ (-s) +
        vol * Φ_hat₀ * (u : ℂ) ^ (-s) - vol * Φ₀ * (u : ℂ) ^ (-s - 1)) =
      (∫ u : ℝ in Set.Ioi (1 : ℝ), F_dual u * (u : ℂ) ^ (-s)) +
        vol * Φ_hat₀ * (∫ u : ℝ in Set.Ioi (1 : ℝ), (u : ℂ) ^ (-s)) -
        vol * Φ₀ * (∫ u : ℝ in Set.Ioi (1 : ℝ), (u : ℂ) ^ (-s - 1)) := by
    have hsub_i := MeasureTheory.integral_sub
      (hint_dual.add (hint_s.const_mul (vol * Φ_hat₀))) (hint_s1.const_mul (vol * Φ₀))
    simp only [Pi.add_apply] at hsub_i
    have hadd_i := MeasureTheory.integral_add hint_dual (hint_s.const_mul (vol * Φ_hat₀))
    rw [hsub_i, hadd_i, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  rw [hlow_eq, MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr, hsplit,
    integral_Ioi_cpow_of_lt hre_s zero_lt_one, integral_Ioi_cpow_of_lt hre_s1 zero_lt_one,
    show (∫ u : ℝ in Set.Ioi (1 : ℝ), F_dual u * (u : ℂ) ^ (-s)) = upperMellin F_dual (1 - s) from
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
        fun _ _ ↦ by rw [show (1 : ℂ) - s - 1 = -s by ring]]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ lt_irrefl 1 (by simp [h] at hs)
  have hs0 : s ≠ 0 := fun h ↦ by linarith [show s.re = 0 by simp [h]]
  have hs_ne1 : -s + 1 ≠ 0 := fun h ↦ hs1 (by linear_combination -h)
  simp only [Complex.ofReal_one, Complex.one_cpow, show -s - 1 + 1 = -s by ring,
    mirabolicEisenstein, upperMellin]
  field_simp [hs_ne1, hs1, hs0, neg_ne_zero.mpr hs0]
  ring
theorem mirabolicEisenstein_functional_equation (F F_dual : ℝ → ℂ) (vol Φ₀ Φ_hat₀ s : ℂ) :
    mirabolicEisenstein F_dual F vol Φ_hat₀ Φ₀ (1 - s) =
      mirabolicEisenstein F F_dual vol Φ₀ Φ_hat₀ s := by
  simp only [mirabolicEisenstein, show 1 - (1 - s) = s by ring]
  rw [show 1 - s - 1 = -s by ring, div_neg]
  linear_combination (by rw [show 1 - s = -(s - 1) by ring, div_neg, neg_neg] :
    -(vol * Φ_hat₀ / (1 - s)) = vol * Φ_hat₀ / (s - 1))
theorem differentiableAt_mirabolicEisenstein {F F_dual : ℝ → ℂ} (hF : IsRapidUpperTail F) (hFd :
  IsRapidUpperTail F_dual) (vol Φ₀ Φ_hat₀ : ℂ) {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
  DifferentiableAt ℂ (mirabolicEisenstein F F_dual vol Φ₀ Φ_hat₀) s := (((differentiable_upperMellin
  hF s).add ((differentiable_upperMellin hFd (1 - s)).comp s ((differentiableAt_const (1 : ℂ)).sub
  differentiableAt_id))).add ((differentiableAt_const (vol * Φ_hat₀)).div (differentiableAt_id.sub
  (differentiableAt_const 1)) (sub_ne_zero.mpr hs1))).sub ((differentiableAt_const (vol * Φ₀)).div
  differentiableAt_id hs0)
theorem tendsto_sub_one_mul_mirabolicEisenstein {F F_dual : ℝ → ℂ} (hF : IsRapidUpperTail F)
    (hFd : IsRapidUpperTail F_dual) (vol Φ₀ Φ_hat₀ : ℂ) :
    Tendsto (fun s : ℂ ↦ (s - 1) * mirabolicEisenstein F F_dual vol Φ₀ Φ_hat₀ s)
      (𝓝[≠] (1 : ℂ)) (𝓝 (vol * Φ_hat₀)) := by
  let hreg : ℂ → ℂ := fun s ↦ upperMellin F s + upperMellin F_dual (1 - s) - vol * Φ₀ / s
  have hcont : ContinuousAt hreg 1 :=
    (((differentiable_upperMellin hF 1).continuousAt.add
      (((differentiable_upperMellin hFd (1 - 1)).comp (1 : ℂ)
        ((differentiableAt_const 1).sub differentiableAt_id)).continuousAt)).sub
      (continuousAt_const.div continuousAt_id one_ne_zero))
  have hlim0 : Tendsto (fun s : ℂ ↦ (s - 1) * hreg s) (𝓝 (1 : ℂ)) (𝓝 0) := by
    simpa using (tendsto_id.sub (tendsto_const_nhds (x := (1 : ℂ)))).mul hcont.tendsto
  refine ((by simpa using (hlim0.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds :
      Tendsto (fun s : ℂ ↦ (s - 1) * hreg s + vol * Φ_hat₀)
        (𝓝[≠] (1 : ℂ)) (𝓝 (vol * Φ_hat₀)))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [mirabolicEisenstein, hreg]
  linear_combination -(mul_div_cancel₀ (vol * Φ_hat₀) (sub_ne_zero.mpr hs))
theorem tendsto_mul_mirabolicEisenstein_zero {F F_dual : ℝ → ℂ} (hF : IsRapidUpperTail F)
    (hFd : IsRapidUpperTail F_dual) (vol Φ₀ Φ_hat₀ : ℂ) :
    Tendsto (fun s : ℂ ↦ s * mirabolicEisenstein F F_dual vol Φ₀ Φ_hat₀ s)
      (𝓝[≠] (0 : ℂ)) (𝓝 (-(vol * Φ₀))) := by
  let hreg : ℂ → ℂ := fun s ↦ upperMellin F s + upperMellin F_dual (1 - s) + vol * Φ_hat₀ / (s - 1)
  have hcont : ContinuousAt hreg 0 :=
    (((differentiable_upperMellin hF 0).continuousAt.add
      (((differentiable_upperMellin hFd (1 - 0)).comp (0 : ℂ)
        ((differentiableAt_const 1).sub differentiableAt_id)).continuousAt)).add
      (continuousAt_const.div (continuousAt_id.sub continuousAt_const) (by norm_num)))
  have hlim0 : Tendsto (fun s : ℂ ↦ s * hreg s) (𝓝 (0 : ℂ)) (𝓝 0) := by
    simpa using tendsto_id.mul hcont.tendsto
  refine ((by simpa using (hlim0.mono_left nhdsWithin_le_nhds).sub tendsto_const_nhds :
      Tendsto (fun s : ℂ ↦ s * hreg s - vol * Φ₀)
        (𝓝[≠] (0 : ℂ)) (𝓝 (-(vol * Φ₀))))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [mirabolicEisenstein, hreg]
  linear_combination mul_div_cancel₀ (vol * Φ₀) hs
theorem mirabolicEisenstein_bounded_on_strip_away {F F_dual : ℝ → ℂ} (hF : IsRapidUpperTail F)
    (hFd : IsRapidUpperTail F_dual) (vol Φ₀ Φ_hat₀ : ℂ) (σ₁ σ₂ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M > 0, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ → δ ≤ ‖s‖ → δ ≤ ‖s - 1‖ →
      ‖mirabolicEisenstein F F_dual vol Φ₀ Φ_hat₀ s‖ ≤ M := by
  obtain ⟨M₁, hM₁, hb₁⟩ := upperMellin_bounded_on_strip hF σ₁ σ₂
  obtain ⟨M₂, hM₂, hb₂⟩ := upperMellin_bounded_on_strip hFd (1 - σ₂) (1 - σ₁)
  refine ⟨M₁ + M₂ + (‖vol * Φ_hat₀‖ + ‖vol * Φ₀‖) / δ, by positivity,
    fun s hs₁ hs₂ hns0 hns1 ↦ ?_⟩
  have hbF := hb₁ s hs₁ hs₂
  have hbFd := hb₂ (1 - s) (by linarith [Complex.sub_re 1 s, Complex.one_re])
    (by linarith [Complex.sub_re 1 s, Complex.one_re])
  have hp1 : ‖vol * Φ_hat₀ / (s - 1)‖ ≤ ‖vol * Φ_hat₀‖ / δ :=
    (norm_div _ _).le.trans (div_le_div_of_nonneg_left (norm_nonneg _) hδ hns1)
  have hp0 : ‖vol * Φ₀ / s‖ ≤ ‖vol * Φ₀‖ / δ :=
    (norm_div _ _).le.trans (div_le_div_of_nonneg_left (norm_nonneg _) hδ hns0)
  have hn1 := norm_sub_le (upperMellin F s + upperMellin F_dual (1 - s) + vol * Φ_hat₀ / (s - 1))
    (vol * Φ₀ / s)
  have hn2 := norm_add_le (upperMellin F s + upperMellin F_dual (1 - s)) (vol * Φ_hat₀ / (s - 1))
  have hn3 := norm_add_le (upperMellin F s) (upperMellin F_dual (1 - s))
  rw [mirabolicEisenstein, add_div]
  linarith
theorem mirabolicEisenstein_poly_bounded_on_strip {F F_dual : ℝ → ℂ} (hF : IsRapidUpperTail F)
    (hFd : IsRapidUpperTail F_dual) (vol Φ₀ Φ_hat₀ : ℂ) (σ₁ σ₂ : ℝ) :
    ∃ M > 0, ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
      ‖s * (s - 1) * mirabolicEisenstein F F_dual vol Φ₀ Φ_hat₀ s‖ ≤ M * (1 + ‖s‖ ^ 2) := by
  obtain ⟨M₁, hM₁, hb₁⟩ := upperMellin_bounded_on_strip hF σ₁ σ₂
  obtain ⟨M₂, hM₂, hb₂⟩ := upperMellin_bounded_on_strip hFd (1 - σ₂) (1 - σ₁)
  refine ⟨2 * (M₁ + M₂) + 2 * ‖vol * Φ_hat₀‖ + 2 * ‖vol * Φ₀‖ + 1, by positivity,
    fun s hs₁ hs₂ ↦ ?_⟩
  by_cases hs0 : s = 0
  · subst hs0
    simp only [zero_mul, norm_zero, sq, mul_zero, add_zero, mul_one]
    positivity
  · by_cases hs1 : s = 1
    · subst hs1
      simp only [sub_self, mul_zero, zero_mul, norm_zero]
      positivity
    · have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      rw [show s * (s - 1) * mirabolicEisenstein F F_dual vol Φ₀ Φ_hat₀ s =
          s * (s - 1) * (upperMellin F s + upperMellin F_dual (1 - s)) +
            s * (vol * Φ_hat₀) - (s - 1) * (vol * Φ₀) by
        simp only [mirabolicEisenstein]
        field_simp [hs0, hs1']]
      have hreg : ‖upperMellin F s + upperMellin F_dual (1 - s)‖ ≤ M₁ + M₂ :=
        (norm_add_le _ _).trans (add_le_add (hb₁ s hs₁ hs₂) (hb₂ (1 - s)
          (by linarith [Complex.sub_re 1 s, Complex.one_re])
          (by linarith [Complex.sub_re 1 s, Complex.one_re])))
      have hns1 : ‖s - 1‖ ≤ ‖s‖ + 1 := by simpa using norm_sub_le s (1 : ℂ)
      have hprod_le : ‖s‖ * ‖s - 1‖ ≤ 2 * (1 + ‖s‖ ^ 2) :=
        (mul_le_mul_of_nonneg_left hns1 (norm_nonneg s)).trans (by nlinarith [sq_nonneg (‖s‖ - 1)])
      have htri1 := norm_sub_le
        (s * (s - 1) * (upperMellin F s + upperMellin F_dual (1 - s)) + s * (vol * Φ_hat₀))
        ((s - 1) * (vol * Φ₀))
      have htri2 := norm_add_le
        (s * (s - 1) * (upperMellin F s + upperMellin F_dual (1 - s))) (s * (vol * Φ_hat₀))
      rw [norm_mul, norm_mul, norm_mul] at htri2
      rw [norm_mul] at htri1
      nlinarith [mul_le_mul hprod_le hreg (norm_nonneg _) (by positivity),
        mul_le_mul_of_nonneg_right (show ‖s‖ ≤ 1 + ‖s‖ ^ 2 by nlinarith [sq_nonneg (‖s‖ - 1)])
          (norm_nonneg (vol * Φ_hat₀)),
        mul_le_mul_of_nonneg_right (show ‖s - 1‖ ≤ 2 * (1 + ‖s‖ ^ 2) by
          nlinarith [hns1, sq_nonneg (‖s‖ - 1), sq_nonneg ‖s‖]) (norm_nonneg (vol * Φ₀)),
        sq_nonneg ‖s‖, norm_nonneg (vol * Φ_hat₀)]
theorem hasSimplePoleAt_one_mirabolicEisenstein {F F_dual : ℝ → ℂ} (hF : IsRapidUpperTail F) (hFd :
  IsRapidUpperTail F_dual) {vol Φ₀ Φ_hat₀ : ℂ} (hv : vol ≠ 0) (hΦ : Φ_hat₀ ≠ 0) : HasSimplePoleAt 1
  (mirabolicEisenstein F F_dual vol Φ₀ Φ_hat₀) := ⟨vol * Φ_hat₀, mul_ne_zero hv hΦ,
  tendsto_sub_one_mul_mirabolicEisenstein hF hFd vol Φ₀ Φ_hat₀⟩
theorem hasSimplePoleAt_zero_mirabolicEisenstein {F F_dual : ℝ → ℂ} (hF : IsRapidUpperTail F)
    (hFd : IsRapidUpperTail F_dual) {vol Φ₀ Φ_hat₀ : ℂ} (hv : vol ≠ 0) (hΦ₀ : Φ₀ ≠ 0) :
    HasSimplePoleAt 0 (mirabolicEisenstein F F_dual vol Φ₀ Φ_hat₀) :=
  ⟨-(vol * Φ₀), neg_ne_zero.mpr (mul_ne_zero hv hΦ₀), by
    simpa using tendsto_mul_mirabolicEisenstein_zero hF hFd vol Φ₀ Φ_hat₀⟩
theorem hasZeroSimpleResidueAt_of_continuousAt {z₀ : ℂ} {f : ℂ → ℂ} (hf : ContinuousAt f z₀) :
    HasZeroSimpleResidueAt z₀ f := by
  have h0 : Tendsto (fun s : ℂ ↦ (s - z₀) * f s) (𝓝 z₀) (𝓝 0) := by
    simpa using (tendsto_id.sub (tendsto_const_nhds (x := z₀))).mul hf.tendsto
  exact h0.mono_left nhdsWithin_le_nhds
theorem hasZeroSimpleResidueAt_const (z₀ c : ℂ) : HasZeroSimpleResidueAt z₀ (fun _ ↦ c) :=
  hasZeroSimpleResidueAt_of_continuousAt continuousAt_const
theorem not_hasSimplePoleAt_of_hasZeroSimpleResidueAt {z₀ : ℂ} {f : ℂ → ℂ} (h0 :
  HasZeroSimpleResidueAt z₀ f) : ¬ HasSimplePoleAt z₀ f := fun ⟨_, hR, hlim⟩ ↦ hR
  (tendsto_nhds_unique hlim h0)
theorem hasSimplePoleAt_add_continuousAt_iff {z₀ : ℂ} {f g : ℂ → ℂ} (hg : ContinuousAt g z₀) :
    HasSimplePoleAt z₀ (fun s ↦ f s + g s) ↔ HasSimplePoleAt z₀ f := by
  have hg0 := hasZeroSimpleResidueAt_of_continuousAt hg
  refine ⟨fun ⟨R, hR, hlim⟩ ↦ ?_, fun ⟨R, hR, hlim⟩ ↦ ?_⟩
  · have hsub := hlim.sub hg0
    rw [sub_zero] at hsub
    exact ⟨R, hR, hsub.congr' (Filter.Eventually.of_forall fun _ ↦ by ring)⟩
  · have hadd := hlim.add hg0
    rw [add_zero] at hadd
    exact ⟨R, hR, hadd.congr' (Filter.Eventually.of_forall fun _ ↦ by ring)⟩
theorem hasSimplePoleAt_one_transfer_nonzero_factor {I L Z : ℂ → ℂ} (hZcont : ContinuousAt Z 1)
    (hZne : Z 1 ≠ 0) (heq : ∀ᶠ s in 𝓝[≠] (1 : ℂ), I s = Z s * L s) :
    HasSimplePoleAt 1 L ↔ HasSimplePoleAt 1 I := by
  have hZp : Tendsto Z (𝓝[≠] (1 : ℂ)) (𝓝 (Z 1)) := hZcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨fun ⟨R, hR, hL⟩ ↦ ⟨Z 1 * R, mul_ne_zero hZne hR, (hZp.mul hL).congr' ?_⟩,
    fun ⟨R, hR, hI⟩ ↦ ⟨(Z 1)⁻¹ * R, mul_ne_zero (inv_ne_zero hZne) hR,
      ((hZp.inv₀ hZne).mul hI).congr' ?_⟩⟩
  · filter_upwards [heq] with s hs
    rw [hs]
    ring
  · filter_upwards [heq, (hZcont.eventually_ne hZne).filter_mono nhdsWithin_le_nhds] with s hs hzs
    rw [hs]
    field_simp [hzs]
section WhittakerSingleRank
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
/-- $\mathbb{C}$-bilinear Whittaker pairing $\mathcal{B}(W_1, W_2) = \langle J W_1, W_2 \rangle$. -/
def whittakerPairing (J : V →ₗ⋆[ℂ] V) (W₁ W₂ : V) : ℂ := inner ℂ (J W₁) W₂
@[scoped simp] theorem whittakerPairing_smul_left (J : V →ₗ⋆[ℂ] V) (c : ℂ) (W₁ W₂ : V) :
    whittakerPairing J (c • W₁) W₂ = c * whittakerPairing J W₁ W₂ := by
  simp [whittakerPairing, map_smulₛₗ, inner_smul_left]
@[scoped simp] theorem whittakerPairing_smul_right (J : V →ₗ⋆[ℂ] V) (c : ℂ) (W₁ W₂ : V) :
    whittakerPairing J W₁ (c • W₂) = c * whittakerPairing J W₁ W₂ := by
  simp [whittakerPairing, inner_smul_right]
/-- Spherical Hecke eigenform condition outside $S$ for a rank-$n$ Satake family $A$. -/
def IsHeckeEigenformOutside {n : ℕ} (S : Finset ℕ) (T : ℕ → ℕ → V →ₗ[ℂ] V) (A : ℕ → Fin n → ℂˣ) (W :
  V) : Prop := ∀ p : ℕ, p.Prime → p ∉ S → ∀ k : ℕ, 1 ≤ k → T p k W = satakePowerTrace (A p) k • W
/-- Adjointness of spherical Hecke operators $(T, \widetilde{T})$ under `whittakerPairing J`. -/
def IsHeckeAdjointPairing (S : Finset ℕ) (J : V →ₗ⋆[ℂ] V) (T T_dual : ℕ → ℕ → V →ₗ[ℂ] V) : Prop := ∀
  p : ℕ, p.Prime → p ∉ S → ∀ k : ℕ, 1 ≤ k → ∀ u v : V, whittakerPairing J (T p k u) v =
  whittakerPairing J u (T_dual p k v)
theorem whittakerPairing_eq_zero_of_not_contragredient {n : ℕ} {S : Finset ℕ} {J : V →ₗ⋆[ℂ] V}
    {T T_dual : ℕ → ℕ → V →ₗ[ℂ] V} (hadj : IsHeckeAdjointPairing S J T T_dual)
    {A B : ℕ → Fin n → ℂˣ} {W₁ W₂ : V} (hW₁ : IsHeckeEigenformOutside S T A W₁)
    (hW₂ : IsHeckeEigenformOutside S T_dual (familyContragredient B) W₂)
    (hnot : ¬ IsContragredientOutside S A B) : whittakerPairing J W₁ W₂ = 0 := by
  have hex : ∃ p : ℕ, p.Prime ∧ p ∉ S ∧ ∃ k : ℕ, 1 ≤ k ∧
      satakePowerTrace (A p) k ≠ satakePowerTrace (satakeContragredient (B p)) k := by
    by_contra hall
    refine hnot fun p hp hpS ↦ (isLocalContragredient_iff_forall_powerTrace_eq (A p) (B p)).mpr
      fun k hk ↦ by
        by_contra hneq
        exact hall ⟨p, hp, hpS, k, hk, hneq⟩
  rcases hex with ⟨p, hp, hpS, k, hk, hneq⟩
  have hpair := hadj p hp hpS k hk W₁ W₂
  rw [hW₁ p hp hpS k hk, hW₂ p hp hpS k hk, whittakerPairing_smul_left,
    whittakerPairing_smul_right, familyContragredient_apply] at hpair
  exact (mul_eq_zero.mp (by linear_combination hpair :
    (satakePowerTrace (A p) k - satakePowerTrace (satakeContragredient (B p)) k) *
      whittakerPairing J W₁ W₂ = 0)).resolve_left (sub_ne_zero.mpr hneq)
theorem whittakerPairing_conj_self_pos (J : V →ₗ⋆[ℂ] V) (hJnorm : ∀ u : V, ‖J u‖ = ‖u‖)
    {W₁ : V} (hW₁ : W₁ ≠ 0) : whittakerPairing J W₁ (J W₁) = ((‖W₁‖ ^ 2 : ℝ) : ℂ) ∧
      0 < (whittakerPairing J W₁ (J W₁)).re := by
  have hval : whittakerPairing J W₁ (J W₁) = ((‖W₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [whittakerPairing, inner_self_eq_norm_sq_to_K]
    simp [hJnorm W₁]
  exact ⟨hval, hval ▸ Complex.ofReal_re _ ▸ sq_pos_of_pos (norm_pos_iff.mpr hW₁)⟩
end WhittakerSingleRank
section AllRankUnfolded
variable {V : ℕ → Type*} [∀ r, NormedAddCommGroup (V r)] [∀ r, InnerProductSpace ℂ (V r)]
/-- Unfolded all-rank Rankin–Selberg integral across arbitrary ranks $n, m \in \mathbb{N}$. -/
noncomputable def unfoldedRankinIntegral (J : ∀ r, V r →ₗ⋆[ℂ] V r) {n m : ℕ} (W₁ : V n) (W₂ : V m)
  (F F_dual : ℝ → ℂ) (vol Φ₀ Φ_hat₀ : ℂ) (Ψ_rect : ℝ → ℂ) (s : ℂ) : ℂ := if h : n = m then
  whittakerPairing (J n) W₁ (h ▸ W₂) * mirabolicEisenstein F F_dual vol Φ₀ Φ_hat₀ s + upperMellin
  Ψ_rect s else upperMellin Ψ_rect s
theorem jacquet_shalika_simple_pole_iff (J : ∀ r, V r →ₗ⋆[ℂ] V r)
    (T T_dual : ∀ r, ℕ → ℕ → V r →ₗ[ℂ] V r) (S : Finset ℕ)
    (hadj : ∀ r, IsHeckeAdjointPairing S (J r) (T r) (T_dual r))
    (hJnorm : ∀ r (u : V r), ‖J r u‖ = ‖u‖)
    (hJT : ∀ r p k (u : V r), T r p k (J r u) = J r (T r p k u))
    (hJTd : ∀ r p k (u : V r), T_dual r p k (J r u) = J r (T_dual r p k u))
    {F F_dual : ℝ → ℂ} (hF : IsRapidUpperTail F) (hFd : IsRapidUpperTail F_dual)
    {vol Φ_hat₀ : ℝ} (hvol : 0 < vol) (hΦ : 0 < Φ_hat₀) (Φ₀ : ℂ)
    {n m : ℕ} (Ψ_rect : V n → V m → ℝ → ℂ) (hΨ : ∀ W₁ W₂, IsRapidUpperTail (Ψ_rect W₁ W₂))
    {A : ℕ → Fin n → ℂˣ} (hAunit : ∀ p : ℕ, p.Prime → p ∉ S → IsUnitarySatake (A p))
    {W₁ : V n} (hW₁_ne : W₁ ≠ 0) (hW₁_T : IsHeckeEigenformOutside S (T n) A W₁)
    (hW₁_Td : IsHeckeEigenformOutside S (T_dual n) (familyContragredient A) W₁)
    (B : ℕ → Fin m → ℂˣ) : (∃ W₂ : V m, IsHeckeEigenformOutside S (T m) B W₂ ∧
      IsHeckeEigenformOutside S (T_dual m) (familyContragredient B) W₂ ∧
      HasSimplePoleAt 1 (unfoldedRankinIntegral J W₁ W₂ F F_dual (vol : ℂ) Φ₀ (Φ_hat₀ : ℂ)
        (Ψ_rect W₁ W₂))) ↔ n = m ∧ IsContragredientOutside S A B := by
  refine ⟨fun ⟨W₂, _, hW₂_Td, hpole⟩ ↦ ?_, fun ⟨hnm, hcont⟩ ↦ ?_⟩
  · have hno_pole : unfoldedRankinIntegral J W₁ W₂ F F_dual (vol : ℂ) Φ₀ (Φ_hat₀ : ℂ)
        (Ψ_rect W₁ W₂) = upperMellin (Ψ_rect W₁ W₂) → False := fun hfeq ↦
      not_hasSimplePoleAt_of_hasZeroSimpleResidueAt (hasZeroSimpleResidueAt_of_continuousAt
        (differentiable_upperMellin (hΨ W₁ W₂) 1).continuousAt) (hfeq ▸ hpole)
    by_cases hnm : n = m
    · subst hnm
      refine ⟨rfl, ?_⟩
      by_contra hnot
      exact hno_pole (funext fun _ ↦ by
        simp [unfoldedRankinIntegral,
          whittakerPairing_eq_zero_of_not_contragredient (hadj n) hW₁_T hW₂_Td hnot])
    · exact False.elim (hno_pole (funext fun _ ↦ by simp [unfoldedRankinIntegral, hnm]))
  · subst hnm
    refine ⟨J n W₁, fun p hp hpS k hk ↦ ?_, fun p hp hpS k hk ↦ ?_, ?_⟩
    · rw [hJT n p k W₁, hW₁_T p hp hpS k hk, map_smulₛₗ,
        ← (hAunit p hp hpS).satakePowerTrace_contragredient k,
        (satakePowerTrace_eq_of_satakeMultiset_eq (hcont p hp hpS).symm k).symm]
    · rw [hJTd n p k W₁, hW₁_Td p hp hpS k hk, map_smulₛₗ, familyContragredient_apply,
        familyContragredient_apply,
        ← ((hAunit p hp hpS).contragredient).satakePowerTrace_contragredient k,
        satakeContragredient_involutive,
        satakePowerTrace_eq_of_satakeMultiset_eq (hcont p hp hpS) k]
    · have hpair := whittakerPairing_conj_self_pos (J n) (hJnorm n) hW₁_ne
      have hfeq : unfoldedRankinIntegral J W₁ (J n W₁) F F_dual (vol : ℂ) Φ₀ (Φ_hat₀ : ℂ)
          (Ψ_rect W₁ (J n W₁)) = fun s ↦ whittakerPairing (J n) W₁ (J n W₁) *
            mirabolicEisenstein F F_dual (vol : ℂ) Φ₀ (Φ_hat₀ : ℂ) s +
            upperMellin (Ψ_rect W₁ (J n W₁)) s := funext fun _ ↦ by simp [unfoldedRankinIntegral]
      rw [hfeq, hasSimplePoleAt_add_continuousAt_iff
        (differentiable_upperMellin (hΨ W₁ (J n W₁)) 1).continuousAt]
      have hres_pos : (0 : ℝ) < ‖W₁‖ ^ 2 * vol * Φ_hat₀ :=
        mul_pos (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hW₁_ne)) hvol) hΦ
      have hmira := (tendsto_sub_one_mul_mirabolicEisenstein hF hFd (vol : ℂ) Φ₀
        (Φ_hat₀ : ℂ)).const_mul (whittakerPairing (J n) W₁ (J n W₁))
      have heq_c : whittakerPairing (J n) W₁ (J n W₁) * ((vol : ℂ) * (Φ_hat₀ : ℂ)) =
          ((‖W₁‖ ^ 2 * vol * Φ_hat₀ : ℝ) : ℂ) := by simp [hpair.1, mul_assoc]
      rw [heq_c] at hmira
      exact ⟨((‖W₁‖ ^ 2 * vol * Φ_hat₀ : ℝ) : ℂ), Complex.ofReal_ne_zero.mpr hres_pos.ne',
        hmira.congr' (Filter.Eventually.of_forall fun _ ↦ by ring)⟩
theorem meromorphic_rankin_simple_pole_iff (J : ∀ r, V r →ₗ⋆[ℂ] V r)
    (T T_dual : ∀ r, ℕ → ℕ → V r →ₗ[ℂ] V r) (S : Finset ℕ)
    (hadj : ∀ r, IsHeckeAdjointPairing S (J r) (T r) (T_dual r))
    (hJnorm : ∀ r (u : V r), ‖J r u‖ = ‖u‖)
    (hJT : ∀ r p k (u : V r), T r p k (J r u) = J r (T r p k u))
    (hJTd : ∀ r p k (u : V r), T_dual r p k (J r u) = J r (T_dual r p k u))
    {F F_dual : ℝ → ℂ} (hF : IsRapidUpperTail F) (hFd : IsRapidUpperTail F_dual)
    {vol Φ_hat₀ : ℝ} (hvol : 0 < vol) (hΦ : 0 < Φ_hat₀) (Φ₀ : ℂ)
    {n m : ℕ} (Ψ_rect : V n → V m → ℝ → ℂ) (hΨ : ∀ W₁ W₂, IsRapidUpperTail (Ψ_rect W₁ W₂))
    {A : ℕ → Fin n → ℂˣ} (hAunit : ∀ p : ℕ, p.Prime → p ∉ S → IsUnitarySatake (A p))
    {W₁ : V n} (hW₁_ne : W₁ ≠ 0) (hW₁_T : IsHeckeEigenformOutside S (T n) A W₁)
    (hW₁_Td : IsHeckeEigenformOutside S (T_dual n) (familyContragredient A) W₁)
    (B : ℕ → Fin m → ℂˣ) (Z_S : V m → ℂ → ℂ) (L_mer : ℂ → ℂ)
    (hZcont : ∀ W₂, ContinuousAt (Z_S W₂) 1) (hZne : ∀ W₂, Z_S W₂ 1 ≠ 0)
    (hfac : ∀ W₂ : V m, IsHeckeEigenformOutside S (T m) B W₂ →
      IsHeckeEigenformOutside S (T_dual m) (familyContragredient B) W₂ → ∀ᶠ s in 𝓝[≠] (1 : ℂ),
        unfoldedRankinIntegral J W₁ W₂ F F_dual (vol : ℂ) Φ₀ (Φ_hat₀ : ℂ) (Ψ_rect W₁ W₂) s =
          Z_S W₂ s * L_mer s) : ((∃ W₂ : V m, IsHeckeEigenformOutside S (T m) B W₂ ∧
        IsHeckeEigenformOutside S (T_dual m) (familyContragredient B) W₂) ∧
      HasSimplePoleAt 1 L_mer) ↔ n = m ∧ IsContragredientOutside S A B := by
  rw [← jacquet_shalika_simple_pole_iff J T T_dual S hadj hJnorm hJT hJTd hF hFd hvol hΦ Φ₀
    Ψ_rect hΨ hAunit hW₁_ne hW₁_T hW₁_Td B]
  exact ⟨fun ⟨⟨W₂, h1, h2⟩, hp⟩ ↦
      ⟨W₂, h1, h2, (hasSimplePoleAt_one_transfer_nonzero_factor (hZcont W₂) (hZne W₂)
        (hfac W₂ h1 h2)).mp hp⟩,
    fun ⟨W₂, h1, h2, hp⟩ ↦
      ⟨⟨W₂, h1, h2⟩, (hasSimplePoleAt_one_transfer_nonzero_factor (hZcont W₂) (hZne W₂)
        (hfac W₂ h1 h2)).mpr hp⟩⟩
end AllRankUnfolded
/-- Conjugate-linear permutation involution $(J_\tau u)_\ell = \overline{u_{\tau(\ell)}}$. -/
noncomputable def euclideanConjInv {ι : Type*} (τ : Equiv.Perm ι) :
    EuclideanSpace ℂ ι →ₗ⋆[ℂ] EuclideanSpace ℂ ι where
  toFun u := WithLp.toLp 2 fun ℓ ↦ starRingEnd ℂ (u.ofLp (τ ℓ))
  map_add' _ _ := by
    ext ℓ
    simp
  map_smul' _ _ := by
    ext ℓ
    simp
/-- Diagonal spherical Hecke operator $(T(p, k) u)_\ell = p_k(C_{\ell, p})\,u_\ell$. -/
noncomputable def euclideanHeckeOp {ι : Type*} {n : ℕ}
    (C : ι → ℕ → Fin n → ℂˣ) (p k : ℕ) : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun u := WithLp.toLp 2 fun ℓ ↦ satakePowerTrace (C ℓ p) k * u.ofLp ℓ
  map_add' _ _ := by
    ext ℓ
    simp [mul_add]
  map_smul' _ _ := by
    ext ℓ
    simp [mul_left_comm]
theorem isHeckeAdjointPairing_euclidean {ι : Type*} [Fintype ι] {n : ℕ} (S : Finset ℕ)
    (τ : Equiv.Perm ι) (C : ι → ℕ → Fin n → ℂˣ)
    (hC : ∀ ℓ : ι, IsContragredientOutside S (C (τ ℓ)) (C ℓ)) :
    IsHeckeAdjointPairing S (euclideanConjInv τ) (euclideanHeckeOp C)
      (euclideanHeckeOp fun ℓ ↦ familyContragredient (C ℓ)) := by
  intro p hp hpS k _ u v
  simp only [whittakerPairing, PiLp.inner_apply, RCLike.inner_apply, euclideanConjInv,
    euclideanHeckeOp, LinearMap.coe_mk, AddHom.coe_mk, map_mul, starRingEnd_self_apply]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [familyContragredient_apply, satakePowerTrace_eq_of_satakeMultiset_eq (hC ℓ p hp hpS) k]
  ring
theorem isHeckeAdjointPairing_euclidean_id_unitary {ι : Type*} [Fintype ι] {n : ℕ}
    (S : Finset ℕ) (θ : ι → ℕ → Fin n → ℝ) :
    IsHeckeAdjointPairing S (euclideanConjInv (1 : Equiv.Perm ι))
      (euclideanHeckeOp fun ℓ p ↦ unitaryPhaseSatake (θ ℓ p))
      (euclideanHeckeOp fun ℓ p ↦ unitaryPhaseSatake (θ ℓ p)) := by
  intro _ _ _ _ _ u v
  simp only [whittakerPairing, PiLp.inner_apply, RCLike.inner_apply, euclideanConjInv,
    euclideanHeckeOp, LinearMap.coe_mk, AddHom.coe_mk, Equiv.Perm.coe_one, id_eq, map_mul,
    starRingEnd_self_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
theorem isHeckeAdjointPairing_rankTwo_swap (S : Finset ℕ) :
    IsHeckeAdjointPairing S (euclideanConjInv (Equiv.swap (0 : Fin 2) 1))
      (euclideanHeckeOp ![fun _ ↦ rankTwoImagSatake, fun _ ↦ rankTwoNegImagSatake])
      (euclideanHeckeOp fun ℓ ↦ familyContragredient
        (![fun _ ↦ rankTwoImagSatake, fun _ ↦ rankTwoNegImagSatake] ℓ)) :=
  isHeckeAdjointPairing_euclidean S (Equiv.swap 0 1)
    ![fun _ ↦ rankTwoImagSatake, fun _ ↦ rankTwoNegImagSatake] fun ℓ ↦ by
      rcases Fin.exists_fin_two.mp ⟨ℓ, rfl⟩ with rfl | rfl
      · exact (isContragredientOutside_rankTwo_imag S).symm
      · exact isContragredientOutside_rankTwo_imag S
theorem isHeckeEigenformOutside_euclidean_single {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (S : Finset ℕ) (C : ι → ℕ → Fin n → ℂˣ) (ℓ₀ : ι) :
    IsHeckeEigenformOutside S (euclideanHeckeOp C) (C ℓ₀)
      (WithLp.toLp 2 (Pi.single ℓ₀ (1 : ℂ))) := fun _ _ _ _ _ ↦ by
  ext ℓ
  by_cases hℓ : ℓ = ℓ₀
  · subst hℓ
    simp [euclideanHeckeOp]
  · simp [euclideanHeckeOp, hℓ]
theorem isHeckeEigenformOutside_rankTwo_imag_basis0 (S : Finset ℕ) : IsHeckeEigenformOutside S
  (euclideanHeckeOp ![fun _ ↦ rankTwoImagSatake, fun _ ↦ rankTwoNegImagSatake]) (fun _ ↦
  rankTwoImagSatake) (WithLp.toLp 2 (Pi.single (0 : Fin 2) (1 : ℂ))) :=
  isHeckeEigenformOutside_euclidean_single S ![fun _ ↦ rankTwoImagSatake, fun _ ↦
  rankTwoNegImagSatake] 0
theorem isHeckeEigenformOutside_rankTwo_negImag_basis1 (S : Finset ℕ) : IsHeckeEigenformOutside S
  (euclideanHeckeOp ![fun _ ↦ rankTwoImagSatake, fun _ ↦ rankTwoNegImagSatake]) (fun _ ↦
  rankTwoNegImagSatake) (WithLp.toLp 2 (Pi.single (1 : Fin 2) (1 : ℂ))) :=
  isHeckeEigenformOutside_euclidean_single S ![fun _ ↦ rankTwoImagSatake, fun _ ↦
  rankTwoNegImagSatake] 1
theorem unequal_rank_two_one_holomorphic_no_pole
    (W₁ : EuclideanSpace ℂ (Fin 2)) (W₂ : EuclideanSpace ℂ (Fin 1))
    (F F_dual : ℝ → ℂ) (vol Φ₀ Φ_hat₀ : ℂ) :
    let I := unfoldedRankinIntegral
      (fun r ↦ euclideanConjInv (1 : Equiv.Perm (Fin r))) (n := 2) (m := 1) W₁ W₂ F F_dual
      vol Φ₀ Φ_hat₀ (fun t : ℝ ↦ ((Real.exp (-1 * t) : ℝ) : ℂ))
    Differentiable ℂ I ∧ HasZeroSimpleResidueAt 1 I ∧ ¬ HasSimplePoleAt 1 I := by
  intro I
  have hfeq : I = upperMellin (fun t : ℝ ↦ ((Real.exp (-1 * t) : ℝ) : ℂ)) :=
    funext fun _ ↦ by simp [I, unfoldedRankinIntegral]
  have hdiff : Differentiable ℂ I := hfeq ▸ differentiable_upperMellin isRapidUpperTail_exp_neg_one
  have hzero := hasZeroSimpleResidueAt_of_continuousAt (hdiff 1).continuousAt
  exact ⟨hdiff, hzero, not_hasSimplePoleAt_of_hasZeroSimpleResidueAt hzero⟩
theorem equal_rank_two_noncontragredient_no_pole
    {F F_dual Ψ : ℝ → ℂ} (hΨ : IsRapidUpperTail Ψ) (vol Φ₀ Φ_hat₀ : ℂ) :
    let J₂ := euclideanConjInv (Equiv.swap (0 : Fin 2) 1)
    let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (Pi.single 0 1)
    let I := unfoldedRankinIntegral
      (fun r ↦ if hr : r = 2 then hr ▸ J₂ else euclideanConjInv (1 : Equiv.Perm (Fin r)))
      (n := 2) (m := 2) e₀ e₀ F F_dual vol Φ₀ Φ_hat₀ Ψ
    ¬ IsContragredientOutside ∅ (fun _ ↦ rankTwoImagSatake) (fun _ ↦ rankTwoImagSatake) ∧
      whittakerPairing J₂ e₀ e₀ = 0 ∧ DifferentiableAt ℂ I 1 ∧ ¬ HasSimplePoleAt 1 I := by
  intro J₂ e₀ I
  have hnot : ¬ IsContragredientOutside ∅ (fun _ ↦ rankTwoImagSatake)
      (fun _ ↦ rankTwoImagSatake) := fun hc ↦ by
    have htr := satakePowerTrace_eq_of_satakeMultiset_eq
      (hc 2 Nat.prime_two (Finset.notMem_empty 2)) 1
    have h1 : satakePowerTrace rankTwoImagSatake 1 = Complex.I + 1 := by
      simp [satakePowerTrace, Fin.sum_univ_two, rankTwoImagSatake, imagUnit]
    have h2 : satakePowerTrace (satakeContragredient rankTwoImagSatake) 1 = -Complex.I + 1 := by
      simp [satakePowerTrace, Fin.sum_univ_two, satakeContragredient, rankTwoImagSatake, imagUnit]
    rw [h1, h2] at htr
    have him := congrArg Complex.im htr
    simp at him
    linarith
  have hpair0 : whittakerPairing J₂ e₀ e₀ = 0 := by
    simp [whittakerPairing, J₂, e₀, PiLp.inner_apply, Fin.sum_univ_two, euclideanConjInv]
  have hfeq : I = upperMellin Ψ := funext fun _ ↦ by simp [I, unfoldedRankinIntegral, hpair0]
  have hdiff : DifferentiableAt ℂ I 1 := hfeq ▸ differentiable_upperMellin hΨ 1
  exact ⟨hnot, hpair0, hdiff, not_hasSimplePoleAt_of_hasZeroSimpleResidueAt
    (hasZeroSimpleResidueAt_of_continuousAt hdiff.continuousAt)⟩
theorem equal_rank_two_contragredient_has_pole
    {F F_dual Ψ : ℝ → ℂ} (hF : IsRapidUpperTail F) (hFd : IsRapidUpperTail F_dual)
    (hΨ : IsRapidUpperTail Ψ) {vol Φ_hat₀ : ℝ} (hvol : 0 < vol) (hΦ : 0 < Φ_hat₀) (Φ₀ : ℂ) :
    let J₂ := euclideanConjInv (Equiv.swap (0 : Fin 2) 1)
    let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (Pi.single 0 1)
    let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (Pi.single 1 1)
    let I := unfoldedRankinIntegral
      (fun r ↦ if hr : r = 2 then hr ▸ J₂ else euclideanConjInv (1 : Equiv.Perm (Fin r)))
      (n := 2) (m := 2) e₀ e₁ F F_dual (vol : ℂ) Φ₀ (Φ_hat₀ : ℂ) Ψ
    whittakerPairing J₂ e₀ e₁ = 1 ∧ HasSimplePoleAt 1 I ∧
      Tendsto (fun s : ℂ ↦ (s - 1) * I s) (𝓝[≠] (1 : ℂ)) (𝓝 ((vol * Φ_hat₀ : ℝ) : ℂ)) := by
  intro J₂ e₀ e₁ I
  have hpair1 : whittakerPairing J₂ e₀ e₁ = 1 := by
    simp [whittakerPairing, J₂, e₀, e₁, PiLp.inner_apply, Fin.sum_univ_two, euclideanConjInv]
  have hfeq : I = fun s ↦ mirabolicEisenstein F F_dual (vol : ℂ) Φ₀ (Φ_hat₀ : ℂ) s +
      upperMellin Ψ s := funext fun _ ↦ by simp [I, unfoldedRankinIntegral, hpair1]
  have hlim : Tendsto (fun s : ℂ ↦ (s - 1) * I s) (𝓝[≠] (1 : ℂ))
      (𝓝 ((vol * Φ_hat₀ : ℝ) : ℂ)) := by
    rw [hfeq]
    have hadd := (tendsto_sub_one_mul_mirabolicEisenstein hF hFd (vol : ℂ) Φ₀ (Φ_hat₀ : ℂ)).add
      (hasZeroSimpleResidueAt_of_continuousAt (differentiable_upperMellin hΨ 1).continuousAt)
    rw [add_zero, ← Complex.ofReal_mul] at hadd
    exact hadd.congr' (Filter.Eventually.of_forall fun _ ↦ by ring)
  exact ⟨hpair1, ⟨((vol * Φ_hat₀ : ℝ) : ℂ),
    Complex.ofReal_ne_zero.mpr (mul_pos hvol hΦ).ne', hlim⟩, hlim⟩
end NumberTheory.Automorphic.ContragredientPole
