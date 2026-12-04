module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.ExpDecay

/-!
# Square-Integrable Matrix Coefficient Decay and Corank-One Unitary Restriction

Formalizes Casselman--Milicic (*Duke Math. J.* 49, 1982, Theorems 7.1 and 8.1), Knapp
(*Representation Theory of Semisimple Groups*, 1986, Theorems 8.48 and 8.53), and Wallach (*Real
Reductive Groups I*, 1988, Section 5.5) on $U(p, q)$, together with corank-one unitary restriction
$U(p, q) \hookrightarrow U(p + 1, q)$ and tempered Bessel / Ichino--Ikeda ray integrability.
-/

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory Real Set

namespace RepresentationTheory.RealReductive.SquareIntegrableDecay

/-! ### Part I: Closed Positive Weyl Chamber and Fundamental Coweight Decomposition -/

/-- Closed positive Weyl chamber on `Fin r → ℝ`: `0 ≤ t j` and `i ≤ j → t j ≤ t i`. -/
def IsWeylChamber {r : ℕ} (t : Fin r → ℝ) : Prop :=
  (∀ j : Fin r, 0 ≤ t j) ∧ ∀ i j : Fin r, i ≤ j → t j ≤ t i
/-- The zero Cartan vector belongs to `IsWeylChamber` at every rank `r`. -/
@[scoped simp] theorem isWeylChamber_zero (r : ℕ) : IsWeylChamber (0 : Fin r → ℝ) :=
  ⟨fun _ ↦ le_rfl, fun _ _ _ ↦ le_rfl⟩
/-- Radial $L^1$-norm $\sum_{j : \mathrm{Fin}\,r} t_j$ on `Fin r → ℝ`. -/
def radialNorm {r : ℕ} (t : Fin r → ℝ) : ℝ := ∑ j : Fin r, t j
/-- The radial norm of `0` vanishes. -/
@[scoped simp] theorem radialNorm_zero (r : ℕ) : radialNorm (0 : Fin r → ℝ) = 0 := by
  simp [radialNorm]
/-- Nonnegativity of `radialNorm` on `IsWeylChamber`. -/
theorem radialNorm_nonneg {r : ℕ} {t : Fin r → ℝ} (ht : IsWeylChamber t) : 0 ≤ radialNorm t :=
  Finset.sum_nonneg fun j _ ↦ ht.1 j
/-- On `IsWeylChamber`, `radialNorm t` is at most `r` times the initial coordinate `t ⟨0, hr⟩`. -/
theorem radialNorm_le_mul_head {r : ℕ} (hr : 0 < r) {t : Fin r → ℝ} (ht : IsWeylChamber t) :
    radialNorm t ≤ (r : ℝ) * t ⟨0, hr⟩ := by
  have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦
    ht.2 ⟨0, hr⟩ j (Fin.le_iff_val_le_val.mpr (Nat.zero_le j.1))
  simpa [radialNorm] using hle
private theorem radialNorm_eq_zero_iff {r : ℕ} {t : Fin r → ℝ} (ht : IsWeylChamber t) :
    radialNorm t = 0 ↔ t = 0 := by
  rw [radialNorm, Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ ht.1 j)]
  exact ⟨fun h ↦ funext fun j ↦ h j (Finset.mem_univ j), fun h j _ ↦ congrFun h j⟩
/-- Strict positivity of `radialNorm` on nonzero vectors of `IsWeylChamber`. -/
theorem radialNorm_pos_iff {r : ℕ} {t : Fin r → ℝ} (ht : IsWeylChamber t) :
    0 < radialNorm t ↔ t ≠ 0 := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun h hzero ↦ h.2 (by rw [hzero, radialNorm_zero]), fun hne ↦ ?_⟩
  exact ⟨radialNorm_nonneg ht, fun heq ↦ hne ((radialNorm_eq_zero_iff ht).mp heq.symm)⟩
private theorem continuous_radialNorm (r : ℕ) : Continuous (radialNorm (r := r)) := by
  unfold radialNorm
  fun_prop
/-- Chamber ray $s \mapsto s \cdot v$ along `v : Fin r → ℝ`. -/
def chamberRay {r : ℕ} (v : Fin r → ℝ) (s : ℝ) : Fin r → ℝ := fun j ↦ s * v j
/-- Nonnegative scaling along `chamberRay` preserves `IsWeylChamber`. -/
theorem isWeylChamber_chamberRay {r : ℕ} {v : Fin r → ℝ} (hv : IsWeylChamber v) {s : ℝ}
    (hs : 0 ≤ s) : IsWeylChamber (chamberRay v s) :=
  ⟨fun j ↦ mul_nonneg hs (hv.1 j), fun i j hij ↦ mul_le_mul_of_nonneg_left (hv.2 i j hij) hs⟩
/-- Scaling law for `radialNorm` along `chamberRay`. -/
@[scoped simp] theorem radialNorm_chamberRay {r : ℕ} (v : Fin r → ℝ) (s : ℝ) :
    radialNorm (chamberRay v s) = s * radialNorm v := by simp [radialNorm, chamberRay, mul_sum]
private theorem continuous_chamberRay {r : ℕ} (v : Fin r → ℝ) : Continuous (chamberRay v) :=
  continuous_pi fun _ ↦ continuous_id.mul continuous_const
/-- The `m`-th fundamental coweight $(1, \dots, 1, 0, \dots, 0)$ on `Fin r → ℝ`. -/
def fundCoweight (r : ℕ) (m : Fin r) : Fin r → ℝ := fun j ↦ if j ≤ m then 1 else 0
/-- Every fundamental coweight belongs to `IsWeylChamber`. -/
theorem isWeylChamber_fundCoweight (r : ℕ) (m : Fin r) : IsWeylChamber (fundCoweight r m) := by
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp only [fundCoweight]
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  · dsimp only [fundCoweight]
    split_ifs with hjm him
    · exact le_rfl
    · exact absurd (hij.trans hjm) him
    · exact zero_le_one
    · exact le_rfl
/-- Every fundamental coweight is nonzero. -/
theorem fundCoweight_ne_zero (r : ℕ) (m : Fin r) : fundCoweight r m ≠ 0 := by
  intro hzero
  have hr : 0 < r := Nat.zero_lt_of_lt m.2
  have hval : fundCoweight r m ⟨0, hr⟩ = 0 := congrFun hzero ⟨0, hr⟩
  have hle0 : (⟨0, hr⟩ : Fin r) ≤ m := Fin.le_iff_val_le_val.mpr (Nat.zero_le m.1)
  simp only [fundCoweight, hle0, ↓reduceIte] at hval
  norm_num at hval
/-- Adjacent coordinate step $t_m - t_{m+1}$ (with $t_m$ when $m + 1 = r$) on `Fin r → ℝ`. -/
def chamberStep {r : ℕ} (t : Fin r → ℝ) (m : Fin r) : ℝ :=
  if hm : m.1 + 1 < r then t m - t ⟨m.1 + 1, hm⟩ else t m
/-- Nonnegativity of `chamberStep` on `IsWeylChamber`. -/
theorem chamberStep_nonneg {r : ℕ} {t : Fin r → ℝ} (ht : IsWeylChamber t) (m : Fin r) :
    0 ≤ chamberStep t m := by
  dsimp only [chamberStep]
  split_ifs with hm
  · exact sub_nonneg.mpr (ht.2 m ⟨m.1 + 1, hm⟩ (Fin.le_iff_val_le_val.mpr (Nat.le_succ m.1)))
  · exact ht.1 m
private theorem sum_Ico_sub_succ (g : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (g i - g (i + 1)) = g a - g b := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
    simp
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp hlt), ih (Nat.lt_succ_iff.mp hlt)]
      ring
/-- Exact fundamental-coweight cone decomposition of any vector `t : Fin r → ℝ`. -/
theorem weylChamber_decomp {r : ℕ} (t : Fin r → ℝ) (j : Fin r) :
    ∑ m : Fin r, chamberStep t m * fundCoweight r m j = t j := by
  let g : ℕ → ℝ := fun i ↦ if hi : i < r then t ⟨i, hi⟩ else 0
  have hstep : ∀ m : Fin r, chamberStep t m = g m.1 - g (m.1 + 1) := fun m ↦ by
    dsimp only [chamberStep, g]
    simp only [m.2, ↓reduceDIte]
    split_ifs
    · rfl
    · simp
  have hcongr : ∑ m : Fin r, chamberStep t m * fundCoweight r m j =
      ∑ m : Fin r, if j.1 ≤ m.1 then g m.1 - g (m.1 + 1) else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hstep m]
    by_cases hjm : j ≤ m
    · simp [fundCoweight, hjm, Fin.le_iff_val_le_val.mp hjm]
    · simp [fundCoweight, hjm, show ¬ j.1 ≤ m.1 from fun h ↦ hjm (Fin.le_iff_val_le_val.mpr h)]
  have hfilter : (∑ i ∈ Finset.range r, if j.1 ≤ i then g i - g (i + 1) else 0) =
      ∑ i ∈ Finset.Ico j.1 r, (g i - g (i + 1)) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext i
    simp [Finset.mem_Ico, Finset.mem_range, and_comm]
  rw [hcongr, Fin.sum_univ_eq_sum_range (fun i ↦ if j.1 ≤ i then g i - g (i + 1) else 0) r,
    hfilter, sum_Ico_sub_succ g j.1 r (Nat.le_of_lt j.2)]
  simp [g, j.2]
private theorem sum_chamberStep_eq_head {r : ℕ} (hr : 0 < r) (t : Fin r → ℝ) :
    ∑ m : Fin r, chamberStep t m = t ⟨0, hr⟩ := by
  have hle : ∀ m : Fin r, (⟨0, hr⟩ : Fin r) ≤ m :=
    fun m ↦ Fin.le_iff_val_le_val.mpr (Nat.zero_le m.1)
  simpa [fundCoweight, hle] using weylChamber_decomp t ⟨0, hr⟩

/-! ### Part II: Exponent Pairing, Unitary Half-Sum $\rho_{U(p, q)}$, and Chamber Margins -/

/-- Linear pairing $\langle w, t \rangle = \sum_{j : \mathrm{Fin}\,r} w_j t_j$ on `Fin r → ℝ`. -/
def evalWeight {r : ℕ} (w t : Fin r → ℝ) : ℝ := ∑ j : Fin r, w j * t j
/-- Evaluating any linear exponent weight at `0` gives `0`. -/
@[scoped simp] theorem evalWeight_zero_right {r : ℕ} (w : Fin r → ℝ) : evalWeight w 0 = 0 := by
  simp [evalWeight]
/-- Homogeneity of `evalWeight` along `chamberRay`. -/
@[scoped simp] theorem evalWeight_chamberRay {r : ℕ} (w v : Fin r → ℝ) (s : ℝ) :
    evalWeight w (chamberRay v s) = s * evalWeight w v := by
  simp only [evalWeight, chamberRay, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem continuous_evalWeight {r : ℕ} (w : Fin r → ℝ) : Continuous (evalWeight w) := by
  unfold evalWeight
  fun_prop
/-- Abel summation along fundamental coweights. -/
theorem evalWeight_eq_sum_coweight {r : ℕ} (w t : Fin r → ℝ) :
    evalWeight w t = ∑ m : Fin r, evalWeight w (fundCoweight r m) * chamberStep t m := by
  have h1 : evalWeight w t =
      ∑ j : Fin r, ∑ m : Fin r, w j * (chamberStep t m * fundCoweight r m j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.mul_sum, weylChamber_decomp t j]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [evalWeight, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Nonpositivity of `evalWeight w` on `IsWeylChamber` iff nonpositive on fundamental coweights. -/
theorem evalWeight_nonpos_iff_coweight {r : ℕ} (w : Fin r → ℝ) :
    (∀ t : Fin r → ℝ, IsWeylChamber t → evalWeight w t ≤ 0) ↔
      ∀ m : Fin r, evalWeight w (fundCoweight r m) ≤ 0 := by
  refine ⟨fun h m ↦ h (fundCoweight r m) (isWeylChamber_fundCoweight r m), fun hm t ht ↦ ?_⟩
  rw [evalWeight_eq_sum_coweight]
  exact Finset.sum_nonpos fun m _ ↦ mul_nonpos_of_nonpos_of_nonneg (hm m) (chamberStep_nonneg ht m)
/-- Restricted positive-root half-sum functional $\rho_{U(p, q)}(t)$ for $U(p, q)$. -/
def rhoUnitary (p q : ℕ) (t : Fin (min p q) → ℝ) : ℝ :=
  ∑ j : Fin (min p q), ((p + q : ℝ) - 1 - 2 * (j.1 : ℝ)) * t j
/-- At `t = 0`, `rhoUnitary p q` vanishes. -/
@[scoped simp] theorem rhoUnitary_zero (p q : ℕ) : rhoUnitary p q 0 = 0 := by simp [rhoUnitary]
/-- Homogeneity of `rhoUnitary p q` along `chamberRay`. -/
@[scoped simp] theorem rhoUnitary_chamberRay (p q : ℕ) (v : Fin (min p q) → ℝ) (s : ℝ) :
    rhoUnitary p q (chamberRay v s) = s * rhoUnitary p q v := by
  simp only [rhoUnitary, chamberRay, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem continuous_rhoUnitary (p q : ℕ) : Continuous (rhoUnitary p q) := by
  unfold rhoUnitary
  fun_prop
private theorem one_le_rhoUnitary_coeff (p q : ℕ) (j : Fin (min p q)) :
    1 ≤ (p + q : ℝ) - 1 - 2 * (j.1 : ℝ) := by
  have hjp : j.1 + 1 ≤ p := Nat.succ_le_of_lt (lt_of_lt_of_le j.2 (Nat.min_le_left p q))
  have hjq : j.1 + 1 ≤ q := Nat.succ_le_of_lt (lt_of_lt_of_le j.2 (Nat.min_le_right p q))
  have hreal : (2 : ℝ) * (j.1 : ℝ) + 2 ≤ (p + q : ℝ) := by
    exact_mod_cast (by omega : 2 * j.1 + 2 ≤ p + q)
  linarith
/-- Lower comparison `radialNorm t ≤ rhoUnitary p q t` on `IsWeylChamber`. -/
theorem radialNorm_le_rhoUnitary {p q : ℕ} {t : Fin (min p q) → ℝ} (ht : IsWeylChamber t) :
    radialNorm t ≤ rhoUnitary p q t := by
  rw [radialNorm, rhoUnitary]
  exact Finset.sum_le_sum fun j _ ↦ by nlinarith [one_le_rhoUnitary_coeff p q j, ht.1 j]
/-- Upper comparison `rhoUnitary p q t ≤ ((p + q : ℝ) - 1) * radialNorm t` on `IsWeylChamber`. -/
theorem rhoUnitary_le_mul_radialNorm {p q : ℕ} {t : Fin (min p q) → ℝ} (ht : IsWeylChamber t) :
    rhoUnitary p q t ≤ ((p + q : ℝ) - 1) * radialNorm t := by
  rw [rhoUnitary, radialNorm, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) j.1, ht.1 j]
/-- Nonnegativity of `rhoUnitary p q` on `IsWeylChamber`. -/
theorem rhoUnitary_nonneg {p q : ℕ} {t : Fin (min p q) → ℝ} (ht : IsWeylChamber t) :
    0 ≤ rhoUnitary p q t := (radialNorm_nonneg ht).trans (radialNorm_le_rhoUnitary ht)
/-- On `IsWeylChamber`, `rhoUnitary p q t > 0` holds if and only if `t ≠ 0`. -/
theorem rhoUnitary_pos_iff {p q : ℕ} {t : Fin (min p q) → ℝ} (ht : IsWeylChamber t) :
    0 < rhoUnitary p q t ↔ t ≠ 0 := by
  rw [← radialNorm_pos_iff ht]
  refine ⟨fun hpos ↦ ?_, fun hrad ↦ lt_of_lt_of_le hrad (radialNorm_le_rhoUnitary ht)⟩
  by_contra hle
  have ht0 := (radialNorm_eq_zero_iff ht).mp (le_antisymm (not_lt.mp hle) (radialNorm_nonneg ht))
  rw [ht0, rhoUnitary_zero] at hpos
  exact lt_irrefl 0 hpos
private theorem exists_head_margin_of_coweight_neg {r : ℕ} (hr : 0 < r) {w : Fin r → ℝ}
    (hm : ∀ m : Fin r, evalWeight w (fundCoweight r m) < 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ t : Fin r → ℝ, IsWeylChamber t → evalWeight w t ≤ -η * t ⟨0, hr⟩ := by
  let hmem : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  let η : ℝ := Finset.univ.inf' hmem (fun m ↦ -evalWeight w (fundCoweight r m))
  refine ⟨η, (Finset.lt_inf'_iff hmem).mpr fun m _ ↦ neg_pos.mpr (hm m), fun t ht ↦ ?_⟩
  rw [evalWeight_eq_sum_coweight w t, ← sum_chamberStep_eq_head hr t, Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right ?_ (chamberStep_nonneg ht m)
  linarith [Finset.inf'_le (fun i ↦ -evalWeight w (fundCoweight r i)) (Finset.mem_univ m)]
/-- Strict negativity of `evalWeight w` on `IsWeylChamber \ {0}` iff negative on all coweights. -/
theorem evalWeight_neg_iff_coweight {r : ℕ} (w : Fin r → ℝ) :
    (∀ t : Fin r → ℝ, IsWeylChamber t → t ≠ 0 → evalWeight w t < 0) ↔
      ∀ m : Fin r, evalWeight w (fundCoweight r m) < 0 := by
  refine ⟨fun h m ↦ h _ (isWeylChamber_fundCoweight r m) (fundCoweight_ne_zero r m),
    fun hm t ht hne ↦ ?_⟩
  have hpos_rad : 0 < radialNorm t := (radialNorm_pos_iff ht).mpr hne
  have hr : 0 < r := by
    by_contra hr0
    obtain rfl : r = 0 := Nat.eq_zero_of_not_pos hr0
    simp [radialNorm] at hpos_rad
  obtain ⟨η, hη_pos, hbound⟩ := exists_head_margin_of_coweight_neg hr hm
  have hhead : 0 < t ⟨0, hr⟩ := by
    nlinarith [radialNorm_le_mul_head hr ht, Nat.cast_pos (α := ℝ).mpr hr]
  nlinarith [hbound t ht]
/-- Strict negativity on nonzero chamber vectors iff uniform `-eps * rhoUnitary` margin. -/
theorem evalWeight_neg_iff_rho_margin {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (w : Fin (min p q) → ℝ) :
    (∀ t : Fin (min p q) → ℝ, IsWeylChamber t → t ≠ 0 → evalWeight w t < 0) ↔
      ∃ eps : ℝ, 0 < eps ∧
        ∀ t : Fin (min p q) → ℝ, IsWeylChamber t → evalWeight w t ≤ -eps * rhoUnitary p q t := by
  refine ⟨fun hneg ↦ ?_, fun ⟨eps, heps, hmargin⟩ t ht hne ↦ ?_⟩
  · have hr : 0 < min p q := lt_min hp hq
    obtain ⟨η, hη_pos, hstep_bound⟩ :=
      exists_head_margin_of_coweight_neg hr ((evalWeight_neg_iff_coweight w).mp hneg)
    have hpq_r : (2 : ℝ) ≤ (p + q : ℝ) := by exact_mod_cast (by omega : 2 ≤ p + q)
    let den : ℝ := ((min p q : ℕ) : ℝ) * ((p + q : ℝ) - 1)
    have hden_pos : 0 < den := mul_pos (Nat.cast_pos.mpr hr) (by linarith)
    refine ⟨η / den, div_pos hη_pos hden_pos, fun t ht ↦ ?_⟩
    have hrho_head : rhoUnitary p q t ≤ den * t ⟨0, hr⟩ := by
      nlinarith [rhoUnitary_le_mul_radialNorm ht, radialNorm_le_mul_head hr ht]
    have hmul_div : (η / den) * rhoUnitary p q t ≤ η * t ⟨0, hr⟩ := by
      simpa only [← mul_assoc, div_mul_cancel₀ η hden_pos.ne'] using
        mul_le_mul_of_nonneg_left hrho_head (div_nonneg hη_pos.le hden_pos.le)
    linarith [hstep_bound t ht]
  · nlinarith [(rhoUnitary_pos_iff ht).mpr hne, hmargin t ht]

/-! ### Part III: Polynomial-Exponential Integrability and Divergence on `Set.Ici (0 : ℝ)` -/

/-- Closed-form bound $(1 + x)^d \exp(-\delta x) \le (1 + d / \delta)^d$ for $\delta > 0$. -/
theorem poly_mul_exp_neg_le (d : ℕ) {δ x : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x) :
    (1 + x) ^ d * Real.exp (-δ * x) ≤ (1 + (d : ℝ) / δ) ^ d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp only [pow_zero, one_mul]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    let α : ℝ := δ / (d : ℝ)
    have hα_pos : 0 < α := div_pos hδ hd_pos
    have hprod_one : ((d : ℝ) / δ) * α = 1 := by
      dsimp only [α]
      field_simp [hδ.ne', hd_pos.ne']
    have hlin : 1 + x ≤ (1 + (d : ℝ) / δ) * (1 + α * x) := by
      have h1 := add_nonneg (div_nonneg hd_pos.le hδ.le) (mul_nonneg hα_pos.le hx)
      have hr : (1 + (d : ℝ) / δ) * (1 + α * x) =
          1 + (((d : ℝ) / δ) * α) * x + ((d : ℝ) / δ + α * x) := by ring
      rw [hr, hprod_one, one_mul]
      linarith
    have hexp_step : 1 + x ≤ (1 + (d : ℝ) / δ) * Real.exp (α * x) :=
      hlin.trans (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (α * x)])
        (by positivity))
    have hp1 := pow_le_pow_left₀ (by linarith) hexp_step d
    have hda : (d : ℝ) * (α * x) = δ * x := by rw [← mul_assoc, mul_div_cancel₀ _ hd_pos.ne']
    rw [mul_pow, ← Real.exp_nat_mul, hda] at hp1
    have hmul := mul_le_mul_of_nonneg_right hp1 (Real.exp_pos (-δ * x)).le
    rw [mul_assoc, ← Real.exp_add, show δ * x + -δ * x = 0 by ring, Real.exp_zero, mul_one] at hmul
    exact hmul
private theorem integrableOn_exp_neg_mul_Ici {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-b * s)) (Ici (0 : ℝ)) :=
  Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (exp_neg_integrableOn_Ioi 0 hb)
/-- Any function bounded below by `c > 0` on `[0, ∞)` fails `IntegrableOn` on `Set.Ici (0 : ℝ)`. -/
theorem not_integrableOn_of_const_le_Ici {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hle : ∀ s : ℝ, 0 ≤ s → c ≤ f s) : ¬ IntegrableOn f (Ici (0 : ℝ)) := by
  intro hf
  have hone : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ici (0 : ℝ)) := by
    refine (hf.const_mul c⁻¹).mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
    rw [Real.norm_eq_abs, abs_one, ← inv_mul_cancel₀ hc.ne']
    exact mul_le_mul_of_nonneg_left (hle s (mem_Ici.mp hs)) (inv_nonneg.mpr hc.le)
  have h_ioi : IntegrableOn (fun x : ℝ ↦ x ^ (0 : ℝ)) (Ioi (0 : ℝ)) := by
    simpa [Real.rpow_zero] using hone.mono_set Ioi_subset_Ici_self
  exact not_integrableOn_Ioi_rpow_of_neg_one_le (by norm_num : (-1 : ℝ) ≤ 0) h_ioi
/-- `s ↦ Real.exp (a * s)` is integrable on `Set.Ici (0 : ℝ)` if and only if `a < 0`. -/
theorem integrableOn_exp_mul_Ici_iff (a : ℝ) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (a * s)) (Ici (0 : ℝ)) ↔ a < 0 := by
  refine ⟨fun hint ↦ ?_, fun ha ↦ by
    simpa [neg_neg] using integrableOn_exp_neg_mul_Ici (neg_pos.mpr ha)⟩
  by_contra hge
  exact not_integrableOn_of_const_le_Ici zero_lt_one
    (fun s hs ↦ Real.one_le_exp (mul_nonneg (not_lt.mp hge) hs)) hint
/-- For `N : ℕ` and `b > 0`, `(1 + s) ^ N * Real.exp (-b * s)` is `IntegrableOn` on `[0, ∞)`. -/
theorem integrableOn_poly_exp_Ici (N : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun s : ℝ ↦ (1 + s) ^ N * Real.exp (-b * s)) (Ici (0 : ℝ)) := by
  have hb2 : 0 < b / 2 := half_pos hb
  have hdom := (integrableOn_exp_neg_mul_Ici hb2).const_mul ((1 + (N : ℝ) / (b / 2)) ^ N)
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ (1 + s) ^ N * Real.exp (-b * s))
      (volume.restrict (Ici (0 : ℝ))) :=
    (by fun_prop : Continuous fun s : ℝ ↦ (1 + s) ^ N * Real.exp (-b * s)).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  have hs0 : 0 ≤ s := mem_Ici.mp hs
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith) N) (Real.exp_pos _).le)]
  have hsplit : (1 + s) ^ N * Real.exp (-b * s) =
      ((1 + s) ^ N * Real.exp (-(b / 2) * s)) * Real.exp (-(b / 2) * s) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hsplit]
  exact mul_le_mul_of_nonneg_right (poly_mul_exp_neg_le N hb2 hs0) (Real.exp_pos _).le

/-! ### Part IV: Casselman--Milicic Asymptotics & Discrete Series $L^2$ Equivalence -/

/-- Asymptotic Cartan radial measure density $\exp(2 \rho_{U(p, q)}(t))$ on `Fin (min p q) → ℝ`. -/
def cartanDensity (p q : ℕ) (t : Fin (min p q) → ℝ) : ℝ := Real.exp (2 * rhoUnitary p q t)
private theorem cartanDensity_pos (p q : ℕ) (t : Fin (min p q) → ℝ) : 0 < cartanDensity p q t :=
  Real.exp_pos _
private theorem cartanDensity_chamberRay (p q : ℕ) (v : Fin (min p q) → ℝ) (s : ℝ) :
    cartanDensity p q (chamberRay v s) = Real.exp (2 * s * rhoUnitary p q v) := by
  rw [cartanDensity, rhoUnitary_chamberRay, ← mul_assoc]
private theorem continuous_cartanDensity (p q : ℕ) : Continuous (cartanDensity p q) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_rhoUnitary p q))
/-- $K$-finite matrix coefficient along `Fin (min p q) → ℝ` with finite Casselman exponents. -/
structure MatrixCoeff (p q numExp : ℕ) where
  /-- Matrix coefficient evaluation along `Fin (min p q) → ℝ`. -/
  val : (Fin (min p q) → ℝ) → ℝ
  /-- Finite set of leading real Casselman exponent weights relative to `-rhoUnitary p q`. -/
  exponents : Fin numExp → Fin (min p q) → ℝ
  /-- Polynomial multiplicity degree in `(1 + radialNorm t) ^ polyDeg`. -/
  polyDeg : ℕ
  /-- Positive leading-term lower envelope constant along `IsWeylChamber`. -/
  lowerConst : ℝ
  /-- Upper Casselman--Milicic envelope constant along `IsWeylChamber`. -/
  upperConst : ℝ
/-- Extensionality of `MatrixCoeff`. -/
@[scoped ext] theorem MatrixCoeff.ext {p q numExp : ℕ} {c₁ c₂ : MatrixCoeff p q numExp}
    (hval : c₁.val = c₂.val) (hexp : c₁.exponents = c₂.exponents) (hdeg : c₁.polyDeg = c₂.polyDeg)
    (hlow : c₁.lowerConst = c₂.lowerConst) (hupp : c₁.upperConst = c₂.upperConst) : c₁ = c₂ := by
  cases c₁
  cases c₂
  congr
/-- Casselman--Milicic asymptotic expansion predicate for a `MatrixCoeff` along `IsWeylChamber`. -/
def IsCasselmanAsymptotic {p q numExp : ℕ} (c : MatrixCoeff p q numExp) : Prop :=
  Continuous c.val ∧ 0 < c.lowerConst ∧
    (∀ t : Fin (min p q) → ℝ, IsWeylChamber t →
      |c.val t| ≤ c.upperConst * (1 + radialNorm t) ^ c.polyDeg *
        ∑ k : Fin numExp, Real.exp (evalWeight (c.exponents k) t - rhoUnitary p q t)) ∧
    ∀ (k : Fin numExp) (t : Fin (min p q) → ℝ), IsWeylChamber t →
      c.lowerConst * Real.exp (evalWeight (c.exponents k) t - rhoUnitary p q t) ≤ |c.val t|
/-- Unfolding of `IsCasselmanAsymptotic`. -/
@[scoped simp] theorem isCasselmanAsymptotic_iff {p q numExp : ℕ} (c : MatrixCoeff p q numExp) :
    IsCasselmanAsymptotic c ↔ Continuous c.val ∧ 0 < c.lowerConst ∧
      (∀ t : Fin (min p q) → ℝ, IsWeylChamber t →
        |c.val t| ≤ c.upperConst * (1 + radialNorm t) ^ c.polyDeg *
          ∑ k : Fin numExp, Real.exp (evalWeight (c.exponents k) t - rhoUnitary p q t)) ∧
      ∀ (k : Fin numExp) (t : Fin (min p q) → ℝ), IsWeylChamber t →
        c.lowerConst * Real.exp (evalWeight (c.exponents k) t - rhoUnitary p q t) ≤ |c.val t| :=
  Iff.rfl
private theorem upperConst_pos_of_asymptotic {p q numExp : ℕ} {c : MatrixCoeff p q numExp}
    (hc : IsCasselmanAsymptotic c) (hnum : 0 < numExp) : 0 < c.upperConst := by
  have hlow := hc.2.2.2 ⟨0, hnum⟩ 0 (isWeylChamber_zero (min p q))
  have hupp := hc.2.2.1 0 (isWeylChamber_zero (min p q))
  simp only [evalWeight_zero_right, rhoUnitary_zero, sub_self, Real.exp_zero, mul_one,
    radialNorm_zero, add_zero, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hlow hupp
  nlinarith [hc.2.1, hlow.trans hupp, Nat.cast_pos (α := ℝ).mpr hnum]
/-- Strict negativity of all leading Casselman exponents on nonzero chamber vectors. -/
def IsNegExponents {p q numExp : ℕ} (c : MatrixCoeff p q numExp) : Prop :=
  ∀ (k : Fin numExp) (t : Fin (min p q) → ℝ),
    IsWeylChamber t → t ≠ 0 → evalWeight (c.exponents k) t < 0
/-- Unfolding of `IsNegExponents`. -/
@[scoped simp] theorem isNegExponents_iff {p q numExp : ℕ} (c : MatrixCoeff p q numExp) :
    IsNegExponents c ↔ ∀ (k : Fin numExp) (t : Fin (min p q) → ℝ),
      IsWeylChamber t → t ≠ 0 → evalWeight (c.exponents k) t < 0 := Iff.rfl
/-- Uniform discrete-series decay margin across `IsWeylChamber`. -/
def IsDiscreteMargin {p q numExp : ℕ} (c : MatrixCoeff p q numExp) : Prop :=
  ∃ eps C : ℝ, 0 < eps ∧ 0 < C ∧ ∀ t : Fin (min p q) → ℝ, IsWeylChamber t →
    |c.val t| ≤ C * Real.exp (-(1 + eps) * rhoUnitary p q t)
/-- Unfolding of `IsDiscreteMargin`. -/
@[scoped simp] theorem isDiscreteMargin_iff {p q numExp : ℕ} (c : MatrixCoeff p q numExp) :
    IsDiscreteMargin c ↔ ∃ eps C : ℝ, 0 < eps ∧ 0 < C ∧ ∀ t : Fin (min p q) → ℝ, IsWeylChamber t →
      |c.val t| ≤ C * Real.exp (-(1 + eps) * rhoUnitary p q t) := Iff.rfl
/-- Raywise $L^2$ square-integrability against `cartanDensity p q` on `Set.Ici (0 : ℝ)`. -/
def IsCartanL2 {p q numExp : ℕ} (c : MatrixCoeff p q numExp) : Prop :=
  ∀ v : Fin (min p q) → ℝ, IsWeylChamber v → v ≠ 0 →
    IntegrableOn (fun s : ℝ ↦ (c.val (chamberRay v s)) ^ 2 * cartanDensity p q (chamberRay v s))
      (Ici (0 : ℝ))
/-- Unfolding of `IsCartanL2`. -/
@[scoped simp] theorem isCartanL2_iff {p q numExp : ℕ} (c : MatrixCoeff p q numExp) :
    IsCartanL2 c ↔ ∀ v : Fin (min p q) → ℝ, IsWeylChamber v → v ≠ 0 →
      IntegrableOn (fun s : ℝ ↦ (c.val (chamberRay v s)) ^ 2 * cartanDensity p q (chamberRay v s))
        (Ici (0 : ℝ)) := Iff.rfl
/-- Strict negativity of all leading Casselman exponents implies `IsDiscreteMargin`. -/
theorem discreteMargin_of_negExponents {p q numExp : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hnum : 0 < numExp) {c : MatrixCoeff p q numExp} (hc : IsCasselmanAsymptotic c)
    (hneg : IsNegExponents c) : IsDiscreteMargin c := by
  choose epsFn heps_pos heps_le using fun k : Fin numExp ↦
    (evalWeight_neg_iff_rho_margin hp hq (c.exponents k)).mp (hneg k)
  let hmem : (Finset.univ : Finset (Fin numExp)).Nonempty := ⟨⟨0, hnum⟩, Finset.mem_univ _⟩
  let eps₀ : ℝ := Finset.univ.inf' hmem epsFn
  have heps₀_pos : 0 < eps₀ := (Finset.lt_inf'_iff hmem).mpr fun k _ ↦ heps_pos k
  let δ : ℝ := eps₀ / 2
  have hδ_pos : 0 < δ := half_pos heps₀_pos
  have hupp_pos : 0 < c.upperConst := upperConst_pos_of_asymptotic hc hnum
  let M : ℝ := (1 + (c.polyDeg : ℝ) / δ) ^ c.polyDeg
  refine ⟨δ, c.upperConst * (numExp : ℝ) * M, hδ_pos,
    mul_pos (mul_pos hupp_pos (Nat.cast_pos.mpr hnum)) (pow_pos (by positivity) c.polyDeg),
    fun t ht ↦ ?_⟩
  have hrad0 : 0 ≤ radialNorm t := radialNorm_nonneg ht
  have hsum_le : ∑ k : Fin numExp, Real.exp (evalWeight (c.exponents k) t - rhoUnitary p q t) ≤
      (numExp : ℝ) * Real.exp (-(1 + eps₀) * rhoUnitary p q t) := by
    calc ∑ k : Fin numExp, Real.exp (evalWeight (c.exponents k) t - rhoUnitary p q t)
      _ ≤ ∑ _k : Fin numExp, Real.exp (-(1 + eps₀) * rhoUnitary p q t) := by
          refine Finset.sum_le_sum fun k _ ↦ Real.exp_le_exp.mpr ?_
          have hk_ge : eps₀ ≤ epsFn k := Finset.inf'_le _ (Finset.mem_univ k)
          nlinarith [heps_le k t ht, rhoUnitary_nonneg ht]
      _ = (numExp : ℝ) * Real.exp (-(1 + eps₀) * rhoUnitary p q t) := by simp
  have hexp_split : (1 + radialNorm t) ^ c.polyDeg * Real.exp (-(1 + eps₀) * rhoUnitary p q t) ≤
      M * Real.exp (-(1 + δ) * rhoUnitary p q t) := by
    have h1 : (1 + radialNorm t) ^ c.polyDeg * Real.exp (-(1 + eps₀) * rhoUnitary p q t) ≤
        ((1 + radialNorm t) ^ c.polyDeg * Real.exp (-δ * radialNorm t)) *
          Real.exp (-(1 + δ) * rhoUnitary p q t) := by
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg (by linarith) _)
      dsimp only [δ]
      nlinarith [radialNorm_le_rhoUnitary ht]
    exact h1.trans (mul_le_mul_of_nonneg_right (poly_mul_exp_neg_le c.polyDeg hδ_pos hrad0)
      (Real.exp_pos _).le)
  calc |c.val t|
    _ ≤ c.upperConst * (1 + radialNorm t) ^ c.polyDeg *
          ((numExp : ℝ) * Real.exp (-(1 + eps₀) * rhoUnitary p q t)) :=
        (hc.2.2.1 t ht).trans (mul_le_mul_of_nonneg_left hsum_le
          (mul_nonneg hupp_pos.le (pow_nonneg (by linarith) c.polyDeg)))
    _ = c.upperConst * (numExp : ℝ) *
          ((1 + radialNorm t) ^ c.polyDeg * Real.exp (-(1 + eps₀) * rhoUnitary p q t)) := by ring
    _ ≤ c.upperConst * (numExp : ℝ) * (M * Real.exp (-(1 + δ) * rhoUnitary p q t)) :=
        mul_le_mul_of_nonneg_left hexp_split (mul_nonneg hupp_pos.le (Nat.cast_nonneg numExp))
    _ = c.upperConst * (numExp : ℝ) * M * Real.exp (-(1 + δ) * rhoUnitary p q t) := by ring
/-- Uniform $\varepsilon$-decay margin implies `IsCartanL2` via exponential integrability. -/
theorem cartanL2_of_discreteMargin {p q numExp : ℕ} {c : MatrixCoeff p q numExp}
    (hcont : Continuous c.val) (hmargin : IsDiscreteMargin c) : IsCartanL2 c := by
  obtain ⟨eps, C, heps, _hC, hbound⟩ := hmargin
  intro v hv hv_ne
  have hrho_pos : 0 < rhoUnitary p q v := (rhoUnitary_pos_iff hv).mpr hv_ne
  let rate : ℝ := 2 * eps * rhoUnitary p q v
  have hdom := (integrableOn_exp_neg_mul_Ici
    (mul_pos (mul_pos zero_lt_two heps) hrho_pos : 0 < rate)).const_mul (C ^ 2)
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ (c.val (chamberRay v s)) ^ 2 * cartanDensity p q (chamberRay v s))
      (volume.restrict (Ici (0 : ℝ))) :=
    (((hcont.comp (continuous_chamberRay v)).pow 2).mul
      ((continuous_cartanDensity p q).comp (continuous_chamberRay v))).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  have hval_le : |c.val (chamberRay v s)| ≤
      C * Real.exp (-(1 + eps) * (s * rhoUnitary p q v)) := by
    simpa [rhoUnitary_chamberRay] using
      hbound (chamberRay v s) (isWeylChamber_chamberRay hv (mem_Ici.mp hs))
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hval_le 2
  rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at hpow
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (cartanDensity_pos p q _).le),
    cartanDensity_chamberRay]
  refine (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  push_cast
  ring
/-- `IsCartanL2` forces every leading Casselman exponent to be strictly negative. -/
theorem negExponents_of_cartanL2 {p q numExp : ℕ} {c : MatrixCoeff p q numExp}
    (hc : IsCasselmanAsymptotic c) (hl2 : IsCartanL2 c) : IsNegExponents c := by
  intro k t ht hne
  by_contra hge
  have hw0 : 0 ≤ evalWeight (c.exponents k) t := not_lt.mp hge
  refine not_integrableOn_of_const_le_Ici (sq_pos_of_pos hc.2.1) (fun s hs ↦ ?_) (hl2 t ht hne)
  have hlow := hc.2.2.2 k (chamberRay t s) (isWeylChamber_chamberRay ht hs)
  have hpow := pow_le_pow_left₀ (mul_nonneg hc.2.1.le (Real.exp_pos _).le) hlow 2
  rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at hpow
  rw [cartanDensity_chamberRay]
  have hsimp :
      (c.lowerConst ^ 2 * Real.exp ((2 : ℕ) * (evalWeight (c.exponents k) (chamberRay t s) -
        rhoUnitary p q (chamberRay t s)))) * Real.exp (2 * s * rhoUnitary p q t) =
      c.lowerConst ^ 2 * Real.exp (2 * s * evalWeight (c.exponents k) t) := by
    rw [mul_assoc, ← Real.exp_add, evalWeight_chamberRay, rhoUnitary_chamberRay]
    congr 2
    push_cast
    ring
  have hexp_ge : c.lowerConst ^ 2 ≤
      c.lowerConst ^ 2 * Real.exp (2 * s * evalWeight (c.exponents k) t) := by
    nlinarith [Real.one_le_exp (by nlinarith : 0 ≤ 2 * s * evalWeight (c.exponents k) t),
      sq_pos_of_pos hc.2.1]
  rw [← hsimp] at hexp_ge
  exact hexp_ge.trans (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le)
/-- **Knapp Theorem 8.48 (Discrete Series Decay Margin Equivalence)**. -/
theorem knapp_discrete_series_iff {p q numExp : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hnum : 0 < numExp)
    {c : MatrixCoeff p q numExp} (hc : IsCasselmanAsymptotic c) :
    IsCartanL2 c ↔ IsDiscreteMargin c :=
  ⟨fun hl2 ↦ discreteMargin_of_negExponents hp hq hnum hc (negExponents_of_cartanL2 hc hl2),
    cartanL2_of_discreteMargin hc.1⟩
/-- **Casselman--Milicic Theorem 8.1 ($L^2$ Exponent Negativity Equivalence)**. -/
theorem casselman_milicic_l2_iff {p q numExp : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hnum : 0 < numExp)
    {c : MatrixCoeff p q numExp} (hc : IsCasselmanAsymptotic c) :
    IsCartanL2 c ↔ IsNegExponents c :=
  ⟨negExponents_of_cartanL2 hc,
    fun hneg ↦ cartanL2_of_discreteMargin hc.1 (discreteMargin_of_negExponents hp hq hnum hc hneg)⟩
/-- **Fundamental-Coweight Discrete Series Criterion**. -/
theorem discrete_coweight_l2_iff {p q numExp : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hnum : 0 < numExp)
    {c : MatrixCoeff p q numExp} (hc : IsCasselmanAsymptotic c) :
    IsCartanL2 c ↔ ∀ (k : Fin numExp) (m : Fin (min p q)),
      evalWeight (c.exponents k) (fundCoweight (min p q) m) < 0 :=
  (casselman_milicic_l2_iff hp hq hnum hc).trans
    ⟨fun h k ↦ (evalWeight_neg_iff_coweight (c.exponents k)).mp (h k),
      fun h k ↦ (evalWeight_neg_iff_coweight (c.exponents k)).mpr (h k)⟩

/-! ### Part V: Harish-Chandra Spherical Majorant & Tempered Weak Inequality Equivalence -/

/-- Harish-Chandra spherical majorant envelope on $U(p, q)$ along `Fin (min p q) → ℝ`. -/
structure SphericalMajorant (p q : ℕ) where
  /-- Harish-Chandra spherical function envelope $\Xi(t)$ on `Fin (min p q) → ℝ`. -/
  xi : (Fin (min p q) → ℝ) → ℝ
  /-- Polynomial growth degree $d_0$ in $(1 + \|t\|)^{d_0}$. -/
  xiDeg : ℕ
  /-- Positive upper envelope constant $C_0$. -/
  xiConst : ℝ
/-- Extensionality of `SphericalMajorant`. -/
@[scoped ext] theorem SphericalMajorant.ext {p q : ℕ} {S₁ S₂ : SphericalMajorant p q}
    (hxi : S₁.xi = S₂.xi) (hdeg : S₁.xiDeg = S₂.xiDeg) (hconst : S₁.xiConst = S₂.xiConst) :
    S₁ = S₂ := by
  cases S₁
  cases S₂
  congr
/-- Harish-Chandra two-sided spherical majorant law across `IsWeylChamber`. -/
def IsSphericalMajorant {p q : ℕ} (S : SphericalMajorant p q) : Prop :=
  Continuous S.xi ∧ 0 < S.xiConst ∧
    (∀ t : Fin (min p q) → ℝ, IsWeylChamber t → Real.exp (-rhoUnitary p q t) ≤ S.xi t) ∧
    ∀ t : Fin (min p q) → ℝ, IsWeylChamber t →
      S.xi t ≤ S.xiConst * (1 + radialNorm t) ^ S.xiDeg * Real.exp (-rhoUnitary p q t)
/-- Unfolding of `IsSphericalMajorant`. -/
@[scoped simp] theorem isSphericalMajorant_iff {p q : ℕ} (S : SphericalMajorant p q) :
    IsSphericalMajorant S ↔ Continuous S.xi ∧ 0 < S.xiConst ∧
      (∀ t : Fin (min p q) → ℝ, IsWeylChamber t → Real.exp (-rhoUnitary p q t) ≤ S.xi t) ∧
      ∀ t : Fin (min p q) → ℝ, IsWeylChamber t →
        S.xi t ≤ S.xiConst * (1 + radialNorm t) ^ S.xiDeg * Real.exp (-rhoUnitary p q t) := Iff.rfl
/-- Canonical closed-form `SphericalMajorant` on $U(p, q)$. -/
def canonicalXi (p q : ℕ) : SphericalMajorant p q :=
  ⟨fun t ↦ (1 + |radialNorm t|) ^ (min p q) * Real.exp (-rhoUnitary p q t), min p q, 1⟩
/-- `canonicalXi p q` satisfies `IsSphericalMajorant` for all `p, q : ℕ`. -/
theorem isSphericalMajorant_canonicalXi (p q : ℕ) : IsSphericalMajorant (canonicalXi p q) := by
  refine ⟨?_, zero_lt_one, fun t _ ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only [canonicalXi]
    exact ((continuous_const.add (continuous_radialNorm (min p q)).abs).pow (min p q)).mul
      (Real.continuous_exp.comp (continuous_rhoUnitary p q).neg)
  · dsimp only [canonicalXi]
    have hp1 : 1 ≤ (1 + |radialNorm t|) ^ (min p q) :=
      one_le_pow₀ (by linarith [abs_nonneg (radialNorm t)])
    nlinarith [(Real.exp_pos (-rhoUnitary p q t)).le]
  · dsimp only [canonicalXi]
    rw [abs_of_nonneg (radialNorm_nonneg ht), one_mul]
/-- Nonpositivity of all leading real Casselman exponents on `IsWeylChamber`. -/
def IsNonposExponents {p q numExp : ℕ} (c : MatrixCoeff p q numExp) : Prop :=
  ∀ (k : Fin numExp) (t : Fin (min p q) → ℝ), IsWeylChamber t → evalWeight (c.exponents k) t ≤ 0
/-- Unfolding of `IsNonposExponents`. -/
@[scoped simp] theorem isNonposExponents_iff {p q numExp : ℕ} (c : MatrixCoeff p q numExp) :
    IsNonposExponents c ↔ ∀ (k : Fin numExp) (t : Fin (min p q) → ℝ),
      IsWeylChamber t → evalWeight (c.exponents k) t ≤ 0 := Iff.rfl
/-- Harish-Chandra's **weak inequality** relative to a spherical majorant `S`. -/
def IsTemperedWeak {p q : ℕ} (S : SphericalMajorant p q) (f : (Fin (min p q) → ℝ) → ℝ) : Prop :=
  ∃ (C : ℝ) (m : ℕ), 0 < C ∧
    ∀ t : Fin (min p q) → ℝ, IsWeylChamber t → |f t| ≤ C * (1 + radialNorm t) ^ m * S.xi t
/-- Unfolding of `IsTemperedWeak`. -/
@[scoped simp] theorem isTemperedWeak_iff {p q : ℕ} (S : SphericalMajorant p q)
    (f : (Fin (min p q) → ℝ) → ℝ) :
    IsTemperedWeak S f ↔ ∃ (C : ℝ) (m : ℕ), 0 < C ∧
      ∀ t : Fin (min p q) → ℝ, IsWeylChamber t → |f t| ≤ C * (1 + radialNorm t) ^ m * S.xi t :=
  Iff.rfl
/-- Invariance of Harish-Chandra's weak inequality across any two valid spherical majorants. -/
theorem isTemperedWeak_congr_majorant {p q : ℕ} {S₁ S₂ : SphericalMajorant p q}
    (hS₁ : IsSphericalMajorant S₁) (hS₂ : IsSphericalMajorant S₂)
    (f : (Fin (min p q) → ℝ) → ℝ) : IsTemperedWeak S₁ f ↔ IsTemperedWeak S₂ f := by
  have transfer : ∀ {A B : SphericalMajorant p q}, IsSphericalMajorant A → IsSphericalMajorant B →
      IsTemperedWeak A f → IsTemperedWeak B f := by
    intro A B hA hB ⟨C, m, hC, hbound⟩
    refine ⟨C * A.xiConst, m + A.xiDeg, mul_pos hC hA.2.1, fun t ht ↦ ?_⟩
    have hrad0 : 0 ≤ radialNorm t := radialNorm_nonneg ht
    calc |f t|
      _ ≤ C * (1 + radialNorm t) ^ m *
            (A.xiConst * (1 + radialNorm t) ^ A.xiDeg * Real.exp (-rhoUnitary p q t)) :=
          (hbound t ht).trans (mul_le_mul_of_nonneg_left (hA.2.2.2 t ht)
            (mul_nonneg hC.le (pow_nonneg (by linarith) m)))
      _ = C * A.xiConst * (1 + radialNorm t) ^ (m + A.xiDeg) * Real.exp (-rhoUnitary p q t) := by
          rw [pow_add]
          ring
      _ ≤ C * A.xiConst * (1 + radialNorm t) ^ (m + A.xiDeg) * B.xi t :=
          mul_le_mul_of_nonneg_left (hB.2.2.1 t ht)
            (mul_nonneg (mul_nonneg hC.le hA.2.1.le) (pow_nonneg (by linarith) _))
  exact ⟨transfer hS₁ hS₂, transfer hS₂ hS₁⟩
/-- Nonpositivity of all leading Casselman exponents implies Harish-Chandra's weak inequality. -/
theorem temperedWeak_of_nonposExponents {p q numExp : ℕ} (hnum : 0 < numExp)
    {S : SphericalMajorant p q} (hS : IsSphericalMajorant S) {c : MatrixCoeff p q numExp}
    (hc : IsCasselmanAsymptotic c) (hnonpos : IsNonposExponents c) : IsTemperedWeak S c.val := by
  have hupp_pos : 0 < c.upperConst := upperConst_pos_of_asymptotic hc hnum
  refine ⟨c.upperConst * (numExp : ℝ), c.polyDeg, mul_pos hupp_pos (Nat.cast_pos.mpr hnum),
    fun t ht ↦ ?_⟩
  have hrad0 : 0 ≤ radialNorm t := radialNorm_nonneg ht
  have hsum_le : ∑ k : Fin numExp, Real.exp (evalWeight (c.exponents k) t - rhoUnitary p q t) ≤
      (numExp : ℝ) * S.xi t := by
    calc ∑ k : Fin numExp, Real.exp (evalWeight (c.exponents k) t - rhoUnitary p q t)
      _ ≤ ∑ _k : Fin numExp, S.xi t := Finset.sum_le_sum fun k _ ↦
          (Real.exp_le_exp.mpr (by linarith [hnonpos k t ht])).trans (hS.2.2.1 t ht)
      _ = (numExp : ℝ) * S.xi t := by simp
  exact ((hc.2.2.1 t ht).trans (mul_le_mul_of_nonneg_left hsum_le
    (mul_nonneg hupp_pos.le (pow_nonneg (by linarith) _)))).trans (le_of_eq (by ring))
private theorem nonpos_of_ray_xi_bound {p q : ℕ} {S : SphericalMajorant p q}
    (hS : IsSphericalMajorant S) {t : Fin (min p q) → ℝ} (ht : IsWeylChamber t)
    {c₀ C γ : ℝ} (m : ℕ) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hray : ∀ s : ℝ, 0 ≤ s → c₀ * Real.exp (s * γ - rhoUnitary p q (chamberRay t s)) ≤
      C * (1 + radialNorm (chamberRay t s)) ^ m * S.xi (chamberRay t s)) : γ ≤ 0 := by
  by_contra hpos_neg
  have hγ : 0 < γ := not_le.mp hpos_neg
  let δ : ℝ := γ / 2
  have hδ : 0 < δ := half_pos hγ
  let D : ℕ := m + S.xiDeg
  have hrad0 : 0 ≤ radialNorm t := radialNorm_nonneg ht
  let K : ℝ := C * S.xiConst * (1 + radialNorm t) ^ D * (1 + (D : ℝ) / δ) ^ D
  have hK : 0 < K :=
    mul_pos (mul_pos (mul_pos hC hS.2.1) (pow_pos (by linarith) D)) (pow_pos (by positivity) D)
  let s : ℝ := (K / c₀ + 1) / δ
  have hs : 0 < s := div_pos (by positivity) hδ
  have hb1 := hray s hs.le
  have hb2 := hS.2.2.2 (chamberRay t s) (isWeylChamber_chamberRay ht hs.le)
  rw [rhoUnitary_chamberRay, radialNorm_chamberRay] at hb1 hb2
  have hcomb : (c₀ * Real.exp (s * γ)) * Real.exp (-(s * rhoUnitary p q t)) ≤
      (C * S.xiConst * (1 + s * radialNorm t) ^ D) * Real.exp (-(s * rhoUnitary p q t)) := by
    have hp := hb1.trans (mul_le_mul_of_nonneg_left hb2
      (mul_nonneg hC.le (pow_nonneg (by positivity) m)))
    rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc] at hp
    exact hp.trans (le_of_eq (by
      rw [show D = m + S.xiDeg from rfl, pow_add]
      ring))
  have hcancel : c₀ * Real.exp (s * γ) ≤ C * S.xiConst * (1 + s * radialNorm t) ^ D :=
    le_of_mul_le_mul_right hcomb (Real.exp_pos _)
  have hpoly : (1 + s * radialNorm t) ^ D ≤ (1 + radialNorm t) ^ D * (1 + s) ^ D := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) D
  have hmul := mul_le_mul_of_nonneg_right
    (hcancel.trans (mul_le_mul_of_nonneg_left hpoly (mul_nonneg hC.le hS.2.1.le)))
    (Real.exp_pos (-δ * s)).le
  have hl : c₀ * Real.exp (s * γ) * Real.exp (-δ * s) = c₀ * Real.exp (δ * s) := by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    dsimp only [δ]
    ring
  have hr_le : C * S.xiConst * ((1 + radialNorm t) ^ D * (1 + s) ^ D) * Real.exp (-δ * s) ≤ K := by
    calc C * S.xiConst * ((1 + radialNorm t) ^ D * (1 + s) ^ D) * Real.exp (-δ * s)
      _ = C * S.xiConst * (1 + radialNorm t) ^ D * ((1 + s) ^ D * Real.exp (-δ * s)) := by ring
      _ ≤ K := mul_le_mul_of_nonneg_left (poly_mul_exp_neg_le D hδ hs.le)
          (mul_nonneg (mul_nonneg hC.le hS.2.1.le) (pow_nonneg (by linarith) D))
  rw [hl] at hmul
  have hexp_le : Real.exp (δ * s) ≤ K / c₀ := (le_div_iff₀ hc₀).mpr (by linarith)
  have h2s : δ * s = K / c₀ + 1 := mul_div_cancel₀ _ hδ.ne'
  linarith [Real.add_one_le_exp (δ * s)]
/-- Harish-Chandra's weak inequality forces every leading Casselman exponent to be nonpositive. -/
theorem nonposExponents_of_temperedWeak {p q numExp : ℕ} {S : SphericalMajorant p q}
    (hS : IsSphericalMajorant S) {c : MatrixCoeff p q numExp}
    (hc : IsCasselmanAsymptotic c) (hweak : IsTemperedWeak S c.val) : IsNonposExponents c := by
  obtain ⟨C, m, hC, hbound⟩ := hweak
  intro k t ht
  refine nonpos_of_ray_xi_bound hS ht m hc.2.1 hC fun s hs ↦ ?_
  have hray_ch := isWeylChamber_chamberRay ht hs
  have hlow := hc.2.2.2 k (chamberRay t s) hray_ch
  rw [evalWeight_chamberRay] at hlow
  exact hlow.trans (hbound (chamberRay t s) hray_ch)
/-- **Knapp Theorem 8.53 / Casselman--Milicic Theorem 7.1 (Weak Inequality Equivalence)**. -/
theorem knapp_weak_inequality_iff {p q numExp : ℕ} (hnum : 0 < numExp)
    {S : SphericalMajorant p q} (hS : IsSphericalMajorant S) {c : MatrixCoeff p q numExp}
    (hc : IsCasselmanAsymptotic c) : IsTemperedWeak S c.val ↔ IsNonposExponents c :=
  ⟨nonposExponents_of_temperedWeak hS hc, temperedWeak_of_nonposExponents hnum hS hc⟩
/-- **Fundamental-Coweight Temperedness Criterion**. -/
theorem casselman_milicic_tempered_iff {p q numExp : ℕ} (hnum : 0 < numExp)
    {S : SphericalMajorant p q} (hS : IsSphericalMajorant S) {c : MatrixCoeff p q numExp}
    (hc : IsCasselmanAsymptotic c) :
    IsTemperedWeak S c.val ↔ ∀ (k : Fin numExp) (m : Fin (min p q)),
      evalWeight (c.exponents k) (fundCoweight (min p q) m) ≤ 0 :=
  (knapp_weak_inequality_iff hnum hS hc).trans
    ⟨fun h k ↦ (evalWeight_nonpos_iff_coweight (c.exponents k)).mp (h k),
      fun h k ↦ (evalWeight_nonpos_iff_coweight (c.exponents k)).mpr (h k)⟩
/-- **Discrete Series Implies Tempered Weak Inequality (Direct Margin Form)**. -/
theorem temperedWeak_of_discreteMargin {p q : ℕ} {S : SphericalMajorant p q}
    (hS : IsSphericalMajorant S) {f : (Fin (min p q) → ℝ) → ℝ}
    {eps C : ℝ} (heps : 0 < eps) (hC : 0 < C)
    (hbound : ∀ t : Fin (min p q) → ℝ, IsWeylChamber t →
      |f t| ≤ C * Real.exp (-(1 + eps) * rhoUnitary p q t)) : IsTemperedWeak S f := by
  refine ⟨C, 0, hC, fun t ht ↦ ?_⟩
  rw [pow_zero, mul_one]
  have hexp_le : Real.exp (-(1 + eps) * rhoUnitary p q t) ≤ Real.exp (-rhoUnitary p q t) :=
    Real.exp_le_exp.mpr (by nlinarith [rhoUnitary_nonneg ht])
  exact (hbound t ht).trans ((mul_le_mul_of_nonneg_left hexp_le hC.le).trans
    (mul_le_mul_of_nonneg_left (hS.2.2.1 t ht) hC.le))
/-- **Discrete Series Implies Tempered Inclusion** (`IsCartanL2 c → IsTemperedWeak S c.val`). -/
theorem temperedWeak_of_cartanL2 {p q numExp : ℕ} (hnum : 0 < numExp)
    {S : SphericalMajorant p q} (hS : IsSphericalMajorant S) {c : MatrixCoeff p q numExp}
    (hc : IsCasselmanAsymptotic c) (hl2 : IsCartanL2 c) : IsTemperedWeak S c.val := by
  refine temperedWeak_of_nonposExponents hnum hS hc fun k t ht ↦ ?_
  by_cases hzero : t = 0
  · rw [hzero, evalWeight_zero_right]
  · exact (negExponents_of_cartanL2 hc hl2 k t ht hzero).le

/-! ### Part VI: Corank-One Unitary Restriction $U(p, q) \hookrightarrow U(p + 1, q)$ -/

/-- Natural split-Cartan inclusion `Fin (min p q) → ℝ` into `Fin (min (p + 1) q) → ℝ`. -/
def iotaUnitary (p q : ℕ) (t : Fin (min p q) → ℝ) (j : Fin (min (p + 1) q)) : ℝ :=
  if hj : j.1 < min p q then t ⟨j.1, hj⟩ else 0
private theorem continuous_iotaUnitary (p q : ℕ) : Continuous (iotaUnitary p q) := by
  refine continuous_pi fun j ↦ ?_
  by_cases hj : j.1 < min p q
  · simpa only [iotaUnitary, hj, ↓reduceDIte] using continuous_apply (⟨j.1, hj⟩ : Fin (min p q))
  · simpa only [iotaUnitary, hj, ↓reduceDIte] using (continuous_const : Continuous fun _ ↦ (0 : ℝ))
/-- `iotaUnitary p q` maps `IsWeylChamber` of $U(p, q)$ into `IsWeylChamber` of $U(p + 1, q)$. -/
theorem isWeylChamber_iotaUnitary {p q : ℕ} {t : Fin (min p q) → ℝ} (ht : IsWeylChamber t) :
    IsWeylChamber (iotaUnitary p q t) := by
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩
  · dsimp only [iotaUnitary]
    split_ifs with hj
    · exact ht.1 ⟨j.1, hj⟩
    · exact le_rfl
  · dsimp only [iotaUnitary]
    have hij_val : i.1 ≤ j.1 := Fin.le_iff_val_le_val.mp hij
    by_cases hj : j.1 < min p q
    · have hi : i.1 < min p q := lt_of_le_of_lt hij_val hj
      simp only [hj, hi, ↓reduceDIte]
      exact ht.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (Fin.le_iff_val_le_val.mpr hij_val)
    · by_cases hi : i.1 < min p q
      · simp only [hj, hi, ↓reduceDIte]
        exact ht.1 ⟨i.1, hi⟩
      · simp [hj, hi]
private theorem sum_iotaUnitary_mul (p q : ℕ) (g : ℕ → ℝ) (t : Fin (min p q) → ℝ) :
    ∑ j : Fin (min (p + 1) q), g j.1 * iotaUnitary p q t j =
      ∑ j : Fin (min p q), g j.1 * t j := by
  have hle : min p q ≤ min (p + 1) q := min_le_min (Nat.le_succ p) le_rfl
  let emb : Fin (min p q) ↪ Fin (min (p + 1) q) := ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hle⟩,
    fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)⟩
  have hsub : ∑ j : Fin (min (p + 1) q), g j.1 * iotaUnitary p q t j =
      ∑ j ∈ Finset.univ.map emb, g j.1 * iotaUnitary p q t j := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
    have hj_ge : ¬ j.1 < min p q := fun hj_lt ↦ by
      let j0 : Fin (min p q) := ⟨j.1, hj_lt⟩
      have hmem : emb j0 ∈ Finset.univ.map emb := Finset.mem_map_of_mem emb (Finset.mem_univ j0)
      rw [show emb j0 = j from Fin.ext rfl] at hmem
      exact hj_not hmem
    simp [iotaUnitary, hj_ge]
  rw [hsub, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [emb, iotaUnitary]
  split_ifs with h
  · rfl
  · exact absurd j.2 h
/-- `iotaUnitary p q` preserves `radialNorm`. -/
@[scoped simp] theorem radialNorm_iotaUnitary (p q : ℕ) (t : Fin (min p q) → ℝ) :
    radialNorm (iotaUnitary p q t) = radialNorm t := by
  simpa [radialNorm] using sum_iotaUnitary_mul p q (fun _ ↦ (1 : ℝ)) t
/-- **Exact Corank-One Half-Sum Shift Identity**. -/
theorem rhoUnitary_corank_one_sub (p q : ℕ) (t : Fin (min p q) → ℝ) :
    rhoUnitary (p + 1) q (iotaUnitary p q t) - rhoUnitary p q t = ∑ j : Fin (min p q), t j := by
  have h1 : rhoUnitary (p + 1) q (iotaUnitary p q t) =
      ∑ j : Fin (min p q), ((p + 1 + q : ℝ) - 1 - 2 * (j.1 : ℝ)) * t j := by
    simpa [rhoUnitary, Nat.cast_add, Nat.cast_one, add_assoc] using
      sum_iotaUnitary_mul p q (fun k ↦ ((p + 1 + q : ℝ) - 1 - 2 * (k : ℝ))) t
  rw [h1, rhoUnitary, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Cartan-measure exponent balance form of the corank-one half-sum shift. -/
theorem rhoUnitary_corank_one_balance (p q : ℕ) (t : Fin (min p q) → ℝ) :
    rhoUnitary (p + 1) q (iotaUnitary p q t) + rhoUnitary p q t - 2 * rhoUnitary p q t =
      radialNorm t := by
  linarith [rhoUnitary_corank_one_sub p q t, show radialNorm t = ∑ j, t j from rfl]
/-- Strict positivity of the corank-one half-sum shift on nonzero vectors of `IsWeylChamber`. -/
theorem rhoUnitary_corank_one_pos {p q : ℕ} {t : Fin (min p q) → ℝ}
    (ht : IsWeylChamber t) (hne : t ≠ 0) :
    0 < rhoUnitary (p + 1) q (iotaUnitary p q t) - rhoUnitary p q t := by
  rw [rhoUnitary_corank_one_sub, ← radialNorm]
  exact (radialNorm_pos_iff ht).mpr hne
/-- Tempered Bessel / Ichino--Ikeda spherical product majorant. -/
def besselMajorant (p q : ℕ) (S₁ : SphericalMajorant (p + 1) q) (S₂ : SphericalMajorant p q)
    (m : ℕ) (t : Fin (min p q) → ℝ) : ℝ :=
  S₁.xi (iotaUnitary p q t) * S₂.xi t * (1 + radialNorm t) ^ (2 * m) * cartanDensity p q t
/-- Pointwise corank-one exponential-decay majorization on `IsWeylChamber`. -/
theorem besselMajorant_le_exp_neg_sum {p q : ℕ} {S₁ : SphericalMajorant (p + 1) q}
    {S₂ : SphericalMajorant p q} (hS₁ : IsSphericalMajorant S₁) (hS₂ : IsSphericalMajorant S₂)
    (m : ℕ) {t : Fin (min p q) → ℝ} (ht : IsWeylChamber t) :
    besselMajorant p q S₁ S₂ m t ≤
      S₁.xiConst * S₂.xiConst * (1 + radialNorm t) ^ (2 * m + S₁.xiDeg + S₂.xiDeg) *
        Real.exp (-∑ j : Fin (min p q), t j) := by
  have hrad0 : 0 ≤ radialNorm t := radialNorm_nonneg ht
  have hiota : IsWeylChamber (iotaUnitary p q t) := isWeylChamber_iotaUnitary ht
  have h1 : S₁.xi (iotaUnitary p q t) ≤ S₁.xiConst * (1 + radialNorm t) ^ S₁.xiDeg *
      Real.exp (-rhoUnitary (p + 1) q (iotaUnitary p q t)) := by
    simpa [radialNorm_iotaUnitary] using hS₁.2.2.2 (iotaUnitary p q t) hiota
  have hxi2_nonneg : 0 ≤ S₂.xi t := (Real.exp_pos _).le.trans (hS₂.2.2.1 t ht)
  have hprod_xi := mul_le_mul h1 (hS₂.2.2.2 t ht) hxi2_nonneg
    (mul_nonneg (mul_nonneg hS₁.2.1.le (pow_nonneg (by linarith) _)) (Real.exp_pos _).le)
  dsimp only [besselMajorant, cartanDensity]
  calc S₁.xi (iotaUnitary p q t) * S₂.xi t * (1 + radialNorm t) ^ (2 * m) *
        Real.exp (2 * rhoUnitary p q t)
    _ ≤ (S₁.xiConst * (1 + radialNorm t) ^ S₁.xiDeg *
          Real.exp (-rhoUnitary (p + 1) q (iotaUnitary p q t))) *
        (S₂.xiConst * (1 + radialNorm t) ^ S₂.xiDeg * Real.exp (-rhoUnitary p q t)) *
        (1 + radialNorm t) ^ (2 * m) * Real.exp (2 * rhoUnitary p q t) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hprod_xi (pow_nonneg (by linarith) _)) (Real.exp_pos _).le
    _ = S₁.xiConst * S₂.xiConst * (1 + radialNorm t) ^ (2 * m + S₁.xiDeg + S₂.xiDeg) *
          (Real.exp (-rhoUnitary (p + 1) q (iotaUnitary p q t)) *
            Real.exp (-rhoUnitary p q t) * Real.exp (2 * rhoUnitary p q t)) := by
        rw [pow_add, pow_add]
        ring
    _ = S₁.xiConst * S₂.xiConst * (1 + radialNorm t) ^ (2 * m + S₁.xiDeg + S₂.xiDeg) *
          Real.exp (-∑ j : Fin (min p q), t j) := by
        rw [← Real.exp_add, ← Real.exp_add, show -rhoUnitary (p + 1) q (iotaUnitary p q t) +
          -rhoUnitary p q t + 2 * rhoUnitary p q t = -∑ j, t j by
          linarith [rhoUnitary_corank_one_sub p q t]]
/-- Corank-one unitary restriction pair for $U(p, q) \hookrightarrow U(p + 1, q)$. -/
structure CorankOneRestriction (p q : ℕ) where
  /-- Spherical majorant on the ambient group $U(p + 1, q)$. -/
  ambientXi : SphericalMajorant (p + 1) q
  /-- Spherical majorant on the corank-one subgroup $U(p, q)$. -/
  subXi : SphericalMajorant p q
  /-- Matrix coefficient $c_1$ on $U(p + 1, q)$. -/
  ambientCoeff : (Fin (min (p + 1) q) → ℝ) → ℝ
  /-- Matrix coefficient $c_2$ on $U(p, q)$. -/
  subCoeff : (Fin (min p q) → ℝ) → ℝ
/-- Extensionality of `CorankOneRestriction`. -/
@[scoped ext] theorem CorankOneRestriction.ext {p q : ℕ} {R₁ R₂ : CorankOneRestriction p q}
    (hax : R₁.ambientXi = R₂.ambientXi) (hsx : R₁.subXi = R₂.subXi)
    (hac : R₁.ambientCoeff = R₂.ambientCoeff) (hsc : R₁.subCoeff = R₂.subCoeff) : R₁ = R₂ := by
  cases R₁
  cases R₂
  congr
/-- Predicate asserting that `f` is continuous and satisfies `IsTemperedWeak S f`. -/
def IsContinuousTempered {p q : ℕ} (S : SphericalMajorant p q)
    (f : (Fin (min p q) → ℝ) → ℝ) : Prop := Continuous f ∧ IsTemperedWeak S f
/-- Unfolding of `IsContinuousTempered`. -/
@[scoped simp] theorem isContinuousTempered_iff {p q : ℕ} (S : SphericalMajorant p q)
    (f : (Fin (min p q) → ℝ) → ℝ) :
    IsContinuousTempered S f ↔ Continuous f ∧ IsTemperedWeak S f := Iff.rfl
/-- Temperedness predicate for a corank-one restriction pair. -/
def IsTemperedPair {p q : ℕ} (R : CorankOneRestriction p q) : Prop :=
  IsSphericalMajorant R.ambientXi ∧ IsSphericalMajorant R.subXi ∧
    IsContinuousTempered R.ambientXi R.ambientCoeff ∧ IsContinuousTempered R.subXi R.subCoeff
/-- Unfolding of `IsTemperedPair`. -/
@[scoped simp] theorem isTemperedPair_iff {p q : ℕ} (R : CorankOneRestriction p q) :
    IsTemperedPair R ↔ IsSphericalMajorant R.ambientXi ∧ IsSphericalMajorant R.subXi ∧
      IsContinuousTempered R.ambientXi R.ambientCoeff ∧
      IsContinuousTempered R.subXi R.subCoeff := Iff.rfl
/-- Tempered Bessel / Ichino--Ikeda matrix-coefficient integrand along $\mathfrak{a}_{U(p, q)}$. -/
def besselIntegrand (p q : ℕ) (R : CorankOneRestriction p q)
    (J : (Fin (min p q) → ℝ) → ℝ) (m : ℕ) (t : Fin (min p q) → ℝ) : ℝ :=
  R.ambientCoeff (iotaUnitary p q t) * R.subCoeff t * (1 + radialNorm t) ^ (2 * m) * J t
/-- **Absolute Convergence of the Tempered Bessel / Ichino--Ikeda Integral** on `[0, ∞)`. -/
theorem integrableOn_besselIntegrand_ray {p q : ℕ} {R : CorankOneRestriction p q}
    (hR : IsTemperedPair R) {J : (Fin (min p q) → ℝ) → ℝ} (hJ_cont : Continuous J)
    (hJ_nonneg : ∀ t : Fin (min p q) → ℝ, IsWeylChamber t → 0 ≤ J t)
    (hJ_le : ∀ t : Fin (min p q) → ℝ, IsWeylChamber t → J t ≤ cartanDensity p q t)
    (m : ℕ) {v : Fin (min p q) → ℝ} (hv : IsWeylChamber v) (hv_ne : v ≠ 0) :
    IntegrableOn (fun s : ℝ ↦ besselIntegrand p q R J m (chamberRay v s)) (Ici (0 : ℝ)) := by
  have hrad_pos : 0 < radialNorm v := (radialNorm_pos_iff hv).mpr hv_ne
  obtain ⟨C₁, m₁, hC₁, hb₁⟩ := hR.2.2.1.2
  obtain ⟨C₂, m₂, hC₂, hb₂⟩ := hR.2.2.2.2
  let M : ℕ := m + m₁ + m₂
  let N : ℕ := 2 * M + R.ambientXi.xiDeg + R.subXi.xiDeg
  let K : ℝ := (C₁ * C₂) * (R.ambientXi.xiConst * R.subXi.xiConst * (1 + radialNorm v) ^ N)
  have hdom := (integrableOn_poly_exp_Ici N hrad_pos).const_mul K
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ besselIntegrand p q R J m (chamberRay v s))
      (volume.restrict (Ici (0 : ℝ))) :=
    ((((hR.2.2.1.1.comp ((continuous_iotaUnitary p q).comp (continuous_chamberRay v))).mul
      (hR.2.2.2.1.comp (continuous_chamberRay v))).mul (((continuous_const :
      Continuous fun _ : ℝ ↦ (1 : ℝ)).add ((continuous_radialNorm (min p q)).comp
      (continuous_chamberRay v))).pow (2 * m))).mul
      (hJ_cont.comp (continuous_chamberRay v))).aestronglyMeasurable
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs
  let t : Fin (min p q) → ℝ := chamberRay v s
  have hs0 : 0 ≤ s := mem_Ici.mp hs
  have ht : IsWeylChamber t := isWeylChamber_chamberRay hv hs0
  have hiota : IsWeylChamber (iotaUnitary p q t) := isWeylChamber_iotaUnitary ht
  have h1rad : 0 ≤ 1 + radialNorm t := add_nonneg zero_le_one (radialNorm_nonneg ht)
  have h1pos : 1 ≤ 1 + radialNorm t := le_add_of_nonneg_right (radialNorm_nonneg ht)
  have hc1_le : |R.ambientCoeff (iotaUnitary p q t)| ≤
      C₁ * (1 + radialNorm t) ^ m₁ * R.ambientXi.xi (iotaUnitary p q t) := by
    simpa [radialNorm_iotaUnitary] using hb₁ (iotaUnitary p q t) hiota
  have hc2_le : |R.subCoeff t| ≤ C₂ * (1 + radialNorm t) ^ m₂ * R.subXi.xi t := hb₂ t ht
  have hxi1_pos : 0 ≤ R.ambientXi.xi (iotaUnitary p q t) :=
    (Real.exp_pos _).le.trans (hR.1.2.2.1 _ hiota)
  have hxi2_pos : 0 ≤ R.subXi.xi t := (Real.exp_pos _).le.trans (hR.2.1.2.2.1 t ht)
  have hJ0 : 0 ≤ J t := hJ_nonneg t ht
  have hcd0 : 0 ≤ cartanDensity p q t := (cartanDensity_pos p q t).le
  have hprod_abs : |R.ambientCoeff (iotaUnitary p q t)| * |R.subCoeff t| ≤
      C₁ * C₂ * (1 + radialNorm t) ^ (m₁ + m₂) *
        (R.ambientXi.xi (iotaUnitary p q t) * R.subXi.xi t) := by
    calc |R.ambientCoeff (iotaUnitary p q t)| * |R.subCoeff t|
      _ ≤ (C₁ * (1 + radialNorm t) ^ m₁ * R.ambientXi.xi (iotaUnitary p q t)) *
            (C₂ * (1 + radialNorm t) ^ m₂ * R.subXi.xi t) :=
          mul_le_mul hc1_le hc2_le (abs_nonneg _) (by positivity)
      _ = C₁ * C₂ * (1 + radialNorm t) ^ (m₁ + m₂) *
            (R.ambientXi.xi (iotaUnitary p q t) * R.subXi.xi t) := by
          rw [pow_add]
          ring
  have hpow_le : (1 + radialNorm t) ^ (2 * m + (m₁ + m₂)) ≤ (1 + radialNorm t) ^ (2 * M) :=
    pow_le_pow_right₀ h1pos (by omega : 2 * m + (m₁ + m₂) ≤ 2 * (m + m₁ + m₂))
  have hbm_le : |besselIntegrand p q R J m t| ≤
      (C₁ * C₂) * besselMajorant p q R.ambientXi R.subXi M t := by
    dsimp only [besselIntegrand, besselMajorant]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg h1rad (2 * m)), abs_of_nonneg hJ0]
    calc |R.ambientCoeff (iotaUnitary p q t)| * |R.subCoeff t| * (1 + radialNorm t) ^ (2 * m) * J t
      _ ≤ (C₁ * C₂ * (1 + radialNorm t) ^ (m₁ + m₂) *
            (R.ambientXi.xi (iotaUnitary p q t) * R.subXi.xi t)) *
            (1 + radialNorm t) ^ (2 * m) * cartanDensity p q t :=
          mul_le_mul (mul_le_mul_of_nonneg_right hprod_abs (pow_nonneg h1rad (2 * m)))
            (hJ_le t ht) hJ0 (by positivity)
      _ = C₁ * C₂ * (R.ambientXi.xi (iotaUnitary p q t) * R.subXi.xi t * cartanDensity p q t) *
            (1 + radialNorm t) ^ (2 * m + (m₁ + m₂)) := by
          rw [pow_add]
          ring
      _ ≤ C₁ * C₂ * (R.ambientXi.xi (iotaUnitary p q t) * R.subXi.xi t * cartanDensity p q t) *
            (1 + radialNorm t) ^ (2 * M) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (C₁ * C₂) * (R.ambientXi.xi (iotaUnitary p q t) * R.subXi.xi t *
            (1 + radialNorm t) ^ (2 * M) * cartanDensity p q t) := by ring
  have hpt := besselMajorant_le_exp_neg_sum hR.1 hR.2.1 M ht
  rw [← radialNorm, radialNorm_chamberRay] at hpt
  have hpoly : (1 + s * radialNorm v) ^ N ≤ (1 + radialNorm v) ^ N * (1 + s) ^ N := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) N
  have hmaj2 := (hpt.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpoly (mul_nonneg hR.1.2.1.le hR.2.1.2.1.le)) (Real.exp_pos _).le))
  rw [Real.norm_eq_abs]
  refine (hbm_le.trans (mul_le_mul_of_nonneg_left hmaj2 (by positivity))).trans (le_of_eq ?_)
  dsimp only [K]
  rw [show -(s * radialNorm v) = -radialNorm v * s by ring]
  ring
/-- Specialization of `integrableOn_besselIntegrand_ray` to `J = cartanDensity p q`. -/
theorem integrableOn_besselIntegrand_cartan {p q : ℕ} {R : CorankOneRestriction p q}
    (hR : IsTemperedPair R) (m : ℕ) {v : Fin (min p q) → ℝ}
    (hv : IsWeylChamber v) (hv_ne : v ≠ 0) :
    IntegrableOn (fun s : ℝ ↦ besselIntegrand p q R (cartanDensity p q) m (chamberRay v s))
      (Ici (0 : ℝ)) :=
  integrableOn_besselIntegrand_ray hR (continuous_cartanDensity p q)
    (fun t _ ↦ (cartanDensity_pos p q t).le) (fun _ _ ↦ le_rfl) m hv hv_ne
/-- **Absolute Convergence of the Corank-One Spherical Majorant** on `Set.Ici (0 : ℝ)`. -/
theorem integrableOn_besselMajorant_ray {p q : ℕ} {S₁ : SphericalMajorant (p + 1) q}
    {S₂ : SphericalMajorant p q} (hS₁ : IsSphericalMajorant S₁) (hS₂ : IsSphericalMajorant S₂)
    (m : ℕ) {v : Fin (min p q) → ℝ} (hv : IsWeylChamber v) (hv_ne : v ≠ 0) :
    IntegrableOn (fun s : ℝ ↦ besselMajorant p q S₁ S₂ m (chamberRay v s)) (Ici (0 : ℝ)) := by
  have hc1 : IsContinuousTempered S₁ S₁.xi := ⟨hS₁.1, 1, 0, zero_lt_one, fun t ht ↦ by
    rw [abs_of_nonneg ((Real.exp_pos _).le.trans (hS₁.2.2.1 t ht)), pow_zero, mul_one, one_mul]⟩
  have hc2 : IsContinuousTempered S₂ S₂.xi := ⟨hS₂.1, 1, 0, zero_lt_one, fun t ht ↦ by
    rw [abs_of_nonneg ((Real.exp_pos _).le.trans (hS₂.2.2.1 t ht)), pow_zero, mul_one, one_mul]⟩
  exact integrableOn_besselIntegrand_cartan (R := ⟨S₁, S₂, S₁.xi, S₂.xi⟩)
    ⟨hS₁, hS₂, hc1, hc2⟩ m hv hv_ne

/-! ### Part VII: Ground Realizations at Split Ranks $2$ and $3$ -/

/-- Strictly decreasing positive Weyl chamber vector $(2, 1)$ at split rank $r = 2$. -/
def chamberVec2 : Fin 2 → ℝ := fun j ↦ 2 - (j.1 : ℝ)
/-- Strictly decreasing positive Weyl chamber vector $(3, 2, 1)$ at split rank $r = 3$. -/
def chamberVec3 : Fin 3 → ℝ := fun j ↦ 3 - (j.1 : ℝ)
/-- Verification that `chamberVec2` lies in `IsWeylChamber` with `radialNorm chamberVec2 = 3`. -/
theorem chamberVec2_chamber : IsWeylChamber chamberVec2 ∧ chamberVec2 ≠ 0 ∧
    radialNorm chamberVec2 = 3 := by
  refine ⟨⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩,
    fun h0 ↦ absurd (congrFun h0 0) (by norm_num [chamberVec2]),
    by norm_num [radialNorm, Fin.sum_univ_two, chamberVec2]⟩
  · linarith [show (j.1 : ℝ) ≤ 1 by exact_mod_cast Nat.le_of_lt_succ j.2,
      show chamberVec2 j = 2 - (j.1 : ℝ) from rfl]
  · linarith [show (i.1 : ℝ) ≤ (j.1 : ℝ) by exact_mod_cast Fin.le_iff_val_le_val.mp hij,
      show chamberVec2 i = 2 - (i.1 : ℝ) from rfl, show chamberVec2 j = 2 - (j.1 : ℝ) from rfl]
/-- Verification that `chamberVec3` lies in `IsWeylChamber` with `radialNorm chamberVec3 = 6`. -/
theorem chamberVec3_chamber : IsWeylChamber chamberVec3 ∧ chamberVec3 ≠ 0 ∧
    radialNorm chamberVec3 = 6 := by
  refine ⟨⟨fun j ↦ ?_, fun i j hij ↦ ?_⟩,
    fun h0 ↦ absurd (congrFun h0 0) (by norm_num [chamberVec3]),
    by norm_num [radialNorm, Fin.sum_univ_three, chamberVec3]⟩
  · linarith [show (j.1 : ℝ) ≤ 2 by exact_mod_cast Nat.le_of_lt_succ j.2,
      show chamberVec3 j = 3 - (j.1 : ℝ) from rfl]
  · linarith [show (i.1 : ℝ) ≤ (j.1 : ℝ) by exact_mod_cast Fin.le_iff_val_le_val.mp hij,
      show chamberVec3 i = 3 - (i.1 : ℝ) from rfl, show chamberVec3 j = 3 - (j.1 : ℝ) from rfl]
private def discreteFamily (p q numExp deg : ℕ) (c₀ : ℝ) (shift : ℕ) : MatrixCoeff p q numExp :=
  ⟨fun t ↦ c₀ * (1 + |radialNorm t|) ^ deg * ∑ k : Fin numExp,
      Real.exp (evalWeight (fun j ↦ -(((k.1 + shift : ℕ) : ℝ) * (j.1 + 1 : ℝ))) t -
        rhoUnitary p q t),
   fun k j ↦ -(((k.1 + shift : ℕ) : ℝ) * (j.1 + 1 : ℝ)), deg, c₀, c₀⟩
private theorem isCasselman_family (p q numExp deg shift : ℕ) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    IsCasselmanAsymptotic (discreteFamily p q numExp deg c₀ shift) := by
  refine ⟨?_, hc₀, fun t ht ↦ ?_, fun k t _ ↦ ?_⟩
  · dsimp only [discreteFamily]
    have hterm : ∀ k : Fin numExp, Continuous fun t : Fin (min p q) → ℝ ↦
        Real.exp (evalWeight (fun j ↦ -(((k.1 + shift : ℕ) : ℝ) * (j.1 + 1 : ℝ))) t -
          rhoUnitary p q t) := fun _ ↦
      Real.continuous_exp.comp ((continuous_evalWeight _).sub (continuous_rhoUnitary p q))
    exact (continuous_const.mul
      ((continuous_const.add (continuous_radialNorm (min p q)).abs).pow deg)).mul (by fun_prop)
  · dsimp only [discreteFamily]
    have hs0 : 0 ≤ ∑ k : Fin numExp,
        Real.exp (evalWeight (fun j ↦ -(((k.1 + shift : ℕ) : ℝ) * (j.1 + 1 : ℝ))) t -
          rhoUnitary p q t) := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hc₀.le (pow_nonneg (by positivity) deg)) hs0),
      abs_of_nonneg (radialNorm_nonneg ht)]
  · dsimp only [discreteFamily]
    let term : Fin numExp → ℝ := fun i ↦
      Real.exp (evalWeight (fun j ↦ -(((i.1 + shift : ℕ) : ℝ) * (j.1 + 1 : ℝ))) t -
        rhoUnitary p q t)
    have hs0 : 0 ≤ ∑ i : Fin numExp, term i := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hc₀.le (pow_nonneg (by positivity) deg)) hs0),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [one_mul] using mul_le_mul
        (one_le_pow₀ (by linarith [abs_nonneg (radialNorm t)]))
        (Finset.single_le_sum (f := term) (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ k))
        (Real.exp_pos _).le (pow_nonneg (by positivity) deg)) hc₀.le
private theorem isCasselman_discreteFamily {p q numExp deg shift : ℕ} {c₀ : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hnum : 0 < numExp) (hc₀ : 0 < c₀) (hshift : 1 ≤ shift) :
    IsCasselmanAsymptotic (discreteFamily p q numExp deg c₀ shift) ∧
      IsCartanL2 (discreteFamily p q numExp deg c₀ shift) ∧
      IsNegExponents (discreteFamily p q numExp deg c₀ shift) ∧
      IsDiscreteMargin (discreteFamily p q numExp deg c₀ shift) := by
  have hc := isCasselman_family p q numExp deg shift hc₀
  have hl2 : IsCartanL2 (discreteFamily p q numExp deg c₀ shift) := by
    refine (discrete_coweight_l2_iff hp hq hnum hc).mpr fun k m ↦ ?_
    dsimp only [discreteFamily, evalWeight, fundCoweight]
    have hr : 0 < min p q := lt_min hp hq
    have hle0 : (⟨0, hr⟩ : Fin (min p q)) ≤ m := Fin.le_iff_val_le_val.mpr (Nat.zero_le m.1)
    have hnonpos : ∀ j : Fin (min p q), j ≠ ⟨0, hr⟩ →
        -(((k.1 + shift : ℕ) : ℝ) * (j.1 + 1 : ℝ)) * (if j ≤ m then 1 else 0) ≤ 0 := fun j _ ↦ by
      split_ifs
      · rw [mul_one]
        exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (by positivity))
      · simp
    have hlt0 : -(((k.1 + shift : ℕ) : ℝ) * (((⟨0, hr⟩ : Fin (min p q)).1 : ℝ) + 1)) *
        (if (⟨0, hr⟩ : Fin (min p q)) ≤ m then (1 : ℝ) else 0) < 0 := by
      simp only [hle0, ↓reduceIte, mul_one, Nat.cast_zero, zero_add]
      linarith [Nat.cast_pos (α := ℝ).mpr (Nat.add_pos_right k.1 hshift)]
    have herase := Finset.sum_nonpos (s := Finset.univ.erase ⟨0, hr⟩)
      fun j hj ↦ hnonpos j (Finset.ne_of_mem_erase hj)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hr⟩)]
    linarith
  have hneg := negExponents_of_cartanL2 hc hl2
  exact ⟨hc, hl2, hneg, discreteMargin_of_negExponents hp hq hnum hc hneg⟩
/-- Ground realization of a discrete-series `MatrixCoeff` at split rank $r = 2$ on $U(2, 2)$. -/
def discreteCoeff22 : MatrixCoeff 2 2 2 :=
  ⟨fun t ↦ 2 * (1 + |radialNorm t|) ^ 1 * ∑ k : Fin 2,
      Real.exp (evalWeight (fun j ↦ -(((k.1 + 1 : ℕ) : ℝ) * (j.1 + 1 : ℝ))) t - rhoUnitary 2 2 t),
   fun k j ↦ -(((k.1 + 1 : ℕ) : ℝ) * (j.1 + 1 : ℝ)), 1, 2, 2⟩
/-- Closed specification exercising every structure field of `discreteCoeff22`. -/
theorem discreteCoeff22_fields :
    discreteCoeff22.val 0 = 4 ∧ discreteCoeff22.exponents 1 ⟨1, by decide⟩ = -4 ∧
      discreteCoeff22.polyDeg = 1 ∧
      discreteCoeff22.lowerConst + discreteCoeff22.upperConst = 4 := by
  refine ⟨?_, ?_, rfl, by norm_num [discreteCoeff22]⟩
  · simp [discreteCoeff22, Fin.sum_univ_two]
    norm_num
  · simp [discreteCoeff22]
    norm_num
/-- `discreteCoeff22` satisfies `IsCasselmanAsymptotic`, `IsCartanL2`, and `IsDiscreteMargin`. -/
theorem discreteCoeff22_l2 :
    IsCasselmanAsymptotic discreteCoeff22 ∧ IsCartanL2 discreteCoeff22 ∧
      IsNegExponents discreteCoeff22 ∧ IsDiscreteMargin discreteCoeff22 :=
  isCasselman_discreteFamily (by decide) (by decide) (by decide) zero_lt_two (by decide)
/-- Ground realization of a discrete-series `MatrixCoeff` at split rank $r = 3$ on $U(3, 3)$. -/
def discreteCoeff33 : MatrixCoeff 3 3 3 :=
  ⟨fun t ↦ 3 * (1 + |radialNorm t|) ^ 2 * ∑ k : Fin 3,
      Real.exp (evalWeight (fun j ↦ -(((k.1 + 2 : ℕ) : ℝ) * (j.1 + 1 : ℝ))) t - rhoUnitary 3 3 t),
   fun k j ↦ -(((k.1 + 2 : ℕ) : ℝ) * (j.1 + 1 : ℝ)), 2, 3, 3⟩
/-- Closed specification exercising every structure field of `discreteCoeff33`. -/
theorem discreteCoeff33_fields :
    discreteCoeff33.val 0 = 9 ∧ discreteCoeff33.exponents 2 ⟨2, by decide⟩ = -12 ∧
      discreteCoeff33.polyDeg = 2 ∧
      discreteCoeff33.lowerConst + discreteCoeff33.upperConst = 6 := by
  refine ⟨?_, ?_, rfl, by norm_num [discreteCoeff33]⟩
  · simp [discreteCoeff33, Fin.sum_univ_three]
    norm_num
  · simp [discreteCoeff33]
    norm_num
/-- `discreteCoeff33` satisfies `IsCasselmanAsymptotic`, `IsCartanL2`, and `IsDiscreteMargin`. -/
theorem discreteCoeff33_l2 :
    IsCasselmanAsymptotic discreteCoeff33 ∧ IsCartanL2 discreteCoeff33 ∧
      IsNegExponents discreteCoeff33 ∧ IsDiscreteMargin discreteCoeff33 :=
  isCasselman_discreteFamily (by decide) (by decide) (by decide) (by norm_num) (by decide)
/-- Ground realization of `SphericalMajorant` on $U(2, 2)$ ($r = 2$) with anisotropic weights. -/
def sphericalXi22 : SphericalMajorant 2 2 :=
  ⟨fun t ↦ (1 + ∑ j : Fin (min 2 2), ((j.1 + 1 : ℝ)) * |t j|) ^ 2 * Real.exp (-rhoUnitary 2 2 t),
   2, 4⟩
/-- Ground realization of `SphericalMajorant` on $U(3, 3)$ ($r = 3$) with anisotropic weights. -/
def sphericalXi33 : SphericalMajorant 3 3 :=
  ⟨fun t ↦ (1 + ∑ j : Fin (min 3 3), ((j.1 + 1 : ℝ)) * |t j|) ^ 3 * Real.exp (-rhoUnitary 3 3 t),
   3, 27⟩
private def weightedXi (p q d : ℕ) : SphericalMajorant p q :=
  ⟨fun t ↦ (1 + ∑ j : Fin (min p q), ((j.1 + 1 : ℝ)) * |t j|) ^ d * Real.exp (-rhoUnitary p q t),
   d, ((max 1 (min p q) : ℕ) : ℝ) ^ d⟩
private theorem isSphericalMajorant_weighted (p q d : ℕ) :
    IsSphericalMajorant (weightedXi p q d) := by
  refine ⟨?_, pow_pos (by positivity) d, fun t _ ↦ ?_, fun t ht ↦ ?_⟩
  · dsimp only [weightedXi]
    have hsum_cont : Continuous fun t : Fin (min p q) → ℝ ↦
        ∑ j : Fin (min p q), ((j.1 + 1 : ℝ)) * |t j| := by fun_prop
    exact ((continuous_const.add hsum_cont).pow d).mul
      (Real.continuous_exp.comp (continuous_rhoUnitary p q).neg)
  · dsimp only [weightedXi]
    have hs0 : 0 ≤ ∑ j : Fin (min p q), ((j.1 + 1 : ℝ)) * |t j| :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (abs_nonneg _)
    nlinarith [one_le_pow₀ (by linarith : 1 ≤ 1 + ∑ j : Fin (min p q), ((j.1 + 1 : ℝ)) * |t j|)
      (n := d), (Real.exp_pos (-rhoUnitary p q t)).le]
  · dsimp only [weightedXi]
    have hsum_le : 1 + ∑ j : Fin (min p q), ((j.1 + 1 : ℝ)) * |t j| ≤
        ((max 1 (min p q) : ℕ) : ℝ) * (1 + radialNorm t) := by
      have h1 : ∑ j : Fin (min p q), ((j.1 + 1 : ℝ)) * |t j| ≤
          ((max 1 (min p q) : ℕ) : ℝ) * radialNorm t := by
        rw [radialNorm, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_of_nonneg (ht.1 j)]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast le_trans j.2 (Nat.le_max_right 1 (min p q))) (ht.1 j)
      have hc1 : (1 : ℝ) ≤ ((max 1 (min p q) : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_max_left 1 (min p q)
      nlinarith [radialNorm_nonneg ht]
    have hsum_pos : 0 ≤ 1 + ∑ j : Fin (min p q), ((j.1 + 1 : ℝ)) * |t j| := by
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
        mul_nonneg (by positivity : (0 : ℝ) ≤ (j.1 + 1 : ℝ)) (abs_nonneg (t j))]
    have hpow := pow_le_pow_left₀ hsum_pos hsum_le d
    rw [mul_pow] at hpow
    exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
/-- Closed field and `IsSphericalMajorant` verification for `sphericalXi22`. -/
theorem sphericalXi22_spec :
    IsSphericalMajorant sphericalXi22 ∧ sphericalXi22.xi chamberVec2 = 25 * Real.exp (-7) ∧
      sphericalXi22.xiDeg = 2 ∧ sphericalXi22.xiConst = 4 := by
  have h : IsSphericalMajorant sphericalXi22 := by
    convert isSphericalMajorant_weighted 2 2 2 using 1
    exact SphericalMajorant.ext rfl rfl (by norm_num [sphericalXi22, weightedXi])
  refine ⟨h, ?_, rfl, rfl⟩
  change (1 + ∑ j : Fin 2, ((j.1 + 1 : ℝ)) * |chamberVec2 j|) ^ 2 *
    Real.exp (-∑ j : Fin 2, ((2 + 2 : ℝ) - 1 - 2 * (j.1 : ℝ)) * chamberVec2 j) = 25 * Real.exp (-7)
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  norm_num [chamberVec2]
/-- Closed field and `IsSphericalMajorant` verification for `sphericalXi33`. -/
theorem sphericalXi33_spec :
    IsSphericalMajorant sphericalXi33 ∧ sphericalXi33.xi chamberVec3 = 1331 * Real.exp (-22) ∧
      sphericalXi33.xiDeg = 3 ∧ sphericalXi33.xiConst = 27 := by
  have h : IsSphericalMajorant sphericalXi33 := by
    convert isSphericalMajorant_weighted 3 3 3 using 1
    exact SphericalMajorant.ext rfl rfl (by norm_num [sphericalXi33, weightedXi])
  refine ⟨h, ?_, rfl, rfl⟩
  change (1 + ∑ j : Fin 3, ((j.1 + 1 : ℝ)) * |chamberVec3 j|) ^ 3 *
    Real.exp (-∑ j : Fin 3, ((3 + 3 : ℝ) - 1 - 2 * (j.1 : ℝ)) * chamberVec3 j) =
    1331 * Real.exp (-22)
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num [chamberVec3]
private theorem isContinuousTempered_smul_xi {p q : ℕ} {A B : SphericalMajorant p q}
    (hA : IsSphericalMajorant A) (hB : IsSphericalMajorant B) {c : ℝ} (hc : 0 < c) :
    IsContinuousTempered A (fun t ↦ c * B.xi t) := by
  refine ⟨continuous_const.mul hB.1, (isTemperedWeak_congr_majorant hB hA _).mp ⟨c, 0, hc, ?_⟩⟩
  intro t ht
  rw [abs_of_nonneg (mul_nonneg hc.le ((Real.exp_pos _).le.trans (hB.2.2.1 t ht))), pow_zero,
    mul_one]
/-- Ground realization of `CorankOneRestriction` at rank $r = 2$ ($U(2,2) \to U(3,2)$). -/
def corankPair22 : CorankOneRestriction 2 2 :=
  ⟨canonicalXi 3 2, sphericalXi22,
   fun t ↦ 2 * ((1 + ∑ j : Fin (min 3 2), ((j.1 + 1 : ℝ)) * |t j|) ^ 1 *
     Real.exp (-rhoUnitary 3 2 t)), discreteCoeff22.val⟩
/-- Closed specification exercising every structure field of `corankPair22`. -/
theorem corankPair22_fields :
    corankPair22.ambientXi.xiDeg = 2 ∧ corankPair22.subXi.xiDeg = 2 ∧
      corankPair22.ambientCoeff 0 = 2 ∧ corankPair22.subCoeff 0 = 4 := by
  refine ⟨rfl, rfl, ?_, discreteCoeff22_fields.1⟩
  simp [corankPair22]
/-- `corankPair22` satisfies `IsTemperedPair` and Ichino--Ikeda ray integrability on `[0, ∞)`. -/
theorem corankPair22_integrable :
    IsTemperedPair corankPair22 ∧ ∀ m : ℕ, IntegrableOn
      (fun s : ℝ ↦ besselIntegrand 2 2 corankPair22 (cartanDensity 2 2) m
        (chamberRay chamberVec2 s)) (Ici (0 : ℝ)) := by
  have hpair : IsTemperedPair corankPair22 :=
    ⟨isSphericalMajorant_canonicalXi 3 2, sphericalXi22_spec.1,
      isContinuousTempered_smul_xi (isSphericalMajorant_canonicalXi 3 2)
        (isSphericalMajorant_weighted 3 2 1) zero_lt_two,
      ⟨discreteCoeff22_l2.1.1, temperedWeak_of_cartanL2 (by decide) sphericalXi22_spec.1
        discreteCoeff22_l2.1 discreteCoeff22_l2.2.1⟩⟩
  exact ⟨hpair, fun m ↦ integrableOn_besselIntegrand_cartan hpair m
    chamberVec2_chamber.1 chamberVec2_chamber.2.1⟩
/-- Ground realization of `CorankOneRestriction` at rank $r = 3$ ($U(3,3) \to U(4,3)$). -/
def corankPair33 : CorankOneRestriction 3 3 :=
  ⟨canonicalXi 4 3, sphericalXi33,
   fun t ↦ 3 * ((1 + ∑ j : Fin (min 4 3), ((j.1 + 1 : ℝ)) * |t j|) ^ 2 *
     Real.exp (-rhoUnitary 4 3 t)), discreteCoeff33.val⟩
/-- Closed specification exercising every structure field of `corankPair33`. -/
theorem corankPair33_fields :
    corankPair33.ambientXi.xiDeg = 3 ∧ corankPair33.subXi.xiDeg = 3 ∧
      corankPair33.ambientCoeff 0 = 3 ∧ corankPair33.subCoeff 0 = 9 := by
  refine ⟨rfl, rfl, ?_, discreteCoeff33_fields.1⟩
  simp [corankPair33]
/-- `corankPair33` satisfies `IsTemperedPair` and Ichino--Ikeda ray integrability on `[0, ∞)`. -/
theorem corankPair33_integrable :
    IsTemperedPair corankPair33 ∧ ∀ m : ℕ, IntegrableOn
      (fun s : ℝ ↦ besselIntegrand 3 3 corankPair33 (cartanDensity 3 3) m
        (chamberRay chamberVec3 s)) (Ici (0 : ℝ)) := by
  have hpair : IsTemperedPair corankPair33 :=
    ⟨isSphericalMajorant_canonicalXi 4 3, sphericalXi33_spec.1,
      isContinuousTempered_smul_xi (isSphericalMajorant_canonicalXi 4 3)
        (isSphericalMajorant_weighted 4 3 2) (by norm_num),
      ⟨discreteCoeff33_l2.1.1, temperedWeak_of_cartanL2 (by decide) sphericalXi33_spec.1
        discreteCoeff33_l2.1 discreteCoeff33_l2.2.1⟩⟩
  exact ⟨hpair, fun m ↦ integrableOn_besselIntegrand_cartan hpair m
    chamberVec3_chamber.1 chamberVec3_chamber.2.1⟩

/-! ### Part VIII: Sharpness at $\varepsilon = 0$, Non-Tempered $\alpha \ge 1/2$, and Equal Rank -/

/-- Explicit `IsTemperedPair` witness for the rank-$2$ corank-one pair `corankPair22`. -/
theorem corankPair22_tempered : IsTemperedPair corankPair22 := corankPair22_integrable.1
/-- Explicit `IsTemperedPair` witness for the rank-$3$ corank-one pair `corankPair33`. -/
theorem corankPair33_tempered : IsTemperedPair corankPair33 := corankPair33_integrable.1

/-- Unitary principal-series boundary decay $\exp(-\rho_{U(p, q)}(t))$ ($\varepsilon = 0$). -/
def principalDecay (p q : ℕ) (t : Fin (min p q) → ℝ) : ℝ := Real.exp (-rhoUnitary p q t)
/-- **Sharpness (a, Part 1)**: `principalDecay p q` is tempered yet fails ray $L^2$ decay. -/
theorem principalDecay_sharp {p q : ℕ} {S : SphericalMajorant p q}
    (hS : IsSphericalMajorant S) (v : Fin (min p q) → ℝ) :
    IsTemperedWeak S (principalDecay p q) ∧
      ¬ IntegrableOn (fun s : ℝ ↦ (principalDecay p q (chamberRay v s)) ^ 2 *
        cartanDensity p q (chamberRay v s)) (Ici (0 : ℝ)) := by
  refine ⟨⟨1, 0, zero_lt_one, fun t ht ↦ ?_⟩,
    not_integrableOn_of_const_le_Ici zero_lt_one fun s _ ↦ ?_⟩
  · dsimp only [principalDecay]
    rw [abs_of_pos (Real.exp_pos _), pow_zero, mul_one, one_mul]
    exact hS.2.2.1 t ht
  · dsimp only [principalDecay, cartanDensity]
    rw [sq, ← Real.exp_add, ← Real.exp_add, show -rhoUnitary p q (chamberRay v s) +
      -rhoUnitary p q (chamberRay v s) + 2 * rhoUnitary p q (chamberRay v s) = 0 by ring,
      Real.exp_zero]
/-- Ground boundary realization of a tempered principal-series `MatrixCoeff` on $U(2, 2)$. -/
def principalCoeff22 : MatrixCoeff 2 2 2 :=
  ⟨fun t ↦ 1 * (1 + |radialNorm t|) ^ 0 * ∑ k : Fin 2,
      Real.exp (evalWeight (fun j : Fin (min 2 2) ↦
        -(((k.1 + 0 : ℕ) : ℝ) * (j.1 + 1 : ℝ))) t - rhoUnitary 2 2 t),
   fun k j ↦ -(((k.1 + 0 : ℕ) : ℝ) * (j.1 + 1 : ℝ)), 0, 1, 1⟩
/-- Closed specification exercising every structure field of `principalCoeff22`. -/
theorem principalCoeff22_fields :
    principalCoeff22.val 0 = 2 ∧ principalCoeff22.exponents 1 ⟨1, by decide⟩ = -2 ∧
      principalCoeff22.polyDeg = 0 ∧
      principalCoeff22.lowerConst + principalCoeff22.upperConst = 2 := by
  refine ⟨?_, ?_, rfl, by norm_num [principalCoeff22]⟩
  · simp [principalCoeff22, Fin.sum_univ_two]
    norm_num
  · simp [principalCoeff22]
    norm_num
/-- `principalCoeff22` satisfies `IsNonposExponents` and `IsContinuousTempered` on $U(2, 2)$. -/
theorem principalCoeff22_nonpos :
    IsNonposExponents principalCoeff22 ∧
      IsContinuousTempered sphericalXi22 principalCoeff22.val := by
  have hc : IsCasselmanAsymptotic principalCoeff22 := isCasselman_family 2 2 2 0 0 zero_lt_one
  have hnonpos : IsNonposExponents principalCoeff22 := fun k t ht ↦ by
    dsimp only [principalCoeff22, evalWeight]
    exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (by positivity))) (ht.1 j)
  exact ⟨hnonpos, ⟨hc.1, temperedWeak_of_nonposExponents (by decide) sphericalXi22_spec.1 hc
    hnonpos⟩⟩
/-- **Sharpness (a, Part 2)**: `principalCoeff22` is tempered yet fails `IsCartanL2`. -/
theorem principalCoeff22_sharp :
    IsCasselmanAsymptotic principalCoeff22 ∧ IsTemperedWeak sphericalXi22 principalCoeff22.val ∧
      ¬ IsCartanL2 principalCoeff22 ∧ ¬ IsDiscreteMargin principalCoeff22 := by
  have hc : IsCasselmanAsymptotic principalCoeff22 := isCasselman_family 2 2 2 0 0 zero_lt_one
  have hnot_neg : ¬ IsNegExponents principalCoeff22 := fun hneg ↦ by
    have hlt := hneg 0 chamberVec2 chamberVec2_chamber.1 chamberVec2_chamber.2.1
    simp [principalCoeff22, evalWeight] at hlt
  have hnot_l2 : ¬ IsCartanL2 principalCoeff22 :=
    fun hl2 ↦ hnot_neg (negExponents_of_cartanL2 hc hl2)
  exact ⟨hc, principalCoeff22_nonpos.2.2, hnot_l2,
    fun hm ↦ hnot_l2 (cartanL2_of_discreteMargin hc.1 hm)⟩
/-- Complementary-series / non-tempered shifted radial envelope with parameter $\alpha$. -/
def compShift (p q : ℕ) (α : ℝ) (t : Fin (min p q) → ℝ) : ℝ :=
  Real.exp (-rhoUnitary p q t + α * radialNorm t)
/-- **Sharpness (b, Part 1)**: for $\alpha > 0$, `compShift p q α` violates `IsTemperedWeak`. -/
theorem not_temperedWeak_compShift {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) {α : ℝ} (hα : 0 < α)
    {S : SphericalMajorant p q} (hS : IsSphericalMajorant S) :
    ¬ IsTemperedWeak S (compShift p q α) := by
  rintro ⟨C, m, hC, hbound⟩
  have hr : 0 < min p q := lt_min hp hq
  let v : Fin (min p q) → ℝ := fun _ ↦ 1
  have hv : IsWeylChamber v := ⟨fun _ ↦ zero_le_one, fun _ _ _ ↦ le_rfl⟩
  have hrad_v : radialNorm v = ((min p q : ℕ) : ℝ) := by simp [radialNorm, v]
  have hle0 : α * ((min p q : ℕ) : ℝ) ≤ 0 := by
    refine nonpos_of_ray_xi_bound hS hv m zero_lt_one hC fun s hs ↦ ?_
    have hb := hbound (chamberRay v s) (isWeylChamber_chamberRay hv hs)
    dsimp only [compShift] at hb
    rw [abs_of_pos (Real.exp_pos _), radialNorm_chamberRay, hrad_v] at hb
    rw [one_mul, radialNorm_chamberRay, hrad_v,
      show s * (α * ((min p q : ℕ) : ℝ)) - rhoUnitary p q (chamberRay v s) =
        -rhoUnitary p q (chamberRay v s) + α * (s * ((min p q : ℕ) : ℝ)) by ring]
    exact hb
  nlinarith [Nat.cast_pos (α := ℝ).mpr hr]
/-- **Sharpness (b, Part 2)**: the trivial coefficient $c \equiv 1$ violates `IsTemperedWeak`. -/
theorem not_temperedWeak_trivial {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {S : SphericalMajorant p q} (hS : IsSphericalMajorant S) :
    ¬ IsTemperedWeak S (fun _ ↦ (1 : ℝ)) := by
  rintro ⟨C, m, hC, hbound⟩
  refine not_temperedWeak_compShift hp hq zero_lt_one hS ⟨C, m, hC, fun t ht ↦ ?_⟩
  have hle_one : |compShift p q 1 t| ≤ |(1 : ℝ)| := by
    dsimp only [compShift]
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos zero_lt_one, one_mul]
    exact Real.exp_le_one_iff.mpr (by linarith [radialNorm_le_rhoUnitary ht])
  exact hle_one.trans (hbound t ht)
/-- **Sharpness (b, Part 3 — Exact $\alpha = 1/2$ Corank-One Convergence Threshold)**. -/
theorem compShift_corank_integrable_iff {p q : ℕ} (α : ℝ) {v : Fin (min p q) → ℝ}
    (hv : IsWeylChamber v) (hv_ne : v ≠ 0) :
    IntegrableOn (fun s : ℝ ↦ compShift (p + 1) q α (iotaUnitary p q (chamberRay v s)) *
      compShift p q α (chamberRay v s) * cartanDensity p q (chamberRay v s))
      (Ici (0 : ℝ)) ↔ α < 1 / 2 := by
  have hrad_pos : 0 < radialNorm v := (radialNorm_pos_iff hv).mpr hv_ne
  have hfun_eq : (fun s : ℝ ↦ compShift (p + 1) q α (iotaUnitary p q (chamberRay v s)) *
      compShift p q α (chamberRay v s) * cartanDensity p q (chamberRay v s)) =
      fun s : ℝ ↦ Real.exp (((2 * α - 1) * radialNorm v) * s) := by
    ext s
    dsimp only [compShift, cartanDensity]
    rw [← Real.exp_add, ← Real.exp_add, radialNorm_iotaUnitary, radialNorm_chamberRay]
    congr 1
    have hshift := rhoUnitary_corank_one_sub p q (chamberRay v s)
    linarith [show ∑ j, chamberRay v s j = s * radialNorm v from radialNorm_chamberRay v s]
  rw [hfun_eq, integrableOn_exp_mul_Ici_iff]
  exact ⟨fun hlt ↦ by nlinarith, fun hα ↦ mul_neg_of_neg_of_pos (by linarith) hrad_pos⟩
/-- **Sharpness (b, Part 4 — Divergence for $\alpha \ge 1/2$ and Trivial Subgroup Coefficient)**. -/
theorem compShift_and_trivial_diverge {p q : ℕ} {S₁ : SphericalMajorant (p + 1) q}
    (hS₁ : IsSphericalMajorant S₁) {α : ℝ} (hα : 1 / 2 ≤ α)
    {v : Fin (min p q) → ℝ} (hv : IsWeylChamber v) (hv_ne : v ≠ 0) :
    ¬ IntegrableOn (fun s : ℝ ↦ compShift (p + 1) q α (iotaUnitary p q (chamberRay v s)) *
        compShift p q α (chamberRay v s) * cartanDensity p q (chamberRay v s)) (Ici (0 : ℝ)) ∧
      ¬ IntegrableOn (fun s : ℝ ↦ S₁.xi (iotaUnitary p q (chamberRay v s)) * (1 : ℝ) *
        cartanDensity p q (chamberRay v s)) (Ici (0 : ℝ)) := by
  refine ⟨fun hint ↦ by linarith [(compShift_corank_integrable_iff α hv hv_ne).mp hint],
    not_integrableOn_of_const_le_Ici zero_lt_one fun s hs ↦ ?_⟩
  have hray : IsWeylChamber (chamberRay v s) := isWeylChamber_chamberRay hv hs
  have hxi_ge := hS₁.2.2.1 (iotaUnitary p q (chamberRay v s)) (isWeylChamber_iotaUnitary hray)
  have hshift := rhoUnitary_corank_one_sub p q (chamberRay v s)
  rw [← radialNorm] at hshift
  dsimp only [cartanDensity]
  rw [mul_one, ← Real.exp_zero]
  have h1 := Real.exp_le_exp.mpr (by linarith [radialNorm_le_rhoUnitary hray] : (0 : ℝ) ≤
    -rhoUnitary (p + 1) q (iotaUnitary p q (chamberRay v s)) +
      2 * rhoUnitary p q (chamberRay v s))
  rw [Real.exp_add] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hxi_ge (Real.exp_pos _).le)
/-- **Sharpness (c)**: equal-rank $U(p, q)$ vs $U(p, q)$ has zero shift and fails ray $L^2$. -/
theorem equal_rank_majorant_diverge {p q : ℕ} {S₁ S₂ : SphericalMajorant p q}
    (hS₁ : IsSphericalMajorant S₁) (hS₂ : IsSphericalMajorant S₂)
    (m : ℕ) {v : Fin (min p q) → ℝ} (hv : IsWeylChamber v) :
    (∀ t : Fin (min p q) → ℝ, rhoUnitary p q t - rhoUnitary p q t = 0) ∧
      ¬ IntegrableOn (fun s : ℝ ↦ S₁.xi (chamberRay v s) * S₂.xi (chamberRay v s) *
        (1 + radialNorm (chamberRay v s)) ^ (2 * m) * cartanDensity p q (chamberRay v s))
        (Ici (0 : ℝ)) := by
  refine ⟨fun _ ↦ sub_self _, not_integrableOn_of_const_le_Ici zero_lt_one fun s hs ↦ ?_⟩
  have hray : IsWeylChamber (chamberRay v s) := isWeylChamber_chamberRay hv hs
  have h1 := hS₁.2.2.1 (chamberRay v s) hray
  have h2 := hS₂.2.2.1 (chamberRay v s) hray
  have hpow : 1 ≤ (1 + radialNorm (chamberRay v s)) ^ (2 * m) :=
    one_le_pow₀ (by linarith [radialNorm_nonneg hray])
  have hxi1_pos : 0 ≤ S₁.xi (chamberRay v s) := (Real.exp_pos _).le.trans h1
  have hprod_xi : Real.exp (-2 * rhoUnitary p q (chamberRay v s)) ≤
      S₁.xi (chamberRay v s) * S₂.xi (chamberRay v s) := by
    rw [show -2 * rhoUnitary p q (chamberRay v s) =
      -rhoUnitary p q (chamberRay v s) + -rhoUnitary p q (chamberRay v s) by ring, Real.exp_add]
    exact mul_le_mul h1 h2 (Real.exp_pos _).le hxi1_pos
  dsimp only [cartanDensity]
  calc (1 : ℝ)
    _ = Real.exp (-2 * rhoUnitary p q (chamberRay v s)) * 1 *
          Real.exp (2 * rhoUnitary p q (chamberRay v s)) := by
        rw [mul_one, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    _ ≤ (S₁.xi (chamberRay v s) * S₂.xi (chamberRay v s)) *
          (1 + radialNorm (chamberRay v s)) ^ (2 * m) *
          Real.exp (2 * rhoUnitary p q (chamberRay v s)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hprod_xi hpow zero_le_one
          (mul_nonneg hxi1_pos ((Real.exp_pos _).le.trans h2))) (Real.exp_pos _).le

end RepresentationTheory.RealReductive.SquareIntegrableDecay

end
