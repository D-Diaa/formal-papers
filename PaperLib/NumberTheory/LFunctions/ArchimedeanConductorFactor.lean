module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Iwaniec--Sarnak Archimedean Analytic Conductors and Local Gamma Factors

This module formalizes H. Iwaniec and P. Sarnak's archimedean analytic conductor
$C_\infty(s, \pi_1 \times \widetilde{\pi}_2)$ for Rankin--Selberg pairs on
$\mathrm{GL}_m \times \mathrm{GL}_n$ ($m, n \ge 2$) over algebraic number fields $F$ of degree
$[F : \mathbb{Q}] = \sum_{v \mid \infty} d_v \ge 1$ ($d_v \in \{1, 2\}$), together with explicit
non-polar guards on $\Gamma_{\mathbb{R}}$, $\Gamma_{\mathbb{C}}$, and $\Gamma_{F_v}$ and two-sided
vertical-line Stirling comparability of functional-equation Gamma modulus ratios.

## References

* H. Iwaniec and E. Kowalski (2004), *Analytic Number Theory*, Amer. Math. Soc. Colloq. Publ. 53,
  Section 5.1, eq. (5.7), and Proposition 5.21.
* F. Brumley (2006), *Amer. J. Math.* 128, 1455--1474, Appendix A, Lemma 7.
-/

@[expose] public section

noncomputable section

namespace NumberTheory.LFunctions.ArchimedeanConductorFactor

/-! ### 1. Single-Shift Iwaniec--Sarnak Base Factors and Vertical Distortion -/
/-- Single-shift Iwaniec--Sarnak archimedean base factor $3 + \lVert s + \mu \rVert$. -/
def iwaniecShiftBase (s μ : ℂ) : ℝ := 3 + ‖s + μ‖
/-- Exact cancellation $B_\infty(s, -s) = 3$ at the opposite spectral shift $\mu = -s$. -/
@[scoped simp] theorem iwaniecShiftBaseCancel (s : ℂ) : iwaniecShiftBase s (-s) = 3 := by
  simp [iwaniecShiftBase]
/-- Unshifted evaluation $B_\infty(s, 0) = 3 + \lVert s \rVert$. -/
@[scoped simp] theorem iwaniecShiftBaseZeroShift (s : ℂ) : iwaniecShiftBase s 0 = 3 + ‖s‖ := by
  simp [iwaniecShiftBase]
/-- Uniform lower bound $3 \le 3 + \lVert s + \mu \rVert$ for all $s, \mu \in \mathbb{C}$. -/
theorem iwaniecShiftBaseGeThree (s μ : ℂ) : 3 ≤ iwaniecShiftBase s μ := by
  unfold iwaniecShiftBase
  linarith [norm_nonneg (s + μ)]
/-- Strict positivity $0 < 3 + \lVert s + \mu \rVert$ for all $s, \mu \in \mathbb{C}$. -/
theorem iwaniecShiftBasePos (s μ : ℂ) : 0 < iwaniecShiftBase s μ := by
  linarith [iwaniecShiftBaseGeThree s μ]
private lemma expOneLtThree : Real.exp 1 < 3 := by
  have h1 : (5 : ℝ) / 6 ≤ Real.exp (-1 / 6) := by linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
  have h2 : ((5 : ℝ) / 6) ^ 6 ≤ (Real.exp (-1 / 6)) ^ 6 := pow_le_pow_left₀ (by norm_num) h1 6
  rw [← Real.exp_nat_mul] at h2
  have hexp : (6 : ℕ) * (-1 / 6 : ℝ) = -1 := by norm_num
  rw [hexp, Real.exp_neg] at h2
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have h3 : ((5 : ℝ) / 6) ^ 6 * Real.exp 1 ≤ 1 := by
    calc ((5 : ℝ) / 6) ^ 6 * Real.exp 1
      _ ≤ (Real.exp 1)⁻¹ * Real.exp 1 := mul_le_mul_of_nonneg_right h2 (le_of_lt hepos)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hepos)
  linarith
private lemma invMulLeOfUpper {a x y : ℝ} (ha : 0 < a) (h : x ≤ a * y) : a⁻¹ * x ≤ y := by
  calc a⁻¹ * x
    _ ≤ a⁻¹ * (a * y) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (le_of_lt ha))
    _ = y := inv_mul_cancel_left₀ (ne_of_gt ha) y
private lemma vertBoundsOfUpper (f : ℂ → ℝ) (N : ℕ)
    (hupp : ∀ (z : ℂ) (u : ℝ), f (z + (u : ℂ) * Complex.I) ≤ (1 + |u|) ^ N * f z) (s : ℂ)
    (t₀ : ℝ) : ((1 + |t₀|) ^ N)⁻¹ * f s ≤ f (s + (t₀ : ℂ) * Complex.I) ∧
      f (s + (t₀ : ℂ) * Complex.I) ≤ (1 + |t₀|) ^ N * f s := by
  refine ⟨?_, hupp s t₀⟩
  have hrev := hupp (s + (t₀ : ℂ) * Complex.I) (-t₀)
  have hcancel : s + (t₀ : ℂ) * Complex.I + ((-t₀ : ℝ) : ℂ) * Complex.I = s := by
    push_cast
    ring
  rw [hcancel, abs_neg] at hrev
  exact invMulLeOfUpper (pow_pos (by linarith [abs_nonneg t₀]) N) hrev
private lemma finsetProdLe {ι : Type*} (s : Finset ι) (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg
    : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a u)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a u)
    have hfu : ∀ i ∈ u, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hga (ih hfu (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg hfu) (le_trans hfa hga)
/-- Strict uniform logarithmic lower bound $1 < \log(3 + \lVert s + \mu \rVert)$. -/
theorem iwaniecShiftBaseLogGtOne (s μ : ℂ) : 1 < Real.log (iwaniecShiftBase s μ) := by
  rw [Real.lt_log_iff_exp_lt (iwaniecShiftBasePos s μ)]
  exact lt_of_lt_of_le expOneLtThree (iwaniecShiftBaseGeThree s μ)
/-- Contragredient conjugation invariance $B_\infty(\overline{s}, \overline{\mu}) = B_\infty(s,
\mu)$. -/
theorem iwaniecShiftBaseConj (s μ : ℂ) : iwaniecShiftBase (starRingEnd ℂ s) (starRingEnd ℂ μ) =
    iwaniecShiftBase s μ := by
  unfold iwaniecShiftBase
  rw [← map_add, Complex.norm_conj]
/-- Upper vertical-shift distortion bound $B_\infty(s + i t_0, \mu) \le (1 + |t_0|) B_\infty(s,
\mu)$. -/
theorem iwaniecShiftBaseVertUpper (s μ : ℂ) (t₀ : ℝ) : iwaniecShiftBase (s + (t₀ : ℂ) *
    Complex.I) μ ≤ (1 + |t₀|) * iwaniecShiftBase s μ := by
  unfold iwaniecShiftBase
  have htri : ‖s + (t₀ : ℂ) * Complex.I + μ‖ ≤ ‖s + μ‖ + |t₀| := by
    calc ‖s + (t₀ : ℂ) * Complex.I + μ‖
      _ = ‖(s + μ) + (t₀ : ℂ) * Complex.I‖ := by ring_nf
      _ ≤ ‖s + μ‖ + ‖(t₀ : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = ‖s + μ‖ + |t₀| := by simp
  nlinarith [abs_nonneg t₀, norm_nonneg (s + μ)]
/-- Lower vertical-shift distortion bound $(1 + |t_0|)^{-1} B_\infty(s, \mu) \le B_\infty(s + i
t_0, \mu)$. -/
theorem iwaniecShiftBaseVertLower (s μ : ℂ) (t₀ : ℝ) : (1 + |t₀|)⁻¹ * iwaniecShiftBase s μ ≤
    iwaniecShiftBase (s + (t₀ : ℂ) * Complex.I) μ := by
  have hrev := iwaniecShiftBaseVertUpper (s + (t₀ : ℂ) * Complex.I) μ (-t₀)
  have hcancel : s + (t₀ : ℂ) * Complex.I + ((-t₀ : ℝ) : ℂ) * Complex.I = s := by
    push_cast
    ring
  rw [hcancel, abs_neg] at hrev
  exact invMulLeOfUpper (by linarith [abs_nonneg t₀]) hrev
/-- Two-sided $d$-th power vertical-shift distortion for a single base factor. -/
theorem iwaniecShiftBasePowVert (s μ : ℂ) (t₀ : ℝ) (d : ℕ) : ((1 + |t₀|) ^ d)⁻¹ *
    (iwaniecShiftBase s μ) ^ d ≤ (iwaniecShiftBase (s + (t₀ : ℂ) * Complex.I) μ) ^ d ∧
    (iwaniecShiftBase (s + (t₀ : ℂ) * Complex.I) μ) ^ d ≤ (1 + |t₀|) ^ d * (iwaniecShiftBase s
    μ) ^ d := by
  have h1 : 0 ≤ 1 + |t₀| := by linarith [abs_nonneg t₀]
  have hb0 : 0 ≤ iwaniecShiftBase s μ := le_of_lt (iwaniecShiftBasePos s μ)
  have hb1 : 0 ≤ iwaniecShiftBase (s + (t₀ : ℂ) * Complex.I) μ := le_of_lt (iwaniecShiftBasePos _
    μ)
  refine ⟨?_, ?_⟩
  · rw [← inv_pow]
    have hlow := pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr h1) hb0) (iwaniecShiftBaseVertLower
      s μ t₀) d
    rwa [mul_pow] at hlow
  · have hupp := pow_le_pow_left₀ hb1 (iwaniecShiftBaseVertUpper s μ t₀) d
    rwa [mul_pow] at hupp

/-! ### 2. Local Archimedean Place Factors and Global Place Schedules -/
/-- Local archimedean Rankin--Selberg spectral configuration at an infinite place $v$ for
$\mathrm{GL}_m \times \mathrm{GL}_n$. -/
structure ArchimedeanPlaceFactor where
  /-- Local archimedean degree $d_v \in \{1, 2\}$. -/
  localDeg : ℕ
  /-- First general linear rank $m \ge 2$. -/
  leftRank : ℕ
  /-- Second general linear rank $n \ge 2$. -/
  rightRank : ℕ
  /-- Finite list of $m n$ local archimedean spectral shifts $\mu_{v, j} \in \mathbb{C}$. -/
  spectralShifts : List ℂ
/-- Canonical inhabited instance on `ArchimedeanPlaceFactor` of signature $(1, 2, 3)$. -/
scoped instance instArchimedeanPlaceInhabited : Inhabited ArchimedeanPlaceFactor :=
  ⟨⟨1, 2, 3, [0, Complex.I, -Complex.I, 2 * Complex.I, -2 * Complex.I, 3 * Complex.I]⟩⟩
/-- Rank-admissibility predicate: $d_v \in \{1, 2\}$, $m, n \ge 2$, and shift count $m n$. -/
def ArchimedeanRankPlace (P : ArchimedeanPlaceFactor) : Prop := (P.localDeg = 1 ∨ P.localDeg = 2)
  ∧ 2 ≤ P.leftRank ∧ 2 ≤ P.rightRank ∧ P.spectralShifts.length = P.leftRank * P.rightRank
/-- Compatibility of a rank-admissible local archimedean place factor with global ranks $(m, n)$.
-/
def ArchimedeanPlaceMatchesRanks (m n : ℕ) (P : ArchimedeanPlaceFactor) : Prop :=
  ArchimedeanRankPlace P ∧ P.leftRank = m ∧ P.rightRank = n
/-- Tempered imaginary shift condition ($\mathrm{Re}(\mu) = 0$) on a rank-admissible place. -/
def ArchimedeanImaginaryPlace (P : ArchimedeanPlaceFactor) : Prop := ArchimedeanRankPlace P ∧ ∀ μ
  ∈ P.spectralShifts, μ.re = 0
/-- Local archimedean analytic conductor $\prod_{\mu \in P} (3 + \lVert s + \mu \rVert)^{d_v}$. -/
def iwaniecLocalConductor (s : ℂ) (P : ArchimedeanPlaceFactor) : ℝ := (P.spectralShifts.map (fun μ
  => (iwaniecShiftBase s μ) ^ P.localDeg)).prod
/-- Contragredient conjugation $\overline{P}$ conjugating every spectral shift. -/
def localPlaceConjugate (P : ArchimedeanPlaceFactor) : ArchimedeanPlaceFactor :=
  ⟨P.localDeg, P.leftRank, P.rightRank, P.spectralShifts.map (starRingEnd ℂ)⟩
/-- Contragredient conjugation of a local archimedean place factor is an involution. -/
@[scoped simp] theorem localPlaceConjugateIdem (P : ArchimedeanPlaceFactor) :
    localPlaceConjugate (localPlaceConjugate P) = P := by
  cases P with
  | mk d m n L =>
    simp only [localPlaceConjugate, List.map_map]
    congr 1
    have hid : (starRingEnd ℂ ∘ starRingEnd ℂ) = id := funext Complex.conj_conj
    rw [hid, List.map_id]
/-- Contragredient conjugation preserves local rank admissibility. -/
theorem localPlaceConjugateRankIff (P : ArchimedeanPlaceFactor) : ArchimedeanRankPlace
    (localPlaceConjugate P) ↔ ArchimedeanRankPlace P := by
  unfold ArchimedeanRankPlace localPlaceConjugate
  simp
private lemma listProdPos {L : List ℝ} (hpos : ∀ x ∈ L, 0 < x) : 0 < L.prod := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.prod_cons]
    exact mul_pos (hpos a List.mem_cons_self) (ih (fun x hx => hpos x (List.mem_cons_of_mem a
      hx)))
private lemma listMapProdConstLe {α : Type*} (L : List α) (f : α → ℝ) (c : ℝ) (hc : 0 ≤ c) (hle
    : ∀ a ∈ L, c ≤ f a) : c ^ L.length ≤ (L.map f).prod := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    have ha : c ≤ f a := hle a List.mem_cons_self
    exact mul_le_mul ha (ih (fun b hb => hle b (List.mem_cons_of_mem a hb))) (pow_nonneg hc
      tl.length) (le_trans hc ha)
private lemma listMapProdScaleLe {α : Type*} (L : List α) (f g : α → ℝ) (c : ℝ) (hf : ∀ a ∈ L, 0
    ≤ f a) (hle : ∀ a ∈ L, f a ≤ c * g a) : (L.map f).prod ≤ c ^ L.length * (L.map g).prod := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    have ha : f a ≤ c * g a := hle a List.mem_cons_self
    have hfa : 0 ≤ f a := hf a List.mem_cons_self
    have htl_f : ∀ b ∈ tl, 0 ≤ f b := fun b hb => hf b (List.mem_cons_of_mem a hb)
    have htl_prod : 0 ≤ (tl.map f).prod := List.prod_nonneg (by
      intro y hy
      rcases List.mem_map.mp hy with ⟨b, hb, rfl⟩
      exact htl_f b hb)
    calc f a * (tl.map f).prod
      _ ≤ (c * g a) * (c ^ tl.length * (tl.map g).prod) :=
          mul_le_mul ha (ih htl_f (fun b hb => hle b (List.mem_cons_of_mem a hb))) htl_prod
            (le_trans hfa ha)
      _ = (c * c ^ tl.length) * (g a * (tl.map g).prod) := by ring
/-- Strict positivity $0 < C_{\infty, v}(s, P)$ of the local archimedean conductor. -/
theorem iwaniecLocalConductorPos (s : ℂ) (P : ArchimedeanPlaceFactor) : 0 <
    iwaniecLocalConductor s P := by
  unfold iwaniecLocalConductor
  apply listProdPos
  intro x hx
  rcases List.mem_map.mp hx with ⟨μ, _, rfl⟩
  exact pow_pos (iwaniecShiftBasePos s μ) P.localDeg
/-- Local uniform lower bound $3^{d_v m n} \le C_{\infty, v}(s, P)$ on any rank-admissible place.
-/
theorem iwaniecLocalConductorLower {P : ArchimedeanPlaceFactor} (hP : ArchimedeanRankPlace P) (s
    : ℂ) : (3 : ℝ) ^ (P.localDeg * (P.leftRank * P.rightRank)) ≤ iwaniecLocalConductor s P := by
  unfold iwaniecLocalConductor
  rw [pow_mul, ← hP.2.2.2]
  exact listMapProdConstLe P.spectralShifts _ ((3 : ℝ) ^ P.localDeg) (by positivity)
    (fun μ _ => pow_le_pow_left₀ (by norm_num) (iwaniecShiftBaseGeThree s μ) P.localDeg)
/-- Contragredient conjugation invariance $C_{\infty, v}(\overline{s}, \overline{P}) = C_{\infty,
v}(s, P)$. -/
theorem iwaniecLocalConductorConj (s : ℂ) (P : ArchimedeanPlaceFactor) : iwaniecLocalConductor
    (starRingEnd ℂ s) (localPlaceConjugate P) = iwaniecLocalConductor s P := by
  unfold iwaniecLocalConductor localPlaceConjugate
  rw [List.map_map]
  congr 1
  exact List.map_congr_left (fun μ _ => by simp [iwaniecShiftBaseConj])
/-- Two-sided vertical-shift distortion bounds for the local archimedean conductor. -/
theorem iwaniecLocalConductorVert {P : ArchimedeanPlaceFactor} (hP : ArchimedeanRankPlace P) (s
    : ℂ) (t₀ : ℝ) : ((1 + |t₀|) ^ (P.localDeg * (P.leftRank * P.rightRank)))⁻¹ *
    iwaniecLocalConductor s P ≤ iwaniecLocalConductor (s + (t₀ : ℂ) * Complex.I) P ∧
    iwaniecLocalConductor (s + (t₀ : ℂ) * Complex.I) P ≤ (1 + |t₀|) ^ (P.localDeg * (P.leftRank
    * P.rightRank)) * iwaniecLocalConductor s P := by
  apply vertBoundsOfUpper (fun z => iwaniecLocalConductor z P) (P.localDeg * (P.leftRank *
    P.rightRank)) _ s t₀
  intro z u
  unfold iwaniecLocalConductor
  rw [pow_mul, ← hP.2.2.2]
  exact listMapProdScaleLe P.spectralShifts _ _ ((1 + |u|) ^ P.localDeg) (fun μ _ => le_of_lt
    (pow_pos (iwaniecShiftBasePos _ μ) P.localDeg)) (fun μ _ => (iwaniecShiftBasePowVert z μ u
    P.localDeg).2)
/-- Global archimedean place schedule over a number field of degree $d_F = [F : \mathbb{Q}] \ge 1$
for $\mathrm{GL}_m \times \mathrm{GL}_n$. -/
structure ArchimedeanPlaceSchedule where
  /-- Global field degree $d_F = [F : \mathbb{Q}] = \sum_{v \mid \infty} d_v \ge 1$. -/
  fieldDegree : ℕ
  /-- Global first general linear rank $m \ge 2$. -/
  globalLeftRank : ℕ
  /-- Global second general linear rank $n \ge 2$. -/
  globalRightRank : ℕ
  /-- Finite list of local archimedean place factors $v \mid \infty$. -/
  places : List ArchimedeanPlaceFactor
/-- Canonical inhabited instance on `ArchimedeanPlaceSchedule` over $\mathbb{Q}$. -/
scoped instance instArchimedeanSchedInhabited : Inhabited ArchimedeanPlaceSchedule :=
  ⟨⟨1, 2, 3, [default]⟩⟩
/-- Sum $\sum_{P \in L} d_v(P)$ of local archimedean degrees across a place list. -/
def archimedeanSchedDegSum (places : List ArchimedeanPlaceFactor) : ℕ := (places.map
  ArchimedeanPlaceFactor.localDeg).sum
/-- Additivity of `archimedeanSchedDegSum` under list concatenation. -/
@[scoped simp] theorem archimedeanSchedDegSumAppend (L₁ L₂ : List ArchimedeanPlaceFactor) :
    archimedeanSchedDegSum (L₁ ++ L₂) = archimedeanSchedDegSum L₁ + archimedeanSchedDegSum L₂ :=
    by
  unfold archimedeanSchedDegSum
  rw [List.map_append, List.sum_append]
/-- Global degree-consistency predicate on an `ArchimedeanPlaceSchedule`. -/
def ArchimedeanDegreeSchedule (S : ArchimedeanPlaceSchedule) : Prop := 1 ≤ S.fieldDegree ∧ 2 ≤
  S.globalLeftRank ∧ 2 ≤ S.globalRightRank ∧ archimedeanSchedDegSum S.places = S.fieldDegree ∧ ∀ P
  ∈ S.places, ArchimedeanPlaceMatchesRanks S.globalLeftRank S.globalRightRank P
/-- Global archimedean analytic conductor $C_\infty(s, S) = \prod_{P \in S} C_{\infty, v}(s, P)$.
-/
def iwaniecGlobalConductor (s : ℂ) (S : ArchimedeanPlaceSchedule) : ℝ := (S.places.map
  (iwaniecLocalConductor s)).prod
/-- Global contragredient conjugation $\overline{S}$ mapping each place $P \mapsto \overline{P}$.
-/
def archimedeanSchedConjugate (S : ArchimedeanPlaceSchedule) : ArchimedeanPlaceSchedule :=
  ⟨S.fieldDegree, S.globalLeftRank, S.globalRightRank, S.places.map localPlaceConjugate⟩
/-- Global schedule conjugation is an involution. -/
@[scoped simp] theorem archimedeanSchedConjIdem (S : ArchimedeanPlaceSchedule) :
    archimedeanSchedConjugate (archimedeanSchedConjugate S) = S := by
  cases S with
  | mk d m n L =>
    simp only [archimedeanSchedConjugate, List.map_map]
    congr 1
    have hid : (localPlaceConjugate ∘ localPlaceConjugate) = id := funext localPlaceConjugateIdem
    rw [hid, List.map_id]
/-- Concatenation $S_1 \oplus S_2$ of two archimedean place schedules. -/
def archimedeanSchedAppend (S₁ S₂ : ArchimedeanPlaceSchedule) : ArchimedeanPlaceSchedule :=
  ⟨S₁.fieldDegree + S₂.fieldDegree, S₁.globalLeftRank, S₁.globalRightRank, S₁.places ++ S₂.places⟩

/-! ### 3. Global Uniform Lower Bounds, Multiplicativity, and General Number Fields -/
/-- Strict positivity $0 < C_\infty(s, S)$ of the global archimedean conductor. -/
theorem iwaniecGlobalConductorPos (s : ℂ) (S : ArchimedeanPlaceSchedule) : 0 <
    iwaniecGlobalConductor s S := by
  unfold iwaniecGlobalConductor
  apply listProdPos
  intro x hx
  rcases List.mem_map.mp hx with ⟨P, _, rfl⟩
  exact iwaniecLocalConductorPos s P
private lemma listPlaceLowerAux (m n : ℕ) (L : List ArchimedeanPlaceFactor) (s : ℂ) (hL : ∀ P ∈
    L, ArchimedeanPlaceMatchesRanks m n P) : (3 : ℝ) ^ (m * n * archimedeanSchedDegSum L) ≤
    (L.map (iwaniecLocalConductor s)).prod := by
  induction L with
  | nil => simp [archimedeanSchedDegSum]
  | cons P tl ih =>
    unfold archimedeanSchedDegSum
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    have hPm := hL P List.mem_cons_self
    have hPloc := iwaniecLocalConductorLower hPm.1 s
    rw [hPm.2.1, hPm.2.2] at hPloc
    have htl := ih (fun Q hQ => hL Q (List.mem_cons_of_mem P hQ))
    unfold archimedeanSchedDegSum at htl
    have hexp : m * n * (P.localDeg + (tl.map ArchimedeanPlaceFactor.localDeg).sum) = P.localDeg
      * (m * n) + m * n * (tl.map ArchimedeanPlaceFactor.localDeg).sum := by ring
    rw [hexp, pow_add]
    exact mul_le_mul hPloc htl (by positivity) (le_of_lt (iwaniecLocalConductorPos s P))
/-- Global uniform lower bound $3^{m n d_F} \le C_\infty(s, S)$ on degree-consistent schedules. -/
theorem iwaniecGlobalConductorLower {S : ArchimedeanPlaceSchedule} (hS :
    ArchimedeanDegreeSchedule S) (s : ℂ) : (3 : ℝ) ^ (S.globalLeftRank * S.globalRightRank *
    S.fieldDegree) ≤ iwaniecGlobalConductor s S := by
  unfold iwaniecGlobalConductor
  rw [← hS.2.2.2.1]
  exact listPlaceLowerAux S.globalLeftRank S.globalRightRank S.places s hS.2.2.2.2
private lemma fourLeMulThree {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 1 ≤ c) : 4 ≤ a * b * c
    := by
  have hab : 4 ≤ a * b := by nlinarith
  exact le_trans hab (Nat.le_mul_of_pos_right (a * b) (by omega))
/-- Uniform lower bounds $81 \le C_\infty(s, S)$ and $1 < \log C_\infty(s, S)$. -/
theorem iwaniecGlobalConductorGe81 {S : ArchimedeanPlaceSchedule} (hS :
    ArchimedeanDegreeSchedule S) (s : ℂ) : 81 ≤ iwaniecGlobalConductor s S ∧ 1 < Real.log
    (iwaniecGlobalConductor s S) := by
  have hlow := iwaniecGlobalConductorLower hS s
  have hexp4 := fourLeMulThree hS.2.1 hS.2.2.1 hS.1
  have hc81 : 81 ≤ iwaniecGlobalConductor s S := by
    calc (81 : ℝ)
      _ = (3 : ℝ) ^ (4 : ℕ) := by norm_num
      _ ≤ (3 : ℝ) ^ (S.globalLeftRank * S.globalRightRank * S.fieldDegree) :=
          pow_le_pow_right₀ (by norm_num) hexp4
      _ ≤ iwaniecGlobalConductor s S := hlow
  refine ⟨hc81, ?_⟩
  rw [Real.lt_log_iff_exp_lt (iwaniecGlobalConductorPos s S)]
  linarith [expOneLtThree]
/-- Contragredient conjugation preserves `ArchimedeanDegreeSchedule` and $C_\infty$. -/
theorem iwaniecGlobalConductorConj (s : ℂ) (S : ArchimedeanPlaceSchedule) (hS :
    ArchimedeanDegreeSchedule S) : ArchimedeanDegreeSchedule (archimedeanSchedConjugate S) ∧
    iwaniecGlobalConductor (starRingEnd ℂ s) (archimedeanSchedConjugate S) =
    iwaniecGlobalConductor s S := by
  refine ⟨⟨hS.1, hS.2.1, hS.2.2.1, ?_, ?_⟩, ?_⟩
  · unfold archimedeanSchedConjugate archimedeanSchedDegSum
    rw [List.map_map]
    have hdeg : (ArchimedeanPlaceFactor.localDeg ∘ localPlaceConjugate) =
      ArchimedeanPlaceFactor.localDeg := funext (fun _ => rfl)
    rw [hdeg]
    exact hS.2.2.2.1
  · intro Q hQ
    rcases List.mem_map.mp hQ with ⟨P, hP, rfl⟩
    have hPm := hS.2.2.2.2 P hP
    exact ⟨(localPlaceConjugateRankIff P).mpr hPm.1, hPm.2.1, hPm.2.2⟩
  · unfold iwaniecGlobalConductor archimedeanSchedConjugate
    rw [List.map_map]
    congr 1
    exact List.map_congr_left (fun P _ => iwaniecLocalConductorConj s P)
/-- Multiplicativity of `iwaniecGlobalConductor` and additivity of `Real.log` under append. -/
theorem iwaniecGlobalConductorAppend (s : ℂ) (S₁ S₂ : ArchimedeanPlaceSchedule) :
    iwaniecGlobalConductor s (archimedeanSchedAppend S₁ S₂) = iwaniecGlobalConductor s S₁ *
    iwaniecGlobalConductor s S₂ ∧ Real.log (iwaniecGlobalConductor s (archimedeanSchedAppend S₁
    S₂)) = Real.log (iwaniecGlobalConductor s S₁) + Real.log (iwaniecGlobalConductor s S₂) := by
  have hmul : iwaniecGlobalConductor s (archimedeanSchedAppend S₁ S₂) = iwaniecGlobalConductor s
    S₁ * iwaniecGlobalConductor s S₂ := by
    unfold iwaniecGlobalConductor archimedeanSchedAppend
    rw [List.map_append, List.prod_append]
  exact ⟨hmul, hmul.symm ▸ Real.log_mul (ne_of_gt (iwaniecGlobalConductorPos s S₁)) (ne_of_gt
    (iwaniecGlobalConductorPos s S₂))⟩
/-- Disjoint duplicate-free schedules with matching global ranks combine cleanly. -/
theorem archimedeanSchedAppendDisjoint {S₁ S₂ : ArchimedeanPlaceSchedule} (h₁ :
    ArchimedeanDegreeSchedule S₁) (h₂ : ArchimedeanDegreeSchedule S₂) (hm : S₁.globalLeftRank =
    S₂.globalLeftRank) (hn : S₁.globalRightRank = S₂.globalRightRank) (hd : List.Disjoint
    S₁.places S₂.places) (hn₁ : S₁.places.Nodup) (hn₂ : S₂.places.Nodup) :
    ArchimedeanDegreeSchedule (archimedeanSchedAppend S₁ S₂) ∧ (archimedeanSchedAppend S₁
    S₂).places.Nodup := by
  refine ⟨?_, ?_⟩
  · unfold ArchimedeanDegreeSchedule archimedeanSchedAppend
    dsimp
    have hdeg : 1 ≤ S₁.fieldDegree + S₂.fieldDegree := by
      have hd1 := h₁.1
      omega
    refine ⟨hdeg, h₁.2.1, h₁.2.2.1, ?_, ?_⟩
    · rw [archimedeanSchedDegSumAppend, h₁.2.2.2.1, h₂.2.2.2.1]
    · intro P hP
      rcases List.mem_append.mp hP with hP1 | hP2
      · exact h₁.2.2.2.2 P hP1
      · rw [hm, hn]
        exact h₂.2.2.2.2 P hP2
  · dsimp [archimedeanSchedAppend]
    exact hn₁.append hn₂ hd
private lemma listPlaceVertUpperAux (m n : ℕ) (L : List ArchimedeanPlaceFactor) (s : ℂ) (t₀ : ℝ)
    (hL : ∀ P ∈ L, ArchimedeanPlaceMatchesRanks m n P) : (L.map (iwaniecLocalConductor (s + (t₀
    : ℂ) * Complex.I))).prod ≤ (1 + |t₀|) ^ (m * n * archimedeanSchedDegSum L) * (L.map
    (iwaniecLocalConductor s)).prod := by
  induction L with
  | nil => simp [archimedeanSchedDegSum]
  | cons P tl ih =>
    unfold archimedeanSchedDegSum
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    have hPm := hL P List.mem_cons_self
    have hPv := (iwaniecLocalConductorVert hPm.1 s t₀).2
    rw [hPm.2.1, hPm.2.2] at hPv
    have htl := ih (fun Q hQ => hL Q (List.mem_cons_of_mem P hQ))
    unfold archimedeanSchedDegSum at htl
    have htl_pos : 0 ≤ (tl.map (iwaniecLocalConductor (s + (t₀ : ℂ) * Complex.I))).prod :=
      le_of_lt (listProdPos (fun x hx => by
        rcases List.mem_map.mp hx with ⟨Q, _, rfl⟩
        exact iwaniecLocalConductorPos _ Q))
    have h1 : 0 ≤ 1 + |t₀| := by linarith [abs_nonneg t₀]
    have hPpos : 0 ≤ (1 + |t₀|) ^ (P.localDeg * (m * n)) * iwaniecLocalConductor s P := mul_nonneg
      (pow_nonneg h1 _) (le_of_lt (iwaniecLocalConductorPos s P))
    have hexp : m * n * (P.localDeg + (tl.map ArchimedeanPlaceFactor.localDeg).sum) = P.localDeg
      * (m * n) + m * n * (tl.map ArchimedeanPlaceFactor.localDeg).sum := by ring
    calc iwaniecLocalConductor (s + (t₀ : ℂ) * Complex.I) P * (tl.map (iwaniecLocalConductor (s +
      (t₀ : ℂ) * Complex.I))).prod
      _ ≤ ((1 + |t₀|) ^ (P.localDeg * (m * n)) * iwaniecLocalConductor s P) *
            ((1 + |t₀|) ^ (m * n * (tl.map ArchimedeanPlaceFactor.localDeg).sum) * (tl.map
              (iwaniecLocalConductor s)).prod) := mul_le_mul hPv htl htl_pos hPpos
      _ = (1 + |t₀|) ^ (m * n * (P.localDeg + (tl.map ArchimedeanPlaceFactor.localDeg).sum)) *
            (iwaniecLocalConductor s P * (tl.map (iwaniecLocalConductor s)).prod) := by
          rw [hexp, pow_add]
          ring
/-- Global two-sided vertical-shift distortion bounds on `ArchimedeanPlaceSchedule`. -/
theorem iwaniecGlobalConductorVert {S : ArchimedeanPlaceSchedule} (hS :
    ArchimedeanDegreeSchedule S) (s : ℂ) (t₀ : ℝ) : (1 + |t₀|) ^ (-(S.globalLeftRank *
    S.globalRightRank * S.fieldDegree : ℤ)) * iwaniecGlobalConductor s S ≤
    iwaniecGlobalConductor (s + (t₀ : ℂ) * Complex.I) S ∧ iwaniecGlobalConductor (s + (t₀ : ℂ) *
    Complex.I) S ≤ (1 + |t₀|) ^ (S.globalLeftRank * S.globalRightRank * S.fieldDegree : ℤ) *
    iwaniecGlobalConductor s S := by
  have hzcast : ((S.globalLeftRank : ℤ) * (S.globalRightRank : ℤ) * (S.fieldDegree : ℤ)) =
    ((S.globalLeftRank * S.globalRightRank * S.fieldDegree : ℕ) : ℤ) := by
    push_cast
    rfl
  rw [hzcast, zpow_neg, zpow_natCast]
  apply vertBoundsOfUpper (fun z => iwaniecGlobalConductor z S) (S.globalLeftRank *
    S.globalRightRank * S.fieldDegree) _ s t₀
  intro z u
  unfold iwaniecGlobalConductor
  rw [← hS.2.2.2.1]
  exact listPlaceVertUpperAux S.globalLeftRank S.globalRightRank S.places z u hS.2.2.2.2
/-- Local archimedean conductor at `v : NumberField.InfinitePlace F`. -/
def archimedeanNFLocalConductor {F : Type*} [Field F] {m n : ℕ} (s : ℂ) (v :
  NumberField.InfinitePlace F) (μ : Fin (m * n) → ℂ) : ℝ := ∏ j : Fin (m * n), (iwaniecShiftBase s
  (μ j)) ^ v.mult
/-- Global Iwaniec--Sarnak archimedean analytic conductor over a number field $F$. -/
def archimedeanNFConductor {F : Type*} [Field F] [NumberField F] {m n : ℕ} (s : ℂ) (μ :
  NumberField.InfinitePlace F → Fin (m * n) → ℂ) : ℝ := ∏ v : NumberField.InfinitePlace F,
  archimedeanNFLocalConductor s v (μ v)
/-- Degree positivity $0 < [F : \mathbb{Q}]$, $\sum_{v \mid \infty} d_v = [F : \mathbb{Q}]$, and
$d_v \in \{1, 2\}$ for every infinite place of $F$. -/
theorem archimedeanNFDegreeSum (F : Type*) [Field F] [NumberField F] : 0 < Module.finrank ℚ F ∧
    (∑ v : NumberField.InfinitePlace F, v.mult = Module.finrank ℚ F) ∧ ∀ v :
    NumberField.InfinitePlace F, v.mult = 1 ∨ v.mult = 2 := by
  refine ⟨Module.finrank_pos, NumberField.InfinitePlace.sum_mult_eq, fun v => ?_⟩
  by_cases hv : v.IsReal
  · exact Or.inl (NumberField.InfinitePlace.mult_isReal ⟨v, hv⟩)
  · exact Or.inr (NumberField.InfinitePlace.mult_isComplex ⟨v,
      NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hv⟩)
/-- Strict positivity of both local and global number-field archimedean conductors. -/
theorem archimedeanNFConductorPos {F : Type*} [Field F] [NumberField F] {m n : ℕ} (s : ℂ) (v :
    NumberField.InfinitePlace F) (μ : NumberField.InfinitePlace F → Fin (m * n) → ℂ) : 0 <
    archimedeanNFLocalConductor s v (μ v) ∧ 0 < archimedeanNFConductor s μ := by
  have hloc : ∀ w : NumberField.InfinitePlace F, 0 < archimedeanNFLocalConductor s w (μ w) := fun
    w => Finset.prod_pos (fun j _ => pow_pos (iwaniecShiftBasePos s (μ w j)) w.mult)
  exact ⟨hloc v, Finset.prod_pos (fun w _ => hloc w)⟩
/-- Uniform lower bounds $3^{m n [F : \mathbb{Q}]} \le C_{\infty, F}(s, \mu)$, $81 \le C_{\infty,
F}(s, \mu)$, and $1 < \log C_{\infty, F}(s, \mu)$ over any number field $F$. -/
theorem archimedeanNFConductorBounds {F : Type*} [Field F] [NumberField F] {m n : ℕ} (hm : 2 ≤
    m) (hn : 2 ≤ n) (s : ℂ) (μ : NumberField.InfinitePlace F → Fin (m * n) → ℂ) : (3 : ℝ) ^ (m *
    n * Module.finrank ℚ F) ≤ archimedeanNFConductor s μ ∧ 81 ≤ archimedeanNFConductor s μ ∧ 1 <
    Real.log (archimedeanNFConductor s μ) := by
  have hlow : (3 : ℝ) ^ (m * n * Module.finrank ℚ F) ≤ archimedeanNFConductor s μ := by
    unfold archimedeanNFConductor archimedeanNFLocalConductor
    rw [← NumberField.InfinitePlace.sum_mult_eq, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]
    apply finsetProdLe
    · intro _ _
      positivity
    · intro v _
      have hv : (3 : ℝ) ^ (m * n * v.mult) = ∏ _j : Fin (m * n), (3 : ℝ) ^ v.mult := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
      rw [hv]
      exact finsetProdLe _ _ _ (fun _ _ => by positivity)
        (fun j _ => pow_le_pow_left₀ (by norm_num) (iwaniecShiftBaseGeThree s (μ v j)) v.mult)
  have hexp4 := fourLeMulThree hm hn (Module.finrank_pos (R := ℚ) (M := F))
  have h81 : (81 : ℝ) ≤ archimedeanNFConductor s μ := by
    calc (81 : ℝ)
      _ = (3 : ℝ) ^ (4 : ℕ) := by norm_num
      _ ≤ (3 : ℝ) ^ (m * n * Module.finrank ℚ F) := pow_le_pow_right₀ (by norm_num) hexp4
      _ ≤ archimedeanNFConductor s μ := hlow
  refine ⟨hlow, h81, ?_⟩
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith [expOneLtThree]
/-- Contragredient conjugation invariance over any number field $F$. -/
theorem archimedeanNFConductorConj {F : Type*} [Field F] [NumberField F] {m n : ℕ} (s : ℂ) (μ :
    NumberField.InfinitePlace F → Fin (m * n) → ℂ) : archimedeanNFConductor (starRingEnd ℂ s)
    (fun v j => starRingEnd ℂ (μ v j)) = archimedeanNFConductor s μ := by
  unfold archimedeanNFConductor archimedeanNFLocalConductor
  exact Finset.prod_congr rfl (fun v _ =>
    Finset.prod_congr rfl (fun j _ => by rw [iwaniecShiftBaseConj]))
/-- Two-sided vertical-shift distortion bounds over any number field $F$. -/
theorem archimedeanNFConductorVert {F : Type*} [Field F] [NumberField F] {m n : ℕ} (s : ℂ) (t₀ :
    ℝ) (μ : NumberField.InfinitePlace F → Fin (m * n) → ℂ) : (1 + |t₀|) ^ (-(m * n *
    Module.finrank ℚ F : ℤ)) * archimedeanNFConductor s μ ≤ archimedeanNFConductor (s + (t₀ : ℂ)
    * Complex.I) μ ∧ archimedeanNFConductor (s + (t₀ : ℂ) * Complex.I) μ ≤ (1 + |t₀|) ^ (m * n *
    Module.finrank ℚ F : ℤ) * archimedeanNFConductor s μ := by
  have hzcast : ((m : ℤ) * (n : ℤ) * (Module.finrank ℚ F : ℤ)) = ((m * n * Module.finrank ℚ F :
    ℕ) : ℤ) := by
    push_cast
    rfl
  rw [hzcast, zpow_neg, zpow_natCast]
  apply vertBoundsOfUpper (fun z => archimedeanNFConductor z μ) (m * n * Module.finrank ℚ F) _ s t₀
  intro z u
  unfold archimedeanNFConductor archimedeanNFLocalConductor
  rw [← NumberField.InfinitePlace.sum_mult_eq, Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum, ←
    Finset.prod_mul_distrib]
  apply finsetProdLe
  · intro v _
    exact Finset.prod_nonneg (fun j _ => le_of_lt (pow_pos (iwaniecShiftBasePos _ _) v.mult))
  · intro v _
    have hv : (1 + |u|) ^ (m * n * v.mult) = ∏ _j : Fin (m * n), (1 + |u|) ^ v.mult := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
    rw [hv, ← Finset.prod_mul_distrib]
    exact finsetProdLe _ _ _ (fun j _ => le_of_lt (pow_pos (iwaniecShiftBasePos _ _) v.mult)) (fun
      j _ => (iwaniecShiftBasePowVert z (μ v j) u v.mult).2)

/-! ### 4. Archimedean Local Gamma Factors, Non-Polar Guards, and Critical-Line Unitarity -/
/-- Real archimedean local Gamma factor $\Gamma_{\mathbb{R}}(z) = \pi^{-z / 2} \Gamma(z / 2)$. -/
def archimedeanGammaReal (z : ℂ) : ℂ := (Real.pi : ℂ) ^ (-z / 2) * Complex.Gamma (z / 2)
/-- Complex archimedean local Gamma factor $\Gamma_{\mathbb{C}}(z) = 2 (2\pi)^{-z} \Gamma(z)$. -/
def archimedeanGammaComplex (z : ℂ) : ℂ := 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z
/-- Unified local archimedean Gamma factor $\Gamma_{F_v, d}(z)$ for $d \in \{1, 2\}$. -/
def archimedeanGammaLocal (d : ℕ) (z : ℂ) : ℂ := if d = 2 then archimedeanGammaComplex z else
  archimedeanGammaReal z
/-- Evaluation $\Gamma_{F_v, 1}(z) = \Gamma_{\mathbb{R}}(z)$ at a real archimedean place. -/
@[scoped simp] theorem archimedeanGammaLocalOne (z : ℂ) : archimedeanGammaLocal 1 z =
    archimedeanGammaReal z := by
  simp [archimedeanGammaLocal]
/-- Evaluation $\Gamma_{F_v, 2}(z) = \Gamma_{\mathbb{C}}(z)$ at a complex archimedean place. -/
@[scoped simp] theorem archimedeanGammaLocalTwo (z : ℂ) : archimedeanGammaLocal 2 z =
    archimedeanGammaComplex z := by
  simp [archimedeanGammaLocal]
/-- Definitional agreement of `archimedeanGammaReal` and `archimedeanGammaComplex` with Deligne's
normalized `Complex.Gammaℝ` and `Complex.Gammaℂ`. -/
theorem archimedeanGammaEqDeligne (z : ℂ) : archimedeanGammaReal z = Complex.Gammaℝ z ∧
    archimedeanGammaComplex z = Complex.Gammaℂ z :=
  ⟨(Complex.Gammaℝ_def z).symm, (Complex.Gammaℂ_def z).symm⟩
/-- Explicit non-polar guard $z \notin -\mathbb{N}$ for $\Gamma(z)$ and $\Gamma_{\mathbb{C}}(z)$.
-/
def ArchimedeanNonPolarComplexGamma (z : ℂ) : Prop := ∀ k : ℕ, z ≠ -(k : ℂ)
/-- Explicit non-polar guard $z / 2 \notin -\mathbb{N}$ for $\Gamma_{\mathbb{R}}(z)$. -/
def ArchimedeanNonPolarRealGamma (z : ℂ) : Prop := ∀ k : ℕ, z / 2 ≠ -(k : ℂ)
/-- Explicit degree-indexed local non-polar guard ($d \in \{1, 2\}$) for $\Gamma_{F_v, d}$. -/
def ArchimedeanNonPolarLocalGamma (d : ℕ) (z : ℂ) : Prop := (d = 1 ∧ ArchimedeanNonPolarRealGamma
  z) ∨ (d = 2 ∧ ArchimedeanNonPolarComplexGamma z)
/-- Functional-equation dual argument $z^\vee = 1 - \overline{z}$. -/
def archimedeanDualArg (z : ℂ) : ℂ := 1 - starRingEnd ℂ z
/-- Involutive symmetry $(z^\vee)^\vee = z$ of the functional-equation dual argument. -/
@[scoped simp] theorem archimedeanDualArgInvolution (z : ℂ) : archimedeanDualArg
    (archimedeanDualArg z) = z := by
  simp [archimedeanDualArg, map_sub]
/-- Explicit vertical-line expansion $(\sigma + i t + \mu)^\vee = 1 - \sigma + i t -
\overline{\mu}$. -/
theorem archimedeanDualArgVertical (σ t : ℝ) (μ : ℂ) : archimedeanDualArg ((σ : ℂ) + (t : ℂ) *
    Complex.I + μ) = (1 : ℂ) - (σ : ℂ) + (t : ℂ) * Complex.I - starRingEnd ℂ μ := by
  unfold archimedeanDualArg
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring
private lemma dualArgEqSelfOfReHalf {z : ℂ} (hz : z.re = 1 / 2) : archimedeanDualArg z = z := by
  apply Complex.ext
  · unfold archimedeanDualArg
    simp [Complex.sub_re, Complex.conj_re, hz]
    norm_num
  · unfold archimedeanDualArg
    simp
/-- Dual functional-equation non-polar guard for $\Gamma$ and $\Gamma_{\mathbb{C}}$. -/
def ArchimedeanDualNonPolarComplex (z : ℂ) : Prop := ArchimedeanNonPolarComplexGamma z ∧
  ArchimedeanNonPolarComplexGamma (archimedeanDualArg z)
/-- Dual functional-equation non-polar guard for $\Gamma_{\mathbb{R}}$. -/
def ArchimedeanDualNonPolarReal (z : ℂ) : Prop := ArchimedeanNonPolarRealGamma z ∧
  ArchimedeanNonPolarRealGamma (archimedeanDualArg z)
/-- Dual functional-equation non-polar guard of degree $d \in \{1, 2\}$ for $\Gamma_{F_v, d}$. -/
def ArchimedeanDualNonPolarLocal (d : ℕ) (z : ℂ) : Prop := ArchimedeanNonPolarLocalGamma d z ∧
  ArchimedeanNonPolarLocalGamma d (archimedeanDualArg z)
/-- Every complex number in $\mathrm{Re}(z) > 0$ satisfies both complex and real non-polarity. -/
theorem archimedeanNonPolarOfRePos {z : ℂ} (hz : 0 < z.re) : ArchimedeanNonPolarComplexGamma z ∧
    ArchimedeanNonPolarRealGamma z := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have hre : z.re = -(k : ℝ) := by
      simp [hk]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · have hre : (z / 2).re = -(k : ℝ) := by
      simp [hk]
    have hz2 : (z / 2).re = z.re / 2 := by simp
    linarith [Nat.cast_nonneg (α := ℝ) k]
/-- Every off-real complex number ($\mathrm{Im}(z) \neq 0$) satisfies dual non-polarity. -/
theorem archimedeanDualNonPolarOffReal {z : ℂ} (hz : z.im ≠ 0) : ArchimedeanDualNonPolarComplex
    z ∧ ArchimedeanDualNonPolarReal z := by
  have him_ne : ∀ w : ℂ, w.im ≠ 0 → ArchimedeanNonPolarComplexGamma w ∧
    ArchimedeanNonPolarRealGamma w := by
    intro w hw
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · apply hw
      simp [hk]
    · have him2 : (w / 2).im = 0 := by
        simp [hk]
      have hw2 : (w / 2).im = w.im / 2 := by simp
      exact hw (by linarith)
  have hd_im : (archimedeanDualArg z).im = z.im := by simp [archimedeanDualArg]
  exact ⟨⟨(him_ne z hz).1, (him_ne _ (hd_im.symm ▸ hz)).1⟩, ⟨(him_ne z hz).2, (him_ne _
    (hd_im.symm ▸ hz)).2⟩⟩
/-- Nonvanishing of $\Gamma$, $\Gamma_{\mathbb{C}}$, $\Gamma_{\mathbb{R}}$, and $\Gamma_{F_v, d}$
under their explicit non-polar guards. -/
theorem archimedeanGammaNeZero {z : ℂ} {d : ℕ} : (ArchimedeanNonPolarComplexGamma z →
    Complex.Gamma z ≠ 0 ∧ archimedeanGammaComplex z ≠ 0) ∧ (ArchimedeanNonPolarRealGamma z →
    archimedeanGammaReal z ≠ 0) ∧ (ArchimedeanNonPolarLocalGamma d z → archimedeanGammaLocal d z
    ≠ 0) := by
  have hc : ArchimedeanNonPolarComplexGamma z → Complex.Gamma z ≠ 0 ∧ archimedeanGammaComplex z
    ≠ 0 := by
    intro hz
    have hg : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hz
    refine ⟨hg, mul_ne_zero (mul_ne_zero (by norm_num) ?_) hg⟩
    rw [Complex.cpow_ne_zero_iff]
    left
    have h2pi : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [h2pi]
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (by positivity))
  have hr : ArchimedeanNonPolarRealGamma z → archimedeanGammaReal z ≠ 0 := by
    intro hz
    apply mul_ne_zero
    · rw [Complex.cpow_ne_zero_iff]
      exact Or.inl (Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos))
    · exact Complex.Gamma_ne_zero hz
  refine ⟨hc, hr, fun hloc => ?_⟩
  rcases hloc with ⟨rfl, h1⟩ | ⟨rfl, h2⟩
  · rw [archimedeanGammaLocalOne]
    exact hr h1
  · rw [archimedeanGammaLocalTwo]
    exact (hc h2).2
/-- Functional step equation $\Gamma(z + 1) = z \Gamma(z)$ and Schwarz conjugation symmetry of
`Complex.Gamma` under `ArchimedeanNonPolarComplexGamma z`. -/
theorem archimedeanGammaStepAndConj {z : ℂ} (hz : ArchimedeanNonPolarComplexGamma z) :
    Complex.Gamma (z + 1) = z * Complex.Gamma z ∧ Complex.Gamma (starRingEnd ℂ z) = starRingEnd
    ℂ (Complex.Gamma z) ∧ ‖Complex.Gamma (starRingEnd ℂ z)‖ = ‖Complex.Gamma z‖ := by
  have hz0 : z ≠ 0 := by simpa using hz 0
  refine ⟨Complex.Gamma_add_one z hz0, Complex.Gamma_conj z, ?_⟩
  rw [Complex.Gamma_conj, Complex.norm_conj]
/-- Critical-line unitarity on $\mathrm{Re}(s) = 1/2$ with purely imaginary shift. -/
theorem gammaRatioCriticalUnitary {s μ : ℂ} {d : ℕ} (hs : s.re = 1 / 2) (hμ : μ.re = 0) (hd :
    ArchimedeanNonPolarLocalGamma d (s + μ)) (hc : ArchimedeanNonPolarComplexGamma (s + μ)) :
    archimedeanDualArg (s + μ) = s + μ ∧ ‖Complex.Gamma (archimedeanDualArg (s + μ)) /
    Complex.Gamma (s + μ)‖ = 1 ∧ ‖archimedeanGammaLocal d (archimedeanDualArg (s + μ)) /
    archimedeanGammaLocal d (s + μ)‖ = 1 ∧ (iwaniecShiftBase s μ) ^ ((d : ℝ) * (1 / 2 - s.re)) =
    1 := by
  have hre : (s + μ).re = 1 / 2 := by simp [hs, hμ]
  have hdual : archimedeanDualArg (s + μ) = s + μ := dualArgEqSelfOfReHalf hre
  have hgc : Complex.Gamma (s + μ) ≠ 0 := ((archimedeanGammaNeZero (d := d)).1 hc).1
  have hgl : archimedeanGammaLocal d (s + μ) ≠ 0 := (archimedeanGammaNeZero (d := d)).2.2 hd
  refine ⟨hdual, ?_, ?_, ?_⟩
  · rw [hdual, div_self hgc, norm_one]
  · rw [hdual, div_self hgl, norm_one]
  · rw [hs, sub_self, mul_zero, Real.rpow_zero]

/-! ### 5. Exact Gamma-Ratio Recurrences and Half-Integer Stirling Comparability -/
/-- Modulus ratio $R_{\mathbb{C}}(z) = \lVert \Gamma(1 - \overline{z}) / \Gamma(z) \rVert$. -/
def gammaRatioComplexNorm (z : ℂ) : ℝ := ‖Complex.Gamma (archimedeanDualArg z) / Complex.Gamma z‖
/-- Local archimedean Gamma modulus ratio $R_{\mathrm{loc}, d}(z)$. -/
def gammaRatioLocalNorm (d : ℕ) (z : ℂ) : ℝ := ‖archimedeanGammaLocal d (archimedeanDualArg z) /
  archimedeanGammaLocal d z‖
/-- Squared Pochhammer norm product $P_k(s) = \prod_{r = 0}^{k - 1} \lVert s + r \rVert^2$. -/
def stirlingPochhammerNormSq (s : ℂ) (k : ℕ) : ℝ := ∏ r ∈ Finset.range k, ‖s + (r : ℂ)‖ ^ 2
/-- Lower Stirling constant $c_-(k)$ on $\mathrm{Re}(s) = 1/2 - k$. -/
def stirlingLowerConstNeg (k : ℕ) : ℝ := ∏ r ∈ Finset.range k, ((2 * (r : ℝ) + 7) ^ 2)⁻¹
/-- Upper Stirling constant $C_-(k)$ on $\mathrm{Re}(s) = 1/2 - k$. -/
def stirlingUpperConstNeg (k : ℕ) : ℝ := ∏ r ∈ Finset.range k, ((r : ℝ) + 1) ^ 2
/-- Lower Stirling constant $c_+(k)$ on $\mathrm{Re}(s) = 1/2 + k$. -/
def stirlingLowerConstPos (k : ℕ) : ℝ := (stirlingUpperConstNeg k)⁻¹ * ((3 : ℝ) / 4) ^ (2 * k)
/-- Upper Stirling constant $C_+(k)$ on $\mathrm{Re}(s) = 1/2 + k$. -/
def stirlingUpperConstPos (k : ℕ) : ℝ := (stirlingLowerConstNeg k)⁻¹ * ((4 : ℝ) / 3) ^ (2 * k)
/-- Exact unit-shift functional recurrence for $\Gamma(1 - \overline{z}) / \Gamma(z)$ and
$R_{\mathbb{C}}(z) = \lVert z \rVert^2 R_{\mathbb{C}}(z + 1)$ away from $-\mathbb{N}$. -/
theorem gammaRatioComplexStep {z : ℂ} (hz : ArchimedeanNonPolarComplexGamma z) : Complex.Gamma
    (archimedeanDualArg z) / Complex.Gamma z = (-(starRingEnd ℂ z) * z) * (Complex.Gamma
    (archimedeanDualArg (z + 1)) / Complex.Gamma (z + 1)) ∧ gammaRatioComplexNorm z = ‖z‖ ^ 2 *
    gammaRatioComplexNorm (z + 1) := by
  have hz0 : z ≠ 0 := by simpa using hz 0
  have hcz0 : -(starRingEnd ℂ z) ≠ 0 := neg_ne_zero.mpr ((map_ne_zero _).mpr hz0)
  have hgz : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hz
  have hd : archimedeanDualArg z = -(starRingEnd ℂ z) + 1 := by
    unfold archimedeanDualArg
    ring
  have hd1 : archimedeanDualArg (z + 1) = -(starRingEnd ℂ z) := by
    unfold archimedeanDualArg
    simp only [map_add, map_one]
    ring
  have hstep2 : Complex.Gamma (archimedeanDualArg z) = (-(starRingEnd ℂ z)) * Complex.Gamma
    (archimedeanDualArg (z + 1)) := by
    rw [hd, hd1]
    exact Complex.Gamma_add_one (-(starRingEnd ℂ z)) hcz0
  have heq : Complex.Gamma (archimedeanDualArg z) / Complex.Gamma z = (-(starRingEnd ℂ z) * z) *
    (Complex.Gamma (archimedeanDualArg (z + 1)) / Complex.Gamma (z + 1)) := by
    rw [Complex.Gamma_add_one z hz0, hstep2]
    field_simp [hz0, hgz]
  refine ⟨heq, ?_⟩
  unfold gammaRatioComplexNorm
  rw [heq, norm_mul, norm_mul, norm_neg, Complex.norm_conj, sq]
/-- Local scaling laws for $R_{\mathrm{loc}, 2}(z)$ and $R_{\mathrm{loc}, 1}(z)$ together with the
exact step-$2$ recurrence for $R_{\mathrm{loc}, 1}$. -/
theorem gammaRatioLocalScaling (z : ℂ) : (ArchimedeanNonPolarComplexGamma z →
    gammaRatioLocalNorm 2 z = (2 * Real.pi) ^ (2 * z.re - 1) * gammaRatioComplexNorm z) ∧
    (ArchimedeanNonPolarRealGamma z → z + 1 ≠ 0 → gammaRatioLocalNorm 1 z = Real.pi ^ (z.re - 1
    / 2) * ‖Complex.Gamma (archimedeanDualArg z / 2) / Complex.Gamma (z / 2)‖ ∧
    gammaRatioLocalNorm 1 z = (‖z‖ * ‖z + 1‖ / (4 * Real.pi ^ 2)) * gammaRatioLocalNorm 1 (z +
    2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hreal_scale : ∀ w : ℂ, gammaRatioLocalNorm 1 w = Real.pi ^ (w.re - 1 / 2) *
    ‖Complex.Gamma (archimedeanDualArg w / 2) / Complex.Gamma (w / 2)‖ := by
    intro w
    unfold gammaRatioLocalNorm
    rw [archimedeanGammaLocalOne, archimedeanGammaLocalOne]
    unfold archimedeanGammaReal
    rw [norm_div, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpi,
      Complex.norm_cpow_eq_rpow_re_of_pos hpi, norm_div]
    have hre1 : (-archimedeanDualArg w / 2).re = (w.re - 1) / 2 := by
      simp [archimedeanDualArg, Complex.sub_re, Complex.conj_re]
    have hre2 : (-w / 2).re = -w.re / 2 := by simp
    rw [hre1, hre2]
    have hrp : Real.pi ^ ((w.re - 1) / 2) / Real.pi ^ (-w.re / 2) = Real.pi ^ (w.re - 1 / 2) := by
      rw [← Real.rpow_sub hpi]
      ring_nf
    rw [← hrp]
    ring
  refine ⟨fun hz => ?_, fun hz hz1 => ⟨hreal_scale z, ?_⟩⟩
  · have hgz : ‖Complex.Gamma z‖ ≠ 0 := norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero hz)
    unfold gammaRatioLocalNorm gammaRatioComplexNorm
    rw [archimedeanGammaLocalTwo, archimedeanGammaLocalTwo]
    unfold archimedeanGammaComplex
    have hcast : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_two,
      Complex.norm_cpow_eq_rpow_re_of_pos h2pi, Complex.norm_cpow_eq_rpow_re_of_pos h2pi,
      norm_div]
    have hre1 : (-archimedeanDualArg z).re = z.re - 1 := by
      simp [archimedeanDualArg, Complex.sub_re, Complex.conj_re]
    rw [hre1, Complex.neg_re]
    have hrp : (2 * Real.pi) ^ (z.re - 1) / (2 * Real.pi) ^ (-z.re) = (2 * Real.pi) ^ (2 * z.re
      - 1) := by
      rw [← Real.rpow_sub h2pi]
      ring_nf
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    have hpne : (2 * Real.pi) ^ (-z.re) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h2pi _)
    rw [← hrp]
    field_simp [h2ne, hpne, hgz]
  · rw [hreal_scale z, hreal_scale (z + 2)]
    have hz0 : z / 2 ≠ 0 := by simpa using hz 0
    have hzne : z ≠ 0 := fun h0 => hz0 (by rw [h0, zero_div])
    have hgz : Complex.Gamma (z / 2) ≠ 0 := Complex.Gamma_ne_zero hz
    have h1 : (z + 2) / 2 = z / 2 + 1 := by ring
    have h2 : archimedeanDualArg z / 2 = archimedeanDualArg (z + 2) / 2 + 1 := by
      unfold archimedeanDualArg
      simp only [map_add, map_ofNat]
      ring
    have h3 : archimedeanDualArg (z + 2) / 2 = -(starRingEnd ℂ (z + 1)) / 2 := by
      unfold archimedeanDualArg
      simp only [map_add, map_one, map_ofNat]
      ring
    have hcz1 : archimedeanDualArg (z + 2) / 2 ≠ 0 := by
      rw [h3]
      exact div_ne_zero (neg_ne_zero.mpr ((map_ne_zero _).mpr hz1)) (by norm_num)
    have hrat : Complex.Gamma (archimedeanDualArg z / 2) / Complex.Gamma (z / 2) = (z *
      (-(starRingEnd ℂ (z + 1))) / 4) * (Complex.Gamma (archimedeanDualArg (z + 2) / 2) /
      Complex.Gamma ((z + 2) / 2)) := by
      rw [h1, Complex.Gamma_add_one (z / 2) hz0, h2, Complex.Gamma_add_one (archimedeanDualArg (z
        + 2) / 2) hcz1, h3]
      field_simp [hzne, hgz]
      ring
    rw [hrat, norm_mul, norm_div, norm_mul, norm_neg, Complex.norm_conj]
    have hn4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    have hre_add : (z + 2).re - 1 / 2 = (z.re - 1 / 2) + 2 := by
      simp
      ring
    rw [hn4, hre_add, Real.rpow_add hpi, Real.rpow_two]
    have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hpi)
    field_simp [hpi2]
private lemma nonPolarOfHalfPlusInt {z : ℂ} (m : ℤ) (hz : z.re = 1 / 2 + (m : ℝ)) :
    ArchimedeanNonPolarComplexGamma z := by
  intro k hk
  have hre : z.re = -(k : ℝ) := by simp [hk]
  rw [hz] at hre
  have hodd : (2 * m + 1 : ℤ) = (-2 * (k : ℤ) : ℤ) := by
    exact_mod_cast (by linarith : (2 : ℝ) * (m : ℝ) + 1 = -2 * (k : ℝ))
  omega
private lemma shiftNormBoundsOfReGap {s : ℂ} (r : ℕ) (hre : (1 : ℝ) / 2 ≤ |s.re + (r : ℝ)|) : (2
    * (r : ℝ) + 7)⁻¹ * iwaniecShiftBase s 0 ≤ ‖s + (r : ℂ)‖ ∧ ‖s + (r : ℂ)‖ ≤ ((r : ℝ) + 1) *
    iwaniecShiftBase s 0 := by
  rw [iwaniecShiftBaseZeroShift]
  have h1 : (1 : ℝ) / 2 ≤ ‖s + (r : ℂ)‖ :=
    le_trans hre (by simpa using Complex.abs_re_le_norm (s + (r : ℂ)))
  have h2 : ‖s‖ ≤ ‖s + (r : ℂ)‖ + (r : ℝ) := by simpa using norm_sub_le (s + (r : ℂ)) (r : ℂ)
  have h3 : ‖s + (r : ℂ)‖ ≤ ‖s‖ + (r : ℝ) := by simpa using norm_add_le s (r : ℂ)
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  exact ⟨invMulLeOfUpper (by linarith) (by nlinarith), by nlinarith [norm_nonneg s]⟩
private lemma halfMinusNatReGap {s : ℂ} (k r : ℕ) (hs : s.re = 1 / 2 - (k : ℝ)) : (1 : ℝ) / 2 ≤
    |s.re + (r : ℝ)| := by
  rw [hs]
  rcases le_or_gt k r with hkr | hrk
  · have hge : (0 : ℝ) ≤ (r : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hkr)
    exact le_trans (by linarith) (le_abs_self _)
  · have hle : (r : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hrk
    exact le_trans (by linarith) (neg_le_abs _)
/-- Automatic dual non-polarity and exact Pochhammer identity $R_{\mathbb{C}}(s) = P_k(s)$ on
$\mathrm{Re}(s) = 1/2 - k$ ($k \in \mathbb{N}$). -/
theorem gammaRatioHalfMinusNatExact {s : ℂ} (k : ℕ) (hs : s.re = 1 / 2 - (k : ℝ)) :
    ArchimedeanDualNonPolarComplex s ∧ gammaRatioComplexNorm s = stirlingPochhammerNormSq s k :=
    by
  have hexact : ∀ m : ℕ, ∀ z : ℂ, z.re = 1 / 2 - (m : ℝ) → gammaRatioComplexNorm z =
    stirlingPochhammerNormSq z m := by
    intro m
    induction m with
    | zero =>
      intro z hz
      unfold stirlingPochhammerNormSq gammaRatioComplexNorm
      rw [Finset.range_zero, Finset.prod_empty]
      have hz0 : z.re = 1 / 2 := by simpa using hz
      have hnp : ArchimedeanNonPolarComplexGamma z := nonPolarOfHalfPlusInt 0 (by simp [hz0])
      rw [dualArgEqSelfOfReHalf hz0, div_self (Complex.Gamma_ne_zero hnp), norm_one]
    | succ m ih =>
      intro z hz
      have hnp : ArchimedeanNonPolarComplexGamma z := by
        apply nonPolarOfHalfPlusInt (-(m + 1 : ℤ))
        rw [hz]
        push_cast
        ring
      have hz1 : (z + 1).re = 1 / 2 - (m : ℝ) := by
        simp [hz]
        ring
      rw [(gammaRatioComplexStep hnp).2, ih (z + 1) hz1]
      unfold stirlingPochhammerNormSq
      rw [Finset.prod_range_succ', mul_comm]
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
      congr 1
      exact Finset.prod_congr rfl (fun r _ => by ring_nf)
  have hnp1 : ArchimedeanNonPolarComplexGamma s := by
    apply nonPolarOfHalfPlusInt (-(k : ℤ))
    rw [hs]
    push_cast
    ring
  have hnp2 : ArchimedeanNonPolarComplexGamma (archimedeanDualArg s) :=
    nonPolarOfHalfPlusInt (k : ℤ) (by
      simp [archimedeanDualArg, Complex.sub_re, Complex.conj_re, hs]
      ring)
  exact ⟨⟨hnp1, hnp2⟩, hexact k s hs⟩
/-- Explicit two-sided polynomial Stirling comparability on $\mathrm{Re}(s) = 1/2 - k$. -/
theorem stirlingHalfMinusNatBounds {s : ℂ} (k : ℕ) (hs : s.re = 1 / 2 - (k : ℝ)) (hnp :
    ArchimedeanDualNonPolarComplex s) : 0 < stirlingLowerConstNeg k ∧ stirlingLowerConstNeg k *
    (iwaniecShiftBase s 0) ^ (1 - 2 * s.re) ≤ gammaRatioComplexNorm s ∧ gammaRatioComplexNorm s
    ≤ stirlingUpperConstNeg k * (iwaniecShiftBase s 0) ^ (1 - 2 * s.re) := by
  have hunit : ‖Complex.Gamma s / Complex.Gamma s‖ = 1 := by
    rw [div_self (Complex.Gamma_ne_zero hnp.1), norm_one]
  have hexact := (gammaRatioHalfMinusNatExact k hs).2
  have hexp : 1 - 2 * s.re = ((2 * k : ℕ) : ℝ) := by
    rw [hs]
    push_cast
    ring
  rw [hexact, hexp, Real.rpow_natCast, pow_mul]
  have hcpos : 0 < stirlingLowerConstNeg k := Finset.prod_pos (fun r _ => by positivity)
  have hpow_prod : (iwaniecShiftBase s 0 ^ 2) ^ k = ∏ _r ∈ Finset.range k, (iwaniecShiftBase s
    0) ^ 2 := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hpow_prod, ← mul_one (stirlingPochhammerNormSq s k), ← hunit, hunit, mul_one]
  refine ⟨hcpos, ?_, ?_⟩
  · unfold stirlingLowerConstNeg stirlingPochhammerNormSq
    rw [← Finset.prod_mul_distrib]
    apply finsetProdLe _ _ _ (fun _ _ => by positivity)
    intro r _
    have hb := (shiftNormBoundsOfReGap r (halfMinusNatReGap k r hs)).1
    have hnonneg : 0 ≤ (2 * (r : ℝ) + 7)⁻¹ * iwaniecShiftBase s 0 :=
      mul_nonneg (by positivity) (le_of_lt (iwaniecShiftBasePos s 0))
    have hsq := pow_le_pow_left₀ hnonneg hb 2
    rwa [mul_pow, inv_pow] at hsq
  · unfold stirlingUpperConstNeg stirlingPochhammerNormSq
    rw [← Finset.prod_mul_distrib]
    apply finsetProdLe _ _ _ (fun _ _ => by positivity)
    intro r _
    have hb := (shiftNormBoundsOfReGap r (halfMinusNatReGap k r hs)).2
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
    rwa [mul_pow] at hsq
/-- Explicit two-sided polynomial Stirling comparability on $\mathrm{Re}(s) = 1/2 + k$. -/
theorem stirlingHalfPlusNatBounds {s : ℂ} (k : ℕ) (hs : s.re = 1 / 2 + (k : ℝ)) (hnp :
    ArchimedeanDualNonPolarComplex s) : 0 < stirlingLowerConstPos k ∧ stirlingLowerConstPos k *
    (iwaniecShiftBase s 0) ^ (1 - 2 * s.re) ≤ gammaRatioComplexNorm s ∧ gammaRatioComplexNorm s
    ≤ stirlingUpperConstPos k * (iwaniecShiftBase s 0) ^ (1 - 2 * s.re) := by
  have hw_re : (archimedeanDualArg s).re = 1 / 2 - (k : ℝ) := by
    simp [archimedeanDualArg, Complex.sub_re, Complex.conj_re, hs]
    ring
  have hw_np : ArchimedeanDualNonPolarComplex (archimedeanDualArg s) := ⟨hnp.2,
    (archimedeanDualArgInvolution s).symm ▸ hnp.1⟩
  have hw_bd := stirlingHalfMinusNatBounds k hw_re hw_np
  have hinv : gammaRatioComplexNorm s = (gammaRatioComplexNorm (archimedeanDualArg s))⁻¹ := by
    unfold gammaRatioComplexNorm
    rw [archimedeanDualArgInvolution, norm_div, norm_div, inv_div]
  have hw_norm_pos : 0 < gammaRatioComplexNorm (archimedeanDualArg s) := by
    unfold gammaRatioComplexNorm
    exact norm_pos_iff.mpr (div_ne_zero ((archimedeanDualArgInvolution s).symm ▸
      Complex.Gamma_ne_zero hnp.1) (Complex.Gamma_ne_zero hnp.2))
  have hu_pos : 0 < stirlingUpperConstNeg k := Finset.prod_pos (fun _ _ => by positivity)
  have hc_pos : 0 < stirlingLowerConstPos k := by
    unfold stirlingLowerConstPos
    positivity
  have hbs_cmp : (3 : ℝ) / 4 * iwaniecShiftBase s 0 ≤ iwaniecShiftBase (archimedeanDualArg s) 0
    ∧ iwaniecShiftBase (archimedeanDualArg s) 0 ≤ (4 : ℝ) / 3 * iwaniecShiftBase s 0 := by
    rw [iwaniecShiftBaseZeroShift, iwaniecShiftBaseZeroShift]
    have hnorm_eq : ‖archimedeanDualArg s‖ = ‖s - 1‖ := by
      have hc : archimedeanDualArg s = starRingEnd ℂ (1 - s) := by simp [archimedeanDualArg]
      rw [hc, Complex.norm_conj, norm_sub_rev]
    rw [hnorm_eq]
    have h1 : ‖s - 1‖ ≤ ‖s‖ + 1 := by simpa using norm_sub_le s (1 : ℂ)
    have h2 : ‖s‖ ≤ ‖s - 1‖ + 1 := by simpa using norm_add_le (s - 1) (1 : ℂ)
    exact ⟨by linarith [norm_nonneg s, norm_nonneg (s - 1)],
      by linarith [norm_nonneg s, norm_nonneg (s - 1)]⟩
  have hexp_s : 1 - 2 * s.re = -((2 * k : ℕ) : ℝ) := by
    rw [hs]
    push_cast
    ring
  have hexp_w : 1 - 2 * (archimedeanDualArg s).re = ((2 * k : ℕ) : ℝ) := by
    rw [hw_re]
    push_cast
    ring
  rw [hexp_w, Real.rpow_natCast] at hw_bd
  rw [hexp_s, Real.rpow_neg (le_of_lt (iwaniecShiftBasePos s 0)), Real.rpow_natCast, hinv]
  refine ⟨hc_pos, ?_, ?_⟩
  · have hw_upp : gammaRatioComplexNorm (archimedeanDualArg s) ≤ stirlingUpperConstNeg k * ((4 :
        ℝ) / 3 * iwaniecShiftBase s 0) ^ (2 * k) :=
      le_trans hw_bd.2.2 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt
        (iwaniecShiftBasePos _ 0)) hbs_cmp.2 (2 * k)) (le_of_lt hu_pos))
    have hinv_le := (inv_le_inv₀
      (mul_pos hu_pos (pow_pos (mul_pos (by norm_num) (iwaniecShiftBasePos s 0)) (2 * k)))
      hw_norm_pos).mpr hw_upp
    have heq : stirlingLowerConstPos k * (iwaniecShiftBase s 0 ^ (2 * k))⁻¹ =
      (stirlingUpperConstNeg k * ((4 : ℝ) / 3 * iwaniecShiftBase s 0) ^ (2 * k))⁻¹ := by
      unfold stirlingLowerConstPos
      rw [mul_pow, mul_inv, mul_inv, ← inv_pow, ← inv_pow]
      have h34 : ((4 : ℝ) / 3)⁻¹ = (3 : ℝ) / 4 := by norm_num
      rw [h34]
      ring
    exact heq.symm ▸ hinv_le
  · have hw_low : stirlingLowerConstNeg k * ((3 : ℝ) / 4 * iwaniecShiftBase s 0) ^ (2 * k) ≤
        gammaRatioComplexNorm (archimedeanDualArg s) :=
      le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (le_of_lt (mul_pos (by norm_num) (iwaniecShiftBasePos s 0)))
          hbs_cmp.1 (2 * k))
        (le_of_lt hw_bd.1)) hw_bd.2.1
    have hinv_ge := (inv_le_inv₀ hw_norm_pos
      (mul_pos hw_bd.1
        (pow_pos (mul_pos (by norm_num) (iwaniecShiftBasePos s 0)) (2 * k)))).mpr hw_low
    have heq : (stirlingLowerConstNeg k * ((3 : ℝ) / 4 * iwaniecShiftBase s 0) ^ (2 * k))⁻¹ =
      stirlingUpperConstPos k * (iwaniecShiftBase s 0 ^ (2 * k))⁻¹ := by
      unfold stirlingUpperConstPos
      rw [mul_pow, mul_inv, mul_inv, ← inv_pow, ← inv_pow]
      have h43 : ((3 : ℝ) / 4)⁻¹ = (4 : ℝ) / 3 := by norm_num
      rw [h43]
      ring
    exact heq ▸ hinv_ge
/-- Step-$2$ real-place non-polarity and two-sided Stirling comparability on $\mathrm{Re}(s) = 1/2
- 2 k$ ($k \in \mathbb{N}$). -/
theorem stirlingRealEvenHalfBounds {s : ℂ} (k : ℕ) (hs : s.re = 1 / 2 - 2 * (k : ℝ)) :
    ArchimedeanDualNonPolarLocal 1 s ∧ ((4 * Real.pi ^ 2) ^ k)⁻¹ * (∏ r ∈ Finset.range (2 * k),
    (2 * (r : ℝ) + 7)⁻¹) * (iwaniecShiftBase s 0) ^ (1 / 2 - s.re) ≤ gammaRatioLocalNorm 1 s ∧
    gammaRatioLocalNorm 1 s ≤ ((4 * Real.pi ^ 2) ^ k)⁻¹ * (∏ r ∈ Finset.range (2 * k), ((r : ℝ)
    + 1)) * (iwaniecShiftBase s 0) ^ (1 / 2 - s.re) := by
  have hreal_np : ∀ w : ℂ, ∀ m : ℤ, w.re = 1 / 2 + (m : ℝ) → ArchimedeanNonPolarRealGamma w := by
    intro w m hw n hn
    have hre : (w / 2).re = -(n : ℝ) := by simp [hn]
    have hw2 : (w / 2).re = w.re / 2 := by simp
    rw [hw2, hw] at hre
    have hodd : (2 * m + 1 : ℤ) = (-4 * (n : ℤ) : ℤ) := by
      exact_mod_cast (by linarith : (2 : ℝ) * (m : ℝ) + 1 = -4 * (n : ℝ))
    omega
  have hexact_gen : ∀ m : ℕ, ∀ z : ℂ, z.re = 1 / 2 - 2 * (m : ℝ) → gammaRatioLocalNorm 1 z = ((4
    * Real.pi ^ 2) ^ m)⁻¹ * ∏ r ∈ Finset.range (2 * m), ‖z + (r : ℂ)‖ := by
    intro m
    induction m with
    | zero =>
      intro z hz
      simp only [pow_zero, inv_one, Nat.mul_zero, Finset.range_zero, Finset.prod_empty, mul_one]
      have hz0 : z.re = 1 / 2 := by linarith
      have hr0 : ArchimedeanNonPolarRealGamma z := hreal_np z 0 (by simp [hz0])
      unfold gammaRatioLocalNorm
      rw [dualArgEqSelfOfReHalf hz0, archimedeanGammaLocalOne, div_self ((archimedeanGammaNeZero
        (d := 1)).2.1 hr0), norm_one]
    | succ m ih =>
      intro z hz
      have hnp_z : ArchimedeanNonPolarRealGamma z := by
        apply hreal_np z (-(2 * (m + 1) : ℤ))
        rw [hz]
        push_cast
        ring
      have hz1_ne : z + 1 ≠ 0 := by
        intro h0
        have hre0 : (z + 1).re = 0 := by simp [h0]
        simp only [Complex.add_re, Complex.one_re, hz, Nat.cast_add, Nat.cast_one] at hre0
        have hodd : (3 - 4 * (m + 1 : ℤ) : ℤ) = 0 := by
          exact_mod_cast (by linarith : (3 : ℝ) - 4 * ((m : ℝ) + 1) = 0)
        omega
      have hz2 : (z + 2).re = 1 / 2 - 2 * (m : ℝ) := by
        simp [hz]
        ring
      rw [((gammaRatioLocalScaling z).2 hnp_z hz1_ne).2, ih (z + 2) hz2]
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.prod_range_succ',
        Finset.prod_range_succ']
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one, zero_add]
      rw [show (∏ r ∈ Finset.range (2 * m), ‖z + 2 + (r : ℂ)‖) =
          ∏ r ∈ Finset.range (2 * m), ‖z + ((r : ℂ) + 1 + 1)‖ from
        Finset.prod_congr rfl (fun r _ => by ring_nf), pow_succ]
      have h4pi : 4 * Real.pi ^ 2 ≠ 0 := by positivity
      have h4pim : (4 * Real.pi ^ 2) ^ m ≠ 0 := pow_ne_zero m h4pi
      field_simp [h4pi, h4pim]
      ring
  have hs_cast : s.re = 1 / 2 - ((2 * k : ℕ) : ℝ) := by
    rw [hs]
    push_cast
    ring
  have hnp1 : ArchimedeanNonPolarRealGamma s := by
    apply hreal_np s (-(2 * k : ℤ))
    rw [hs]
    push_cast
    ring
  have hnp2 : ArchimedeanNonPolarRealGamma (archimedeanDualArg s) := by
    apply hreal_np (archimedeanDualArg s) (2 * k : ℤ)
    simp [archimedeanDualArg, Complex.sub_re, Complex.conj_re, hs]
    ring
  have hexp : 1 / 2 - s.re = ((2 * k : ℕ) : ℝ) := by linarith [hs_cast]
  rw [hexact_gen k s hs, hexp, Real.rpow_natCast,
    show iwaniecShiftBase s 0 ^ (2 * k) = ∏ _r ∈ Finset.range (2 * k), iwaniecShiftBase s 0 by
      rw [Finset.prod_const, Finset.card_range]]
  refine ⟨⟨Or.inl ⟨rfl, hnp1⟩, Or.inl ⟨rfl, hnp2⟩⟩, ?_, ?_⟩
  · rw [mul_assoc, ← Finset.prod_mul_distrib]
    exact mul_le_mul_of_nonneg_left (finsetProdLe _ _ _
      (fun r _ => mul_nonneg (by positivity) (le_of_lt (iwaniecShiftBasePos s 0)))
      (fun r _ => (shiftNormBoundsOfReGap r (halfMinusNatReGap (2 * k) r hs_cast)).1))
      (by positivity)
  · rw [mul_assoc, ← Finset.prod_mul_distrib]
    exact mul_le_mul_of_nonneg_left (finsetProdLe _ _ _ (fun _ _ => norm_nonneg _)
      (fun r _ => (shiftNormBoundsOfReGap r (halfMinusNatReGap (2 * k) r hs_cast)).2))
      (by positivity)

/-! ### 6. Global Vertical-Line Stirling Envelope Propagation -/
/-- Local vertical-line Stirling comparability at $(\sigma, t)$ with explicit dual non-polarity.
-/
def ArchimedeanStirlingLocal (d : ℕ) (σ : ℝ) (μ : ℂ) (A B : ℝ) (t : ℝ) : Prop := 0 < A ∧
  ArchimedeanDualNonPolarLocal d ((σ : ℂ) + (t : ℂ) * Complex.I + μ) ∧ A * (iwaniecShiftBase ((σ :
  ℂ) + (t : ℂ) * Complex.I) μ) ^ ((d : ℝ) * (1 / 2 - σ)) ≤ gammaRatioLocalNorm d ((σ : ℂ) + (t :
  ℂ) * Complex.I + μ) ∧ gammaRatioLocalNorm d ((σ : ℂ) + (t : ℂ) * Complex.I + μ) ≤ B *
  (iwaniecShiftBase ((σ : ℂ) + (t : ℂ) * Complex.I) μ) ^ ((d : ℝ) * (1 / 2 - σ))
/-- Global $\mathrm{GL}_m \times \mathrm{GL}_n$ archimedean Gamma-ratio modulus product over all
infinite places $v \mid \infty$ of a number field $F$ on $\mathrm{Re}(s) = \sigma$. -/
def archimedeanNFGammaRatioProd {F : Type*} [Field F] [NumberField F] {m n : ℕ} (σ t : ℝ) (μ :
  NumberField.InfinitePlace F → Fin (m * n) → ℂ) : ℝ := ∏ v : NumberField.InfinitePlace F, ∏ j :
  Fin (m * n), ‖archimedeanGammaLocal v.mult ((1 : ℂ) - (σ : ℂ) + (t : ℂ) * Complex.I -
  starRingEnd ℂ (μ v j)) / archimedeanGammaLocal v.mult ((σ : ℂ) + (t : ℂ) * Complex.I + μ v j)‖
/-- Global archimedean Gamma-ratio modulus product across an `ArchimedeanPlaceSchedule`. -/
def archimedeanSchedGammaProd (σ t : ℝ) (S : ArchimedeanPlaceSchedule) : ℝ := (S.places.map (fun P
  => (P.spectralShifts.map (fun μ => gammaRatioLocalNorm P.localDeg ((σ : ℂ) + (t : ℂ) * Complex.I
  + μ))).prod)).prod
private lemma finsetProdRpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (e : ℝ) (hf : ∀ i ∈ s, 0 ≤ f
    i) : (∏ i ∈ s, f i) ^ e = ∏ i ∈ s, (f i) ^ e := by
  classical
  induction s using Finset.induction with
  | empty => simp [Real.one_rpow]
  | insert a u ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow]
    · rw [ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]
    · exact hf a (Finset.mem_insert_self a u)
    · exact Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
private lemma listProdRpow {L : List ℝ} (e : ℝ) (hL : ∀ x ∈ L, 0 ≤ x) : L.prod ^ e = (L.map (fun
    x => x ^ e)).prod := by
  induction L with
  | nil => simp [Real.one_rpow]
  | cons a tl ih =>
    simp only [List.prod_cons, List.map_cons]
    have ha : 0 ≤ a := hL a List.mem_cons_self
    have htl : ∀ x ∈ tl, 0 ≤ x := fun x hx => hL x (List.mem_cons_of_mem a hx)
    rw [Real.mul_rpow ha (List.prod_nonneg htl), ih htl]
/-- Global $\mathrm{GL}_m \times \mathrm{GL}_n$ vertical-line Stirling envelope propagation over
an arbitrary algebraic number field $F$. -/
theorem stirlingNFEnvelopeProp {F : Type*} [Field F] [NumberField F] {m n : ℕ} (hm : 2 ≤ m) (hn
    : 2 ≤ n) (σ t : ℝ) (μ : NumberField.InfinitePlace F → Fin (m * n) → ℂ) (A B :
    NumberField.InfinitePlace F → Fin (m * n) → ℝ) (hloc : ∀ v : NumberField.InfinitePlace F, ∀
    j : Fin (m * n), ArchimedeanStirlingLocal v.mult σ (μ v j) (A v j) (B v j) t) : 0 < (∏ v :
    NumberField.InfinitePlace F, ∏ j : Fin (m * n), A v j) ∧ (∏ v : NumberField.InfinitePlace F,
    ∏ j : Fin (m * n), A v j) * (archimedeanNFConductor ((σ : ℂ) + (t : ℂ) * Complex.I) μ) ^ (1
    / 2 - σ) ≤ archimedeanNFGammaRatioProd σ t μ ∧ archimedeanNFGammaRatioProd σ t μ ≤ (∏ v :
    NumberField.InfinitePlace F, ∏ j : Fin (m * n), B v j) * (archimedeanNFConductor ((σ : ℂ) +
    (t : ℂ) * Complex.I) μ) ^ (1 / 2 - σ) := by
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have h81 : 81 ≤ archimedeanNFConductor s μ := (archimedeanNFConductorBounds hm hn s μ).2.1
  have hApos : 0 < ∏ v : NumberField.InfinitePlace F, ∏ j : Fin (m * n), A v j :=
    pos_of_mul_pos_left
      (mul_pos (Finset.prod_pos (fun v _ => Finset.prod_pos (fun j _ => (hloc v j).1)))
        (by linarith [h81] : 0 < archimedeanNFConductor s μ))
      (by linarith [h81])
  have hcond_rpow : (archimedeanNFConductor s μ) ^ (1 / 2 - σ) = ∏ v : NumberField.InfinitePlace
    F, ∏ j : Fin (m * n), (iwaniecShiftBase s (μ v j)) ^ ((v.mult : ℝ) * (1 / 2 - σ)) := by
    unfold archimedeanNFConductor archimedeanNFLocalConductor
    rw [finsetProdRpow _ _ _ (fun v _ => Finset.prod_nonneg (fun j _ => le_of_lt (pow_pos
      (iwaniecShiftBasePos s (μ v j)) v.mult)))]
    apply Finset.prod_congr rfl
    intro v _
    rw [finsetProdRpow _ _ _ (fun j _ => le_of_lt (pow_pos (iwaniecShiftBasePos s (μ v j))
      v.mult))]
    exact Finset.prod_congr rfl (fun j _ => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt (iwaniecShiftBasePos s (μ v j)))])
  have hprod_eq : archimedeanNFGammaRatioProd σ t μ = ∏ v : NumberField.InfinitePlace F, ∏ j : Fin
    (m * n), gammaRatioLocalNorm v.mult (s + μ v j) :=
    Finset.prod_congr rfl (fun _ _ =>
      Finset.prod_congr rfl (fun _ _ => by
        unfold gammaRatioLocalNorm
        rw [archimedeanDualArgVertical]))
  rw [hcond_rpow, hprod_eq]
  refine ⟨hApos, ?_, ?_⟩
  · rw [← Finset.prod_mul_distrib]
    apply finsetProdLe
    · intro v _
      exact mul_nonneg (Finset.prod_nonneg (fun j _ => le_of_lt (hloc v j).1))
        (Finset.prod_nonneg (fun j _ => le_of_lt (Real.rpow_pos_of_pos (iwaniecShiftBasePos s (μ v
          j)) _)))
    · intro v _
      rw [← Finset.prod_mul_distrib]
      exact finsetProdLe _ _ _
        (fun j _ => mul_nonneg (le_of_lt (hloc v j).1) (le_of_lt (Real.rpow_pos_of_pos
          (iwaniecShiftBasePos s (μ v j)) _)))
        (fun j _ => (hloc v j).2.2.1)
  · rw [← Finset.prod_mul_distrib]
    exact finsetProdLe _ _ _ (fun _ _ => Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      (fun v _ => by
        rw [← Finset.prod_mul_distrib]
        exact finsetProdLe _ _ _ (fun _ _ => norm_nonneg _) (fun j _ => (hloc v j).2.2.2))
/-- Schedule vertical-line Stirling envelope propagation with uniform local constants $(A, B)$. -/
theorem stirlingSchedEnvelopeProp {S : ArchimedeanPlaceSchedule} (hS : ArchimedeanDegreeSchedule
    S) (σ t A B : ℝ) (hA : 0 < A) (hloc : ∀ P ∈ S.places, ∀ μ ∈ P.spectralShifts,
    ArchimedeanStirlingLocal P.localDeg σ μ A B t) : A ^ (S.places.length * (S.globalLeftRank *
    S.globalRightRank)) * (iwaniecGlobalConductor ((σ : ℂ) + (t : ℂ) * Complex.I) S) ^ (1 / 2 -
    σ) ≤ archimedeanSchedGammaProd σ t S ∧ archimedeanSchedGammaProd σ t S ≤ B ^
    (S.places.length * (S.globalLeftRank * S.globalRightRank)) * (iwaniecGlobalConductor ((σ :
    ℂ) + (t : ℂ) * Complex.I) S) ^ (1 / 2 - σ) := by
  let s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  let N : ℕ := S.globalLeftRank * S.globalRightRank
  let gP : ArchimedeanPlaceFactor → ℝ := fun P => (P.spectralShifts.map (fun μ =>
    gammaRatioLocalNorm P.localDeg (s + μ))).prod
  let cP : ArchimedeanPlaceFactor → ℝ := fun P => (iwaniecLocalConductor s P) ^ (1 / 2 - σ)
  have hP_bd : ∀ P ∈ S.places, cP P ≤ (A ^ N)⁻¹ * gP P ∧ gP P ≤ B ^ N * cP P := by
    intro P hP
    have hPm := hS.2.2.2.2 P hP
    have hPlen : P.spectralShifts.length = N := by
      dsimp [N]
      rw [hPm.1.2.2.2, hPm.2.1, hPm.2.2]
    have hcp : cP P = (P.spectralShifts.map (fun μ => (iwaniecShiftBase s μ) ^ ((P.localDeg : ℝ)
      * (1 / 2 - σ)))).prod := by
      dsimp [cP, iwaniecLocalConductor]
      rw [listProdRpow (1 / 2 - σ) (fun x hx => by
        rcases List.mem_map.mp hx with ⟨μ, _, rfl⟩
        exact le_of_lt (pow_pos (iwaniecShiftBasePos s μ) P.localDeg)), List.map_map]
      exact congrArg List.prod (List.map_congr_left (fun μ _ => by
        rw [Function.comp_apply, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt
          (iwaniecShiftBasePos s μ))]))
    rw [hcp, ← hPlen]
    refine ⟨?_, listMapProdScaleLe P.spectralShifts _ _ B (fun _ _ => norm_nonneg _) (fun μ hμ =>
      (hloc P hP μ hμ).2.2.2)⟩
    rw [← inv_pow]
    exact listMapProdScaleLe P.spectralShifts
      (fun μ => (iwaniecShiftBase s μ) ^ ((P.localDeg : ℝ) * (1 / 2 - σ)))
      (fun μ => gammaRatioLocalNorm P.localDeg (s + μ)) A⁻¹
      (fun μ _ => le_of_lt (Real.rpow_pos_of_pos (iwaniecShiftBasePos s μ) _))
      (fun μ hμ => by
        calc (iwaniecShiftBase s μ) ^ ((P.localDeg : ℝ) * (1 / 2 - σ))
          _ = A⁻¹ * (A * (iwaniecShiftBase s μ) ^ ((P.localDeg : ℝ) * (1 / 2 - σ))) :=
              (inv_mul_cancel_left₀ (ne_of_gt hA) _).symm
          _ ≤ A⁻¹ * gammaRatioLocalNorm P.localDeg (s + μ) :=
              mul_le_mul_of_nonneg_left (hloc P hP μ hμ).2.2.1 (inv_nonneg.mpr (le_of_lt hA)))
  have hg_cond : (iwaniecGlobalConductor s S) ^ (1 / 2 - σ) = (S.places.map cP).prod := by
    unfold iwaniecGlobalConductor
    rw [listProdRpow (1 / 2 - σ) (fun x hx => by
      rcases List.mem_map.mp hx with ⟨P, _, rfl⟩
      exact le_of_lt (iwaniecLocalConductorPos s P)), List.map_map]
    rfl
  change A ^ (S.places.length * N) * (iwaniecGlobalConductor s S) ^ (1 / 2 - σ) ≤ (S.places.map
    gP).prod ∧ (S.places.map gP).prod ≤ B ^ (S.places.length * N) * (iwaniecGlobalConductor s S) ^
    (1 / 2 - σ)
  rw [hg_cond, mul_comm S.places.length N, pow_mul A N S.places.length, pow_mul B N S.places.length]
  refine ⟨?_, listMapProdScaleLe S.places gP cP (B ^ N)
    (fun P _ => List.prod_nonneg (fun x hx => by
      rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
      exact norm_nonneg _))
    (fun P hP => (hP_bd P hP).2)⟩
  have hrev := listMapProdScaleLe S.places cP gP ((A ^ N)⁻¹) (fun P _ => le_of_lt
    (Real.rpow_pos_of_pos (iwaniecLocalConductorPos s P) _)) (fun P hP => (hP_bd P hP).1)
  have hAp : 0 < (A ^ N) ^ S.places.length := pow_pos (pow_pos hA N) S.places.length
  rw [inv_pow] at hrev
  calc (A ^ N) ^ S.places.length * (S.places.map cP).prod
    _ ≤ (A ^ N) ^ S.places.length * (((A ^ N) ^ S.places.length)⁻¹ * (S.places.map gP).prod) :=
        mul_le_mul_of_nonneg_left hrev (le_of_lt hAp)
    _ = (S.places.map gP).prod := mul_inv_cancel_left₀ (ne_of_gt hAp) _
/-- Unconditional critical-line local Stirling comparability (`A = B = 1`). -/
theorem stirlingLocalCriticalLine {d : ℕ} {μ : ℂ} (t : ℝ) (hμ : μ.re = 0) (hnp :
    ArchimedeanNonPolarLocalGamma d (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I + μ)) :
    ArchimedeanStirlingLocal d (1 / 2) μ 1 1 t := by
  let s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = 1 / 2 := by simp [s]
  have hre : (s + μ).re = 1 / 2 := by simp [hs_re, hμ]
  have hdual : archimedeanDualArg (s + μ) = s + μ := dualArgEqSelfOfReHalf hre
  have hc_np : ArchimedeanNonPolarComplexGamma (s + μ) := nonPolarOfHalfPlusInt 0 (by simp [hre])
  have hu := gammaRatioCriticalUnitary hs_re hμ hnp hc_np
  refine ⟨by norm_num, ⟨hnp, hdual.symm ▸ hnp⟩, ?_, ?_⟩
  · unfold gammaRatioLocalNorm
    rw [hu.2.2.1, sub_self, mul_zero, Real.rpow_zero, mul_one]
  · unfold gammaRatioLocalNorm
    rw [hu.2.2.1, sub_self, mul_zero, Real.rpow_zero, mul_one]
/-- Unconditional local Stirling bounds for complex places ($d = 2$) on $\sigma = 1/2 \mp k$. -/
theorem stirlingLocalComplexHalfLines {μ : ℂ} (k : ℕ) (t : ℝ) (hμ : μ.re = 0) :
    ArchimedeanStirlingLocal 2 (1 / 2 - (k : ℝ)) μ ((2 * Real.pi) ^ (-(2 * (k : ℤ))) *
    stirlingLowerConstNeg k) ((2 * Real.pi) ^ (-(2 * (k : ℤ))) * stirlingUpperConstNeg k) t ∧
    ArchimedeanStirlingLocal 2 (1 / 2 + (k : ℝ)) μ ((2 * Real.pi) ^ (2 * (k : ℤ)) *
    stirlingLowerConstPos k) ((2 * Real.pi) ^ (2 * (k : ℤ)) * stirlingUpperConstPos k) t := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  refine ⟨?_, ?_⟩
  · let z : ℂ := ((1 / 2 - (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I + μ
    have hz_re : z.re = 1 / 2 - (k : ℝ) := by simp [z, hμ]
    have hnp_c := (gammaRatioHalfMinusNatExact k hz_re).1
    have hbd := stirlingHalfMinusNatBounds k hz_re hnp_c
    have hsc := (gammaRatioLocalScaling z).1 hnp_c.1
    have hexp1 : 2 * z.re - 1 = -(2 * (k : ℝ)) := by linarith [hz_re]
    have hzpow : (2 * Real.pi) ^ (-(2 * (k : ℤ))) = (2 * Real.pi) ^ (-(2 * (k : ℝ))) := by
      rw [← Real.rpow_intCast]
      push_cast
      rfl
    have hexp2 : ((2 : ℕ) : ℝ) * (1 / 2 - (1 / 2 - (k : ℝ))) = 1 - 2 * z.re := by
      linarith [hz_re, (by norm_num : ((2 : ℕ) : ℝ) = 2)]
    have hbs_eq : iwaniecShiftBase (((1 / 2 - (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) μ =
      iwaniecShiftBase z 0 := by
      simp [iwaniecShiftBase, z]
    refine ⟨mul_pos (zpow_pos h2pi _) hbd.1, ⟨Or.inr ⟨rfl, hnp_c.1⟩, Or.inr ⟨rfl, hnp_c.2⟩⟩, ?_,
      ?_⟩
    · rw [show ((1 / 2 - (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I + μ = z from rfl, hsc, hexp1,
        hzpow, hbs_eq, hexp2, mul_assoc]
      exact mul_le_mul_of_nonneg_left hbd.2.1 (le_of_lt (Real.rpow_pos_of_pos h2pi _))
    · rw [show ((1 / 2 - (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I + μ = z from rfl, hsc, hexp1,
        hzpow, hbs_eq, hexp2, mul_assoc]
      exact mul_le_mul_of_nonneg_left hbd.2.2 (le_of_lt (Real.rpow_pos_of_pos h2pi _))
  · let z : ℂ := ((1 / 2 + (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I + μ
    have hz_re : z.re = 1 / 2 + (k : ℝ) := by simp [z, hμ]
    have hnp1 : ArchimedeanNonPolarComplexGamma z := nonPolarOfHalfPlusInt (k : ℤ) (by simp [hz_re])
    have hnp2 : ArchimedeanNonPolarComplexGamma (archimedeanDualArg z) := by
      apply nonPolarOfHalfPlusInt (-(k : ℤ))
      simp [archimedeanDualArg, Complex.sub_re, Complex.conj_re, hz_re]
      ring
    have hbd := stirlingHalfPlusNatBounds k hz_re ⟨hnp1, hnp2⟩
    have hsc := (gammaRatioLocalScaling z).1 hnp1
    have hexp1 : 2 * z.re - 1 = 2 * (k : ℝ) := by linarith [hz_re]
    have hzpow : (2 * Real.pi) ^ (2 * (k : ℤ)) = (2 * Real.pi) ^ (2 * (k : ℝ)) := by
      rw [← Real.rpow_intCast]
      push_cast
      rfl
    have hexp2 : ((2 : ℕ) : ℝ) * (1 / 2 - (1 / 2 + (k : ℝ))) = 1 - 2 * z.re := by
      linarith [hz_re, (by norm_num : ((2 : ℕ) : ℝ) = 2)]
    have hbs_eq : iwaniecShiftBase (((1 / 2 + (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) μ =
      iwaniecShiftBase z 0 := by
      simp [iwaniecShiftBase, z]
    refine ⟨mul_pos (zpow_pos h2pi _) hbd.1, ⟨Or.inr ⟨rfl, hnp1⟩, Or.inr ⟨rfl, hnp2⟩⟩, ?_, ?_⟩
    · rw [show ((1 / 2 + (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I + μ = z from rfl, hsc, hexp1,
        hzpow, hbs_eq, hexp2, mul_assoc]
      exact mul_le_mul_of_nonneg_left hbd.2.1 (le_of_lt (Real.rpow_pos_of_pos h2pi _))
    · rw [show ((1 / 2 + (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I + μ = z from rfl, hsc, hexp1,
        hzpow, hbs_eq, hexp2, mul_assoc]
      exact mul_le_mul_of_nonneg_left hbd.2.2 (le_of_lt (Real.rpow_pos_of_pos h2pi _))
/-- Unconditional local Stirling bounds for real places ($d = 1$) on $\sigma = 1/2 - 2 k$. -/
theorem stirlingLocalRealHalfLines {μ : ℂ} (k : ℕ) (t : ℝ) (hμ : μ.re = 0) :
    ArchimedeanStirlingLocal 1 (1 / 2 - 2 * (k : ℝ)) μ (((4 * Real.pi ^ 2) ^ k)⁻¹ * ∏ r ∈
    Finset.range (2 * k), (2 * (r : ℝ) + 7)⁻¹) (((4 * Real.pi ^ 2) ^ k)⁻¹ * ∏ r ∈ Finset.range
    (2 * k), ((r : ℝ) + 1)) t := by
  let z : ℂ := ((1 / 2 - 2 * (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I + μ
  have hz_re : z.re = 1 / 2 - 2 * (k : ℝ) := by simp [z, hμ]
  have hbd := stirlingRealEvenHalfBounds k hz_re
  have hApos : 0 < ((4 * Real.pi ^ 2) ^ k)⁻¹ * ∏ r ∈ Finset.range (2 * k), (2 * (r : ℝ) + 7)⁻¹ :=
    mul_pos (by positivity) (Finset.prod_pos (fun _ _ => by positivity))
  have hbs_eq : iwaniecShiftBase (((1 / 2 - 2 * (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I) μ =
    iwaniecShiftBase z 0 := by
    simp [iwaniecShiftBase, z]
  have hexp : ((1 : ℕ) : ℝ) * (1 / 2 - (1 / 2 - 2 * (k : ℝ))) = 1 / 2 - z.re := by
    rw [hz_re]
    push_cast
    ring
  refine ⟨hApos, hbd.1, ?_, ?_⟩
  · rw [show ((1 / 2 - 2 * (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I + μ = z from rfl, hbs_eq, hexp]
    exact hbd.2.1
  · rw [show ((1 / 2 - 2 * (k : ℝ) : ℝ) : ℂ) + (t : ℂ) * Complex.I + μ = z from rfl, hbs_eq, hexp]
    exact hbd.2.2

/-! ### 7. Closed Ground Producers, Ground Verifications, and Sharpness -/
/-- Local place producer 1: real place ($d_v = 1$) for $\mathrm{GL}_2 \times \mathrm{GL}_2$. -/
def localPlaceRealGL2x2 : ArchimedeanPlaceFactor :=
  ⟨1, 2, 2, [Complex.I, -Complex.I, 2 * Complex.I, -2 * Complex.I]⟩
/-- Local place producer 2: complex place ($d_v = 2$) for $\mathrm{GL}_2 \times \mathrm{GL}_3$. -/
def localPlaceComplexGL2x3 : ArchimedeanPlaceFactor :=
  ⟨2, 2, 3, [0, Complex.I, -Complex.I, 2 * Complex.I, -2 * Complex.I, 3 * Complex.I]⟩
/-- Local place producer 3: real place ($d_v = 1$) for $\mathrm{GL}_3 \times \mathrm{GL}_3$. -/
def localPlaceRealCubicGL3x3 : ArchimedeanPlaceFactor :=
  ⟨1, 3, 3, [0, Complex.I, -Complex.I, 2 * Complex.I, -2 * Complex.I, 3 * Complex.I,
    -3 * Complex.I, 4 * Complex.I, -4 * Complex.I]⟩
/-- Local place producer 4: complex place ($d_v = 2$) for $\mathrm{GL}_3 \times \mathrm{GL}_3$. -/
def localPlaceComplexCubicGL3x3 : ArchimedeanPlaceFactor :=
  ⟨2, 3, 3, [0, Complex.I, -Complex.I, 2 * Complex.I, -2 * Complex.I, 5 * Complex.I,
    -5 * Complex.I, 6 * Complex.I, -6 * Complex.I]⟩
/-- Sharpness producer 5: degenerate rank-one local place ($m = 1 < 2$, $n = 2$, $d_v = 1$). -/
def localPlaceRankOneSharp : ArchimedeanPlaceFactor := ⟨1, 1, 2, [0, Complex.I]⟩
/-- Global schedule producer 1: $\mathrm{GL}_2 \times \mathrm{GL}_2$ over $\mathbb{Q}$. -/
def archimedeanSchedRatGL2x2 : ArchimedeanPlaceSchedule := ⟨1, 2, 2, [localPlaceRealGL2x2]⟩
/-- Global schedule producer 2: $\mathrm{GL}_2 \times \mathrm{GL}_3$ over $\mathbb{Q}(i)$. -/
def archimedeanSchedGaussGL2x3 : ArchimedeanPlaceSchedule := ⟨2, 2, 3, [localPlaceComplexGL2x3]⟩
/-- Global schedule producer 3: $\mathrm{GL}_3 \times \mathrm{GL}_3$ over a $(1, 1)$ cubic field.
-/
def archimedeanSchedCubicGL3x3 : ArchimedeanPlaceSchedule :=
  ⟨3, 3, 3, [localPlaceRealCubicGL3x3, localPlaceComplexCubicGL3x3]⟩
/-- Sharpness schedule producer 4: degenerate $m = 1$ schedule over $\mathbb{Q}$. -/
def archimedeanSchedRankOneSharp : ArchimedeanPlaceSchedule := ⟨1, 1, 2, [localPlaceRankOneSharp]⟩
/-- Closed ground verification of rank admissibility, rank matching, and imaginary shifts. -/
theorem localPlaceGroundValid : ArchimedeanImaginaryPlace localPlaceRealGL2x2 ∧
    ArchimedeanPlaceMatchesRanks 2 3 localPlaceComplexGL2x3 ∧ ArchimedeanRankPlace
    localPlaceRealCubicGL3x3 ∧ ArchimedeanImaginaryPlace localPlaceComplexCubicGL3x3 ∧
    localPlaceRealGL2x2.localDeg < localPlaceComplexGL2x3.localDeg := by
  simp [ArchimedeanImaginaryPlace, ArchimedeanPlaceMatchesRanks, ArchimedeanRankPlace,
    localPlaceRealGL2x2, localPlaceComplexGL2x3, localPlaceRealCubicGL3x3,
    localPlaceComplexCubicGL3x3]
/-- Closed ground verification of global degree consistency and uniform $81$ / $\log > 1$ bounds.
-/
theorem archimedeanSchedGroundValid : ArchimedeanDegreeSchedule archimedeanSchedRatGL2x2 ∧
    ArchimedeanDegreeSchedule archimedeanSchedGaussGL2x3 ∧ ArchimedeanDegreeSchedule
    archimedeanSchedCubicGL3x3 ∧ 81 ≤ iwaniecGlobalConductor 0 archimedeanSchedCubicGL3x3 ∧ 1 <
    Real.log (iwaniecGlobalConductor 0 archimedeanSchedGaussGL2x3) := by
  have hs1 : ArchimedeanDegreeSchedule archimedeanSchedRatGL2x2 := by
    simp [ArchimedeanDegreeSchedule, archimedeanSchedDegSum, archimedeanSchedRatGL2x2,
      ArchimedeanPlaceMatchesRanks, ArchimedeanRankPlace, localPlaceRealGL2x2]
  have hs2 : ArchimedeanDegreeSchedule archimedeanSchedGaussGL2x3 := by
    simp [ArchimedeanDegreeSchedule, archimedeanSchedDegSum, archimedeanSchedGaussGL2x3,
      ArchimedeanPlaceMatchesRanks, ArchimedeanRankPlace, localPlaceComplexGL2x3]
  have hs3 : ArchimedeanDegreeSchedule archimedeanSchedCubicGL3x3 := by
    simp [ArchimedeanDegreeSchedule, archimedeanSchedDegSum, archimedeanSchedCubicGL3x3,
      ArchimedeanPlaceMatchesRanks, ArchimedeanRankPlace, localPlaceRealCubicGL3x3,
      localPlaceComplexCubicGL3x3]
  exact ⟨hs1, hs2, hs3, (iwaniecGlobalConductorGe81 hs3 0).1, (iwaniecGlobalConductorGe81 hs2
    0).2⟩
/-- Closed ground verification of single and dual non-polar Gamma guards. -/
theorem archimedeanNonPolarGround : ArchimedeanNonPolarComplexGamma ((1 : ℂ) / 2 + Complex.I) ∧
    ArchimedeanNonPolarRealGamma ((1 : ℂ) / 2 + Complex.I) ∧ ArchimedeanNonPolarLocalGamma 1
    (-((3 : ℂ) / 2) + Complex.I) ∧ ArchimedeanDualNonPolarComplex (-((3 : ℂ) / 2) + Complex.I) ∧
    ArchimedeanDualNonPolarReal (-((3 : ℂ) / 2) + Complex.I) := by
  have hd1 := archimedeanDualNonPolarOffReal (z := (1 : ℂ) / 2 + Complex.I) (by simp)
  have hd2 := archimedeanDualNonPolarOffReal (z := -((3 : ℂ) / 2) + Complex.I) (by simp)
  exact ⟨hd1.1.1, hd1.2.1, Or.inl ⟨rfl, hd2.2.1⟩, hd2.1, hd2.2⟩
/-- Closed ground verification of `ArchimedeanDualNonPolarLocal` and `ArchimedeanStirlingLocal`.
-/
theorem stirlingLocalGroundValid : ArchimedeanDualNonPolarLocal 2 ((1 : ℂ) / 2 + Complex.I) ∧
    ArchimedeanStirlingLocal 1 (1 / 2) Complex.I 1 1 0 ∧ ArchimedeanStirlingLocal 1 (1 / 2 - 2 *
    ((1 : ℕ) : ℝ)) Complex.I (((4 * Real.pi ^ 2) ^ (1 : ℕ))⁻¹ * ∏ r ∈ Finset.range (2 * 1), (2 *
    (r : ℝ) + 7)⁻¹) (((4 * Real.pi ^ 2) ^ (1 : ℕ))⁻¹ * ∏ r ∈ Finset.range (2 * 1), ((r : ℝ) +
    1)) 0 ∧ ArchimedeanStirlingLocal 2 (1 / 2 - ((2 : ℕ) : ℝ)) Complex.I ((2 * Real.pi) ^ (-(2 *
    (2 : ℤ))) * stirlingLowerConstNeg 2) ((2 * Real.pi) ^ (-(2 * (2 : ℤ))) *
    stirlingUpperConstNeg 2) 0 := by
  have hd1 := archimedeanDualNonPolarOffReal (z := (1 : ℂ) / 2 + Complex.I) (by simp)
  have hloc1 : ArchimedeanNonPolarLocalGamma 1 (((1 / 2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * Complex.I +
    Complex.I) :=
    Or.inl ⟨rfl, (archimedeanDualNonPolarOffReal (by simp)).2.1⟩
  exact ⟨⟨Or.inr ⟨rfl, hd1.1.1⟩, Or.inr ⟨rfl, hd1.1.2⟩⟩, stirlingLocalCriticalLine 0 Complex.I_re
    hloc1, stirlingLocalRealHalfLines 1 0 Complex.I_re, (stirlingLocalComplexHalfLines 2 0
    Complex.I_re).1⟩
/-- Sharpness ground verification for rank $m = 1 < 2$ and polar point $z = 0 \in -\mathbb{N}$. -/
theorem archimedeanSharpnessGround : ¬ ArchimedeanRankPlace localPlaceRankOneSharp ∧ ¬
    ArchimedeanDegreeSchedule archimedeanSchedRankOneSharp ∧ iwaniecGlobalConductor 0
    archimedeanSchedRankOneSharp = 12 ∧ iwaniecGlobalConductor 0 archimedeanSchedRankOneSharp <
    81 ∧ ¬ ArchimedeanNonPolarComplexGamma 0 := by
  have hnr : ¬ ArchimedeanRankPlace localPlaceRankOneSharp := by
    simp [ArchimedeanRankPlace, localPlaceRankOneSharp]
  have hns : ¬ ArchimedeanDegreeSchedule archimedeanSchedRankOneSharp := by
    simp [ArchimedeanDegreeSchedule, archimedeanSchedRankOneSharp]
  have hval : iwaniecGlobalConductor 0 archimedeanSchedRankOneSharp = 12 := by
    unfold iwaniecGlobalConductor archimedeanSchedRankOneSharp iwaniecLocalConductor
      localPlaceRankOneSharp iwaniecShiftBase
    simp
    norm_num
  refine ⟨hnr, hns, hval, by linarith, fun h0 => h0 0 (by simp)⟩

end NumberTheory.LFunctions.ArchimedeanConductorFactor
end
