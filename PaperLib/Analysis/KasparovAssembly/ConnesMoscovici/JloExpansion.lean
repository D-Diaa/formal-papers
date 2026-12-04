/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.HeatAsymptotics
public import PaperLib.Analysis.KasparovAssembly.ConnesMoscovici.SimplexIntegral
public import PaperLib.Analysis.KasparovAssembly.SpectralResidue

/-!
# JLO Cochain Definition and Connes–Moscovici Small-Time Expansion

Defines the JLO simplex bracket `jloBracket` and even JLO cochain `jloCochain`, proves their
continuity and uniform small-time bounds on `(0, 1]`, iterates the single-step moving-heat-right
Taylor expansion (`diffOpChainTrace_asymptotic_expansion`), and integrates over the standard
simplex to obtain the full Connes–Moscovici small-time asymptotic expansion
`jloCochain_asymptotic_expansion` with explicit `cmMultiIndexCoeff` weights and
`O(t^{q + (M + 1 - s) / 2})` remainder.
-/

public section
noncomputable section

open Complex Filter Topology ContinuousLinearMap MeasureTheory PaperLib
open scoped InnerProductSpace BigOperators

namespace TauCeti
namespace ConnesMoscovici

section JloDefinitionsAndBounds

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The JLO heat-kernel simplex bracket
`⟨X₀, …, Xₘ⟩_t = ∫_{Δ_m(1)} Tr(X₀ e^{-t σ₀ D²} ⋯ Xₘ e^{-t σₘ D²})`. -/
def jloBracket {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (t : ℝ) : ℂ :=
  simplexIntegral m (fun σ ↦ cyclicChainTrace S b lam X 0 (fun i ↦ t * σ i)) 1

/-- The rescaled even JLO cochain
`ψ_{2q}^t(a₀, …, a_{2q}) = t^q ⟨γ π(a₀), [D, a₁], …, [D, a_{2q}]⟩_t`. -/
def jloCochain {κ : Type*} (E : EvenSpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) (t : ℝ) (q : ℕ) (a : Fin (2 * q + 1) → A) : ℂ :=
  (t : ℂ) ^ q * jloBracket E.toSpectralTriple b lam
    (Fin.cons (E.grading * E.rep (a 0))
      (fun i : Fin (2 * q) ↦ E.toSpectralTriple.commutator (a i.succ))) t

theorem jloBracket_def {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) {m : ℕ} (X : Fin (m + 1) → (H →L[ℂ] H)) (t : ℝ) :
    jloBracket S b lam X t =
      simplexIntegral m (fun σ ↦ cyclicChainTrace S b lam X 0 (fun i ↦ t * σ i)) 1 := by
  rw [jloBracket]

theorem jloCochain_def {κ : Type*} (E : EvenSpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ) (t : ℝ) (q : ℕ) (a : Fin (2 * q + 1) → A) :
    jloCochain E b lam t q a =
      (t : ℂ) ^ q * jloBracket E.toSpectralTriple b lam
        (Fin.cons (E.grading * E.rep (a 0))
          (fun i : Fin (2 * q) ↦ E.toSpectralTriple.commutator (a i.succ))) t := by
  rw [jloCochain]

theorem jloBracket_zero_dim {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {X : Fin 1 → (H →L[ℂ] H)} (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i))
    {t : ℝ} (ht : 0 < t) :
    jloBracket S b lam X t = hilbertTrace (X 0 * heatOp b lam t) := by
  rw [jloBracket_def, simplexIntegral_zero_dim,
    cyclicChainTrace_zero_dim S b lam heig hfin hs hsumm hX 0 (by simpa using ht)]
  simp [absDiracPowHeat_zero_pow b lam ht]

theorem jloCochain_zero {κ : Type*} (E : EvenSpectralTriple A H)
    (hreg : PaperLib.SpectralTriple.IsRegular E.toSpectralTriple)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ E.dirac.domain, E.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    (a : Fin 1 → A) {t : ℝ} (ht : 0 < t) :
    jloCochain E b lam t 0 a = hilbertTrace ((E.grading * E.rep (a 0)) * heatOp b lam t) := by
  rw [jloCochain_def, pow_zero, one_mul]
  have hX : ∀ i : Fin 1, IsSmoothFor (PaperLib.SpectralTriple.absDirac E.toSpectralTriple)
      ((Fin.cons (E.grading * E.rep (a 0))
        (fun j : Fin (2 * 0) ↦ E.toSpectralTriple.commutator (a j.succ)) :
        Fin 1 → (H →L[ℂ] H)) i) := fun i ↦ by
    rw [Subsingleton.elim i 0, Fin.cons_zero]
    exact isSmoothFor_mul (isSmoothFor_grading E b lam heig)
      (((PaperLib.SpectralTriple.isRegular_iff E.toSpectralTriple).mp hreg (a 0)).1)
  simpa using jloBracket_zero_dim E.toSpectralTriple b lam heig hfin hs hsumm hX ht

theorem continuousOn_jloBracket {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} {X : Fin (m + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i)) :
    ContinuousOn (jloBracket S b lam X) (Set.Ioi (0 : ℝ)) := by
  have hmap : Continuous
      (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ fun i : Fin (m + 1) ↦ p.1 * p.2 i) :=
    continuous_pi fun i ↦ continuous_fst.mul ((continuous_apply i).comp continuous_snd)
  have hmaps : Set.MapsTo
      (fun p : ℝ × (Fin (m + 1) → ℝ) ↦ fun i : Fin (m + 1) ↦ p.1 * p.2 i)
      (Set.Ioi (0 : ℝ) ×ˢ simplexSet m 1)
      {τ : Fin (m + 1) → ℝ | (∀ i, 0 ≤ τ i) ∧ 0 < ∑ i, τ i} := by
    intro p ⟨hp1, hp2⟩
    have hp2' := mem_simplexSet.mp hp2
    have ht : 0 < p.1 := Set.mem_Ioi.mp hp1
    refine ⟨fun i ↦ mul_nonneg ht.le (hp2'.1 i), ?_⟩
    rw [← Finset.mul_sum, hp2'.2, mul_one]
    exact ht
  have hjoint := (continuousOn_cyclicChainTrace S b lam heig hfin hs hsumm hX 0).comp
    hmap.continuousOn hmaps
  exact continuousOn_simplexIntegral_fixed zero_le_one hjoint

theorem continuousOn_jloCochain {κ : Type*} (E : EvenSpectralTriple A H)
    (hreg : PaperLib.SpectralTriple.IsRegular E.toSpectralTriple)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ E.dirac.domain, E.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    (q : ℕ) (a : Fin (2 * q + 1) → A) :
    ContinuousOn (fun t ↦ jloCochain E b lam t q a) (Set.Ioi (0 : ℝ)) := by
  have hX : ∀ i : Fin (2 * q + 1),
      IsSmoothFor (PaperLib.SpectralTriple.absDirac E.toSpectralTriple)
        ((Fin.cons (E.grading * E.rep (a 0))
          (fun j : Fin (2 * q) ↦ E.toSpectralTriple.commutator (a j.succ)) :
          Fin (2 * q + 1) → (H →L[ℂ] H)) i) := fun i ↦ by
    cases i using Fin.cases with
    | zero =>
        rw [Fin.cons_zero]
        exact isSmoothFor_mul (isSmoothFor_grading E b lam heig)
          (((PaperLib.SpectralTriple.isRegular_iff E.toSpectralTriple).mp hreg (a 0)).1)
    | succ j =>
        rw [Fin.cons_succ]
        exact ((PaperLib.SpectralTriple.isRegular_iff E.toSpectralTriple).mp hreg (a j.succ)).2
  have hc := continuousOn_jloBracket E.toSpectralTriple b lam heig hfin hs hsumm hX
  exact ((Complex.continuous_ofReal.pow q).continuousOn).mul hc

/-- Uniform small-time bound on `jloBracket` over `(0, 1]`. -/
theorem norm_jloBracket_le {κ : Type*} (S : SpectralTriple A H) (b : HilbertBasis κ ℂ H)
    (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    {m : ℕ} {X : Fin (m + 1) → (H →L[ℂ] H)}
    (hX : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (X i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      ‖jloBracket S b lam X t‖ ≤ C * t ^ (-s / 2) := by
  obtain ⟨C, hC0, hC⟩ := norm_cyclicChainTrace_le S b lam hfin hs hsumm hX 0
  refine ⟨C / (m.factorial : ℝ), by positivity, fun {t} ht ht1 ↦ ?_⟩
  rw [jloBracket_def]
  have hcont : ContinuousOn (fun σ : Fin (m + 1) → ℝ ↦
      cyclicChainTrace S b lam X 0 (fun i ↦ t * σ i)) (simplexSet m 1) := by
    refine (continuousOn_cyclicChainTrace S b lam heig hfin hs hsumm hX 0).comp
      (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)).continuousOn ?_
    intro σ hσ
    have hσ' := mem_simplexSet.mp hσ
    refine ⟨fun i ↦ mul_nonneg ht.le (hσ'.1 i), ?_⟩
    rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
  have hbd := norm_simplexIntegral_le zero_le_one
    (mul_nonneg hC0 (Real.rpow_nonneg ht.le (-s / 2))) hcont (fun σ hσ ↦ by
      have hσ' := mem_simplexSet.mp hσ
      have hsum : ∑ i : Fin (m + 1), t * σ i = t := by
        rw [← Finset.mul_sum, hσ'.2, mul_one]
      have hle := hC (fun i ↦ t * σ i) (fun i ↦ mul_nonneg ht.le (hσ'.1 i))
        (by rw [hsum]; exact ht) (by rw [hsum]; exact ht1)
      simpa [hsum] using hle)
  have heq : (1 : ℝ) ^ m / (m.factorial : ℝ) * (C * t ^ (-s / 2)) =
      C / (m.factorial : ℝ) * t ^ (-s / 2) := by
    rw [one_pow]; ring
  linarith

/-- Uniform small-time bound on `jloCochain` over `(0, 1]`. -/
theorem norm_jloCochain_le {κ : Type*} (E : EvenSpectralTriple A H)
    (hreg : PaperLib.SpectralTriple.IsRegular E.toSpectralTriple)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ E.dirac.domain, E.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    (q : ℕ) (a : Fin (2 * q + 1) → A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      ‖jloCochain E b lam t q a‖ ≤ C * t ^ ((q : ℝ) - s / 2) := by
  have hX : ∀ i : Fin (2 * q + 1),
      IsSmoothFor (PaperLib.SpectralTriple.absDirac E.toSpectralTriple)
        ((Fin.cons (E.grading * E.rep (a 0))
          (fun j : Fin (2 * q) ↦ E.toSpectralTriple.commutator (a j.succ)) :
          Fin (2 * q + 1) → (H →L[ℂ] H)) i) := fun i ↦ by
    cases i using Fin.cases with
    | zero =>
        rw [Fin.cons_zero]
        exact isSmoothFor_mul (isSmoothFor_grading E b lam heig)
          (((PaperLib.SpectralTriple.isRegular_iff E.toSpectralTriple).mp hreg (a 0)).1)
    | succ j =>
        rw [Fin.cons_succ]
        exact ((PaperLib.SpectralTriple.isRegular_iff E.toSpectralTriple).mp hreg (a j.succ)).2
  obtain ⟨C, hC0, hC⟩ := norm_jloBracket_le E.toSpectralTriple b lam heig hfin hs hsumm hX
  refine ⟨C, hC0, fun {t} ht ht1 ↦ ?_⟩
  rw [jloCochain_def, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have h1 := mul_le_mul_of_nonneg_left (hC ht ht1) (pow_nonneg ht.le q)
  have hpow : t ^ q * (C * t ^ (-s / 2)) = C * t ^ ((q : ℝ) - s / 2) := by
    rw [← Real.rpow_natCast t q, ← mul_assoc, mul_comm (t ^ (q : ℝ)) C, mul_assoc,
      ← Real.rpow_add ht, sub_eq_add_neg, neg_div]
  linarith

end JloDefinitionsAndBounds

section MultiStepAsymptotics

variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Finite set of multi-indices `k : Fin m → ℕ` with `∑ i, k i ≤ M`. -/
def boundedMultiIndices (m M : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (M + 1)).filter fun k ↦ ∑ i, k i ≤ M

@[simp] theorem mem_boundedMultiIndices_iff {m M : ℕ} {k : Fin m → ℕ} :
    k ∈ boundedMultiIndices m M ↔ ∑ i : Fin m, k i ≤ M := by
  simp only [boundedMultiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hle i
  have hi : k i ≤ ∑ j : Fin m, k j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Left-associated smooth differential operator multiplying `(d, c)` on the left by
`∇^{k_0}(Y_0), …, ∇^{k_{m-1}}(Y_{m-1})`. -/
def leftAssocNablaDiffOp (S : SpectralTriple A H) :
    (d : ℕ) → (Fin (d + 1) → (H →L[ℂ] H)) → (m : ℕ) →
      (Fin m → (H →L[ℂ] H)) → (k : Fin m → ℕ) →
      Fin (d + ∑ i : Fin m, k i + 1) → (H →L[ℂ] H)
  | _, c, 0, _, _, j => c (Fin.cast (by simp) j)
  | d, c, m + 1, Y, k, j =>
      leftAssocNablaDiffOp S (d + k 0) (mulDiffOp S d c (k 0) (nablaDiffOp S (Y 0) (k 0)))
        m (fun i ↦ Y i.succ) (fun i ↦ k i.succ)
        (Fin.cast (by rw [Fin.sum_univ_succ]; omega) j)

theorem leftAssocNablaDiffOp_isSmooth (S : SpectralTriple A H) :
    ∀ (d : ℕ) {c : Fin (d + 1) → (H →L[ℂ] H)}
      (_ : ∀ j, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (c j))
      (m : ℕ) {Y : Fin m → (H →L[ℂ] H)}
      (_ : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (Y i))
      (k : Fin m → ℕ) (j : Fin (d + ∑ i : Fin m, k i + 1)),
      IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (leftAssocNablaDiffOp S d c m Y k j)
  | _, _, hc, 0, _, _, _, _ => hc _
  | d, _, hc, m + 1, _, hY, k, _ =>
      leftAssocNablaDiffOp_isSmooth S (d + k 0)
        (mulDiffOp_isSmooth S hc (nablaDiffOp_isSmooth S (hY 0) (k 0)))
        m (fun i ↦ hY i.succ) (fun i ↦ k i.succ) _

omit [CompleteSpace H] in
private lemma evalDiffOp_comp_finCast' {κ : Type*} (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    {d₁ d₂ : ℕ} (h : d₁ = d₂) (c : Fin (d₂ + 1) → (H →L[ℂ] H)) {x : H}
    (hx₁ : sobolevMem b lam d₁ x) (hx₂ : sobolevMem b lam d₂ x) :
    evalDiffOp b lam d₁ (c ∘ Fin.cast (congrArg (· + 1) h)) x hx₁ =
      evalDiffOp b lam d₂ c x hx₂ := by
  subst h; rfl

theorem evalDiffOp_leftAssocNablaDiffOp_eq {κ : Type*} (S : SpectralTriple A H)
    (hreg : PaperLib.SpectralTriple.IsRegular S) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n) :
    ∀ (m : ℕ) (d : ℕ) {c : Fin (d + 1) → (H →L[ℂ] H)}
      (_ : ∀ j, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (c j))
      (a : Fin m → A) (k : Fin m → ℕ) {x : H} (hx : sobolevMem b lam (d + ∑ i, k i) x),
      evalDiffOp b lam (d + ∑ i : Fin m, k i)
          (leftAssocNablaDiffOp S d c m (fun i ↦ S.commutator (a i)) k) x hx =
        evalDiffOp b lam d c
          (evalDiffOp b lam (∑ i : Fin m, k i) (nablaChainDiffOp S m a k) x
            (sobolevMem_mono (Nat.le_add_left _ d) hx))
          (sobolevMem_evalDiffOp S b lam heig (nablaChainDiffOp_isSmooth S hreg m a k) d hx)
  | 0, d, c, _, a, k, x, hx => by
      have h0 : d + ∑ i : Fin 0, k i = d := by simp
      have h1 : evalDiffOp b lam (d + ∑ i : Fin 0, k i)
            (leftAssocNablaDiffOp S d c 0 (fun i ↦ S.commutator (a i)) k) x hx =
          evalDiffOp b lam d c x (sobolevMem_mono (by omega) hx) :=
        evalDiffOp_comp_finCast' b lam h0 c hx (sobolevMem_mono (by omega) hx)
      rw [h1]
      have hchain0 : evalDiffOp b lam (∑ i : Fin 0, k i) (nablaChainDiffOp S 0 a k) x
            (sobolevMem_mono (Nat.le_add_left _ d) hx) = x := by
        rw [evalDiffOp_def]
        refine (Finset.sum_eq_single (⟨0, Nat.zero_lt_succ _⟩ : Fin ((∑ i : Fin 0, k i) + 1))
          (fun j _ hj ↦ absurd (Fin.ext (by
            have hjlt := j.2
            have hs0 : ∑ i : Fin 0, k i = 0 := Fin.sum_univ_zero k
            omega)) hj)
          (fun h ↦ absurd (Finset.mem_univ _) h)).trans ?_
        rw [nablaChainDiffOp_zero, absDiracPowApply_zero, one_apply_eq_self]
      congr 1
      exact hchain0.symm
  | m + 1, d, c, hc, a, k, x, hx => by
      set K_tail := ∑ i : Fin m, k i.succ
      have hK_eq : d + ∑ i : Fin (m + 1), k i = (d + k 0) + K_tail := by
        rw [Fin.sum_univ_succ, Nat.add_assoc]
      have hcast := evalDiffOp_comp_finCast' b lam hK_eq
        (leftAssocNablaDiffOp S (d + k 0)
          (mulDiffOp S d c (k 0) (nablaDiffOp S (S.commutator (a 0)) (k 0)))
          m (fun i ↦ S.commutator (a i.succ)) (fun i ↦ k i.succ))
        hx (by rwa [← hK_eq])
      change evalDiffOp b lam (d + ∑ i : Fin (m + 1), k i)
          ((leftAssocNablaDiffOp S (d + k 0)
            (mulDiffOp S d c (k 0) (nablaDiffOp S (S.commutator (a 0)) (k 0)))
            m (fun i ↦ S.commutator (a i.succ)) (fun i ↦ k i.succ)) ∘
            Fin.cast (congrArg (· + 1) hK_eq)) x hx = _
      rw [hcast, evalDiffOp_leftAssocNablaDiffOp_eq S hreg b lam heig m (d + k 0)
        (mulDiffOp_isSmooth S hc
          (nablaDiffOp_isSmooth S (((PaperLib.SpectralTriple.isRegular_iff S).mp hreg (a 0)).2)
            (k 0)))
        (fun i ↦ a i.succ) (fun i ↦ k i.succ)]
      have htail_sm := nablaChainDiffOp_isSmooth S hreg m (fun i ↦ a i.succ) (fun i ↦ k i.succ)
      set y : H := evalDiffOp b lam K_tail
        (nablaChainDiffOp S m (fun i ↦ a i.succ) (fun i ↦ k i.succ)) x
        (sobolevMem_mono (Nat.le_add_left K_tail (d + k 0)) (by rwa [← hK_eq]))
      have hy_sob : sobolevMem b lam (d + k 0) y :=
        sobolevMem_evalDiffOp S b lam heig htail_sm (d + k 0) (by rwa [← hK_eq])
      rw [evalDiffOp_mulDiffOp S b lam heig
        (nablaDiffOp_isSmooth S (((PaperLib.SpectralTriple.isRegular_iff S).mp hreg (a 0)).2)
          (k 0)) hy_sob]
      have hsum_eq : ∑ i : Fin (m + 1), k i = k 0 + K_tail := Fin.sum_univ_succ k
      have hrhs_chain : evalDiffOp b lam (∑ i : Fin (m + 1), k i) (nablaChainDiffOp S (m + 1) a k)
            x (sobolevMem_mono (Nat.le_add_left _ d) hx) =
          evalDiffOp b lam (k 0) (nablaDiffOp S (S.commutator (a 0)) (k 0)) y
            (sobolevMem_mono (Nat.le_add_left (k 0) d) hy_sob) := by
        have hcast2 := evalDiffOp_comp_finCast' b lam hsum_eq
          (mulDiffOp S (k 0) (nablaDiffOp S (S.commutator (a 0)) (k 0)) K_tail
            (nablaChainDiffOp S m (fun i ↦ a i.succ) (fun i ↦ k i.succ)))
          (sobolevMem_mono (Nat.le_add_left _ d) hx)
          (by rw [← hsum_eq]; exact sobolevMem_mono (Nat.le_add_left _ d) hx)
        have hnc_eq : nablaChainDiffOp S (m + 1) a k =
            (mulDiffOp S (k 0) (nablaDiffOp S (S.commutator (a 0)) (k 0)) K_tail
              (nablaChainDiffOp S m (fun i ↦ a i.succ) (fun i ↦ k i.succ))) ∘
              Fin.cast (congrArg (· + 1) hsum_eq) :=
          funext fun j ↦ nablaChainDiffOp_succ S a k j
        rw [hnc_eq, hcast2, evalDiffOp_mulDiffOp S b lam heig htail_sm]
      congr 1
      exact hrhs_chain.symm

theorem diffOpHeat_leftAssoc_eq_mulLeft_nablaChain {κ : Type*} (S : SpectralTriple A H)
    (hreg : PaperLib.SpectralTriple.IsRegular S) (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    {B : H →L[ℂ] H} (hB : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B)
    (m : ℕ) (a : Fin m → A) (k : Fin m → ℕ) {t : ℝ} (ht : 0 < t) :
    diffOpHeat b lam (0 + ∑ i : Fin m, k i)
        (leftAssocNablaDiffOp S 0 (fun _ ↦ B) m (fun i ↦ S.commutator (a i)) k) t =
      diffOpHeat b lam (∑ i : Fin m, k i)
        (mulLeftDiffOp B (nablaChainDiffOp S m a k)) t := by
  refine ext_on_hilbertBasis b fun n ↦ ?_
  rw [diffOpHeat_apply_basis b lam _ _ ht n, diffOpHeat_apply_basis b lam _ _ ht n]
  congr 1
  rw [evalDiffOp_leftAssocNablaDiffOp_eq S hreg b lam heig m 0 (fun _ ↦ hB) a k
    (sobolevMem_basis b lam _ n), evalDiffOp_mulLeftDiffOp]
  have he0 : ∀ (y : H) (hy : sobolevMem b lam 0 y),
      evalDiffOp b lam 0 (fun _ ↦ B) y hy = B y := fun y hy ↦ by
    rw [evalDiffOp_def, Fin.sum_univ_one]
    simp only [Fin.val_zero, absDiracPowApply_zero]
  exact he0 _ _

private lemma simplexPartialSum_fuse_first {m : ℕ} (τ : Fin (m + 2) → ℝ) (j : Fin m) :
    simplexPartialSum (Fin.cons (τ 0 + τ 1) (fun i : Fin m ↦ τ i.succ.succ)) j =
      simplexPartialSum τ j.succ := by
  rw [simplexPartialSum_def, simplexPartialSum_def, Finset.sum_filter, Finset.sum_filter,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, Nat.zero_le, ↓reduceIte,
    Nat.succ_le_succ_iff, add_assoc]
  have h1 : (1 : Fin (m + 2)) = Fin.succ 0 := rfl
  rw [h1]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hle : (x.1 + 1 ≤ j.1) ↔ (x.1 + (1 + 1) ≤ j.1 + 1) := by omega
  simp only [hle]

private lemma simplexPartialSum_zero_coord {m : ℕ} (τ : Fin (m + 2) → ℝ) :
    simplexPartialSum τ 0 = τ 0 := by
  rw [simplexPartialSum_def, Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Fin.val_zero, le_refl, ↓reduceIte, Fin.val_succ,
    show ∀ n : ℕ, ¬(n + 1 ≤ 0) from fun _ ↦ Nat.not_succ_le_zero _, Finset.sum_const_zero,
    add_zero]

private lemma simplexPartialSum_scale {m : ℕ} (t : ℝ) (σ : Fin (m + 1) → ℝ) (j : Fin m) :
    simplexPartialSum (fun i ↦ t * σ i) j = t * simplexPartialSum σ j := by
  rw [simplexPartialSum_def, simplexPartialSum_def, Finset.mul_sum]

/-- **Multi-step small-time asymptotic expansion** for `diffOpChainTrace` with `m` operators
to arbitrary order `M`, with uniform `O((∑ τ)^{(M + 1 - d - s) / 2})` remainder. -/
theorem diffOpChainTrace_asymptotic_expansion {κ : Type*} (S : SpectralTriple A H)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ S.dirac.domain, S.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s))) :
    ∀ (m d M : ℕ) {c : Fin (d + 1) → (H →L[ℂ] H)}
      (_ : ∀ j, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (c j))
      {Y : Fin m → (H →L[ℂ] H)}
      (_ : ∀ i, IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (Y i)),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (τ : Fin (m + 1) → ℝ), (∀ i, 0 ≤ τ i) →
        0 < ∑ i, τ i → ∑ i, τ i ≤ 1 →
        ‖diffOpChainTrace S b lam c Y τ -
          ∑ k ∈ boundedMultiIndices m M,
            ((-1 : ℂ) ^ (∑ i : Fin m, k i) *
              ∏ j : Fin m, ((simplexPartialSum τ j : ℂ) ^ (k j) / ((k j).factorial : ℂ))) *
            hilbertTrace (diffOpHeat b lam (d + ∑ i : Fin m, k i)
              (leftAssocNablaDiffOp S d c m Y k) (∑ i, τ i))‖ ≤
          C * (∑ i, τ i) ^ (((M + 1 : ℝ) - (d : ℝ) - s) / 2)
  | 0, d, M, c, hc, Y, _ => by
      refine ⟨0, le_rfl, fun τ _ hsum _ ↦ ?_⟩
      have hbm : boundedMultiIndices 0 M = {Fin.elim0} := by
        ext k
        simp only [mem_boundedMultiIndices_iff, Fin.sum_univ_zero, Nat.zero_le,
          Finset.mem_singleton, true_iff]
        exact funext fun i ↦ Fin.elim0 i
      have hτ0 : 0 < τ 0 := by simpa [Fin.sum_univ_one] using hsum
      have hdiff0 : diffOpHeat b lam (d + ∑ i : Fin 0, (Fin.elim0 : Fin 0 → ℕ) i)
            (leftAssocNablaDiffOp S d c 0 Y Fin.elim0) (∑ i, τ i) =
          diffOpHeat b lam d c (τ 0) := by
        refine ext_on_hilbertBasis b fun n ↦ ?_
        rw [diffOpHeat_apply_basis b lam _ _ hsum n, diffOpHeat_apply_basis b lam _ _ hτ0 n,
          Fin.sum_univ_one]
        congr 1
      rw [hbm, Finset.sum_singleton, hdiff0, Fin.sum_univ_zero, pow_zero, Fin.prod_univ_zero,
        mul_one, one_mul, diffOpChainTrace_zero_tail S b lam heig hfin hs hsumm hc Y hτ0,
        sub_self, norm_zero, zero_mul]
  | m + 1, d, M, c, hc, Y, hY => by
      obtain ⟨C₀, hC₀0, hC₀⟩ :=
        diffOpChainTrace_move_heat_right S b lam heig hfin hs hsumm hc
          (hY 0) (fun i ↦ hY i.succ) M
      have htail_ex : ∀ k₀ : Fin (M + 1), ∃ Ck : ℝ, 0 ≤ Ck ∧
          ∀ (τ' : Fin (m + 1) → ℝ), (∀ i, 0 ≤ τ' i) →
            0 < ∑ i, τ' i → ∑ i, τ' i ≤ 1 →
            ‖diffOpChainTrace S b lam (mulDiffOp S d c k₀.1 (nablaDiffOp S (Y 0) k₀.1))
                (fun i ↦ Y i.succ) τ' -
              ∑ k' ∈ boundedMultiIndices m (M - k₀.1),
                ((-1 : ℂ) ^ (∑ i : Fin m, k' i) *
                  ∏ j : Fin m,
                    ((simplexPartialSum τ' j : ℂ) ^ (k' j) / ((k' j).factorial : ℂ))) *
                hilbertTrace (diffOpHeat b lam ((d + k₀.1) + ∑ i : Fin m, k' i)
                  (leftAssocNablaDiffOp S (d + k₀.1)
                    (mulDiffOp S d c k₀.1 (nablaDiffOp S (Y 0) k₀.1)) m (fun i ↦ Y i.succ) k')
                  (∑ i, τ' i))‖ ≤
              Ck * (∑ i, τ' i) ^
                ((((M - k₀.1 : ℕ) + 1 : ℝ) - ((d + k₀.1 : ℕ) : ℝ) - s) / 2) :=
        fun k₀ ↦ diffOpChainTrace_asymptotic_expansion S b lam heig hfin hs hsumm
          m (d + k₀.1) (M - k₀.1)
          (mulDiffOp_isSmooth S hc (nablaDiffOp_isSmooth S (hY 0) k₀.1))
          (fun i ↦ hY i.succ)
      choose Cfun hCfun0 hCfun using htail_ex
      refine ⟨C₀ + ∑ k₀ : Fin (M + 1), Cfun k₀ / (k₀.1.factorial : ℝ),
        add_nonneg hC₀0 (Finset.sum_nonneg fun k₀ _ ↦ by have := hCfun0 k₀; positivity),
        fun τ hτ hsum hsum1 ↦ ?_⟩
      let τ' : Fin (m + 1) → ℝ := Fin.cons (τ 0 + τ 1) (fun i : Fin m ↦ τ i.succ.succ)
      have hτ'_nn : ∀ i : Fin (m + 1), 0 ≤ τ' i := fun i ↦ by
        cases i using Fin.cases with
        | zero => exact add_nonneg (hτ 0) (hτ 1)
        | succ j => exact hτ j.succ.succ
      have hsum_τ' : ∑ i : Fin (m + 1), τ' i = ∑ i : Fin (m + 2), τ i := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [τ', Fin.cons_zero, Fin.cons_succ]
        have h1 : (0 : Fin (m + 1)).succ = 1 := rfl
        rw [h1, add_assoc]
      have hY_eq : Fin.cons (Y 0) (fun i : Fin m ↦ Y i.succ) = Y := by
        ext i; cases i using Fin.cases <;> rfl
      have hτ_eq : Fin.cons (τ 0) (Fin.cons (τ 1) (fun i : Fin m ↦ τ i.succ.succ)) = τ := by
        ext i; cases i using Fin.cases with
        | zero => rfl
        | succ j => cases j using Fin.cases <;> rfl
      have hsum_split :
          τ 0 + τ 1 + ∑ i : Fin m, τ i.succ.succ = ∑ i : Fin (m + 2), τ i := by
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        have h1 : (0 : Fin (m + 1)).succ = 1 := rfl
        rw [h1, add_assoc]
      have hstep0 := hC₀ (τ 0) (τ 1) (fun i ↦ τ i.succ.succ)
        (hτ 0) (hτ 1) (fun i ↦ hτ i.succ.succ)
        (by rw [hsum_split]; exact hsum) (by rw [hsum_split]; exact hsum1)
      rw [hY_eq, hτ_eq, hsum_split] at hstep0
      have hsum_decomp :
          ∑ k ∈ boundedMultiIndices (m + 1) M,
            ((-1 : ℂ) ^ (∑ i : Fin (m + 1), k i) *
              ∏ j : Fin (m + 1),
                ((simplexPartialSum τ j : ℂ) ^ (k j) / ((k j).factorial : ℂ))) *
            hilbertTrace (diffOpHeat b lam (d + ∑ i : Fin (m + 1), k i)
              (leftAssocNablaDiffOp S d c (m + 1) Y k) (∑ i, τ i)) =
          ∑ k₀ : Fin (M + 1),
            ((-1 : ℂ) ^ k₀.1 * ((τ 0 : ℂ) ^ k₀.1 / (k₀.1.factorial : ℂ))) *
              ∑ k' ∈ boundedMultiIndices m (M - k₀.1),
                ((-1 : ℂ) ^ (∑ i : Fin m, k' i) *
                  ∏ j : Fin m,
                    ((simplexPartialSum τ' j : ℂ) ^ (k' j) / ((k' j).factorial : ℂ))) *
                hilbertTrace (diffOpHeat b lam ((d + k₀.1) + ∑ i : Fin m, k' i)
                  (leftAssocNablaDiffOp S (d + k₀.1)
                    (mulDiffOp S d c k₀.1 (nablaDiffOp S (Y 0) k₀.1)) m (fun i ↦ Y i.succ) k')
                  (∑ i, τ' i)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_sigma']
        refine Finset.sum_nbij'
          (fun k ↦ (⟨⟨min (k 0) M, Nat.lt_succ_of_le (min_le_right _ _)⟩,
            fun i ↦ k i.succ⟩ : Σ _ : Fin (M + 1), Fin m → ℕ))
          (fun p ↦ Fin.cons p.1.1 p.2)
          ?_ ?_ ?_ ?_ ?_
        · intro k hk
          have hle : ∑ i : Fin (m + 1), k i ≤ M := mem_boundedMultiIndices_iff.mp hk
          rw [Fin.sum_univ_succ] at hle
          have hk0 : min (k 0) M = k 0 := min_eq_left (by omega)
          rw [Finset.mem_sigma]
          refine ⟨Finset.mem_univ _, mem_boundedMultiIndices_iff.mpr ?_⟩
          dsimp only; rw [hk0]; omega
        · intro p hp
          rw [Finset.mem_sigma] at hp
          have hle : ∑ i : Fin m, p.2 i ≤ M - p.1.1 := mem_boundedMultiIndices_iff.mp hp.2
          have hp1 : p.1.1 ≤ M := Nat.le_of_lt_succ p.1.2
          refine mem_boundedMultiIndices_iff.mpr ?_
          rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
        · intro k hk
          have hle : ∑ i : Fin (m + 1), k i ≤ M := mem_boundedMultiIndices_iff.mp hk
          rw [Fin.sum_univ_succ] at hle
          have hk0 : min (k 0) M = k 0 := min_eq_left (by omega)
          ext i; cases i using Fin.cases with
          | zero => simpa using hk0
          | succ j => simp
        · intro p _
          have hp1 : p.1.1 ≤ M := Nat.le_of_lt_succ p.1.2
          have hmin : min p.1.1 M = p.1.1 := min_eq_left hp1
          refine Sigma.ext (Fin.ext (by simpa using hmin)) ?_
          refine heq_of_eq ?_
          ext i; simp
        · intro k hk
          have hle : ∑ i : Fin (m + 1), k i ≤ M := mem_boundedMultiIndices_iff.mp hk
          rw [Fin.sum_univ_succ] at hle
          have hk0 : min (k 0) M = k 0 := min_eq_left (by omega)
          have hdiff : diffOpHeat b lam (d + ∑ i : Fin (m + 1), k i)
                (leftAssocNablaDiffOp S d c (m + 1) Y k) (∑ i, τ i) =
              diffOpHeat b lam ((d + min (k 0) M) + ∑ i : Fin m, k i.succ)
                (leftAssocNablaDiffOp S (d + min (k 0) M)
                  (mulDiffOp S d c (min (k 0) M) (nablaDiffOp S (Y 0) (min (k 0) M)))
                  m (fun i ↦ Y i.succ) (fun i ↦ k i.succ)) (∑ i, τ' i) := by
            rw [hsum_τ']
            refine ext_on_hilbertBasis b fun n ↦ ?_
            rw [diffOpHeat_apply_basis b lam _ _ hsum n, diffOpHeat_apply_basis b lam _ _ hsum n]
            congr 1
            have hK : d + ∑ i : Fin (m + 1), k i = (d + k 0) + ∑ i : Fin m, k i.succ := by
              rw [Fin.sum_univ_succ, Nat.add_assoc]
            have h1 := evalDiffOp_comp_finCast' b lam hK
              (leftAssocNablaDiffOp S (d + k 0)
                (mulDiffOp S d c (k 0) (nablaDiffOp S (Y 0) (k 0)))
                m (fun i ↦ Y i.succ) (fun i ↦ k i.succ))
              (sobolevMem_basis b lam _ n) (sobolevMem_basis b lam _ n)
            change evalDiffOp b lam (d + ∑ i : Fin (m + 1), k i)
                ((leftAssocNablaDiffOp S (d + k 0)
                  (mulDiffOp S d c (k 0) (nablaDiffOp S (Y 0) (k 0)))
                  m (fun i ↦ Y i.succ) (fun i ↦ k i.succ)) ∘
                  Fin.cast (congrArg (· + 1) hK)) (b n) _ = _
            rw [h1]
            have hsub : ∀ (r : ℕ) (_ : r = k 0)
                (hp : sobolevMem b lam (d + r + ∑ i : Fin m, k i.succ) (b n)),
                evalDiffOp b lam (d + k 0 + ∑ i : Fin m, k i.succ)
                  (leftAssocNablaDiffOp S (d + k 0)
                    (mulDiffOp S d c (k 0) (nablaDiffOp S (Y 0) (k 0)))
                    m (fun i ↦ Y i.succ) (fun i ↦ k i.succ))
                  (b n) (sobolevMem_basis b lam _ n) =
                evalDiffOp b lam (d + r + ∑ i : Fin m, k i.succ)
                  (leftAssocNablaDiffOp S (d + r)
                    (mulDiffOp S d c r (nablaDiffOp S (Y 0) r))
                    m (fun i ↦ Y i.succ) (fun i ↦ k i.succ))
                  (b n) hp := by
              rintro _ rfl _; rfl
            exact hsub _ hk0 _
          dsimp only
          rw [hdiff, Fin.sum_univ_succ, pow_add, Fin.prod_univ_succ,
            simplexPartialSum_zero_coord, hk0]
          have hprod : ∏ j : Fin m,
                ((simplexPartialSum τ j.succ : ℂ) ^ (k j.succ) / ((k j.succ).factorial : ℂ)) =
              ∏ j : Fin m,
                ((simplexPartialSum τ' j : ℂ) ^ (k j.succ) / ((k j.succ).factorial : ℂ)) := by
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            rw [simplexPartialSum_fuse_first]
          rw [hprod]
          ring
      rw [hsum_decomp]
      set T : ℝ := ∑ i : Fin (m + 2), τ i
      have hsplit_eq : diffOpChainTrace S b lam c Y τ -
          ∑ k₀ : Fin (M + 1),
            ((-1 : ℂ) ^ k₀.1 * ((τ 0 : ℂ) ^ k₀.1 / (k₀.1.factorial : ℂ))) *
              ∑ k' ∈ boundedMultiIndices m (M - k₀.1),
                ((-1 : ℂ) ^ (∑ i : Fin m, k' i) *
                  ∏ j : Fin m,
                    ((simplexPartialSum τ' j : ℂ) ^ (k' j) / ((k' j).factorial : ℂ))) *
                hilbertTrace (diffOpHeat b lam ((d + k₀.1) + ∑ i : Fin m, k' i)
                  (leftAssocNablaDiffOp S (d + k₀.1)
                    (mulDiffOp S d c k₀.1 (nablaDiffOp S (Y 0) k₀.1)) m (fun i ↦ Y i.succ) k')
                  (∑ i, τ' i)) =
          (diffOpChainTrace S b lam c Y τ -
            ∑ k₀ : Fin (M + 1),
              ((-1 : ℂ) ^ k₀.1 * ((τ 0 : ℂ) ^ k₀.1 / (k₀.1.factorial : ℂ))) *
                diffOpChainTrace S b lam (mulDiffOp S d c k₀.1 (nablaDiffOp S (Y 0) k₀.1))
                  (fun i ↦ Y i.succ) τ') +
          ∑ k₀ : Fin (M + 1),
            ((-1 : ℂ) ^ k₀.1 * ((τ 0 : ℂ) ^ k₀.1 / (k₀.1.factorial : ℂ))) *
              (diffOpChainTrace S b lam (mulDiffOp S d c k₀.1 (nablaDiffOp S (Y 0) k₀.1))
                (fun i ↦ Y i.succ) τ' -
                ∑ k' ∈ boundedMultiIndices m (M - k₀.1),
                  ((-1 : ℂ) ^ (∑ i : Fin m, k' i) *
                    ∏ j : Fin m,
                      ((simplexPartialSum τ' j : ℂ) ^ (k' j) / ((k' j).factorial : ℂ))) *
                  hilbertTrace (diffOpHeat b lam ((d + k₀.1) + ∑ i : Fin m, k' i)
                    (leftAssocNablaDiffOp S (d + k₀.1)
                      (mulDiffOp S d c k₀.1 (nablaDiffOp S (Y 0) k₀.1)) m
                      (fun i ↦ Y i.succ) k')
                    (∑ i, τ' i))) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
      rw [hsplit_eq]
      refine (norm_add_le _ _).trans ?_
      rw [add_mul, Finset.sum_mul]
      refine add_le_add hstep0 ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k₀ _ ↦ ?_))
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast,
        Real.norm_of_nonneg (hτ 0)]
      have hτ0_le : τ 0 ≤ T :=
        Finset.single_le_sum (fun i _ ↦ hτ i) (Finset.mem_univ 0)
      have hcoeff_le :
          τ 0 ^ k₀.1 / (k₀.1.factorial : ℝ) ≤ T ^ k₀.1 / (k₀.1.factorial : ℝ) := by
        gcongr; exact hτ 0
      have hrec := hCfun k₀ τ' hτ'_nn
        (by rw [hsum_τ']; exact hsum) (by rw [hsum_τ']; exact hsum1)
      rw [hsum_τ'] at hrec ⊢
      have hmul_le := mul_le_mul hcoeff_le hrec (norm_nonneg _) (by positivity)
      refine hmul_le.trans_eq ?_
      have hk₀_le : k₀.1 ≤ M := Nat.le_of_lt_succ k₀.2
      have hexp :
          T ^ k₀.1 * T ^ ((((M - k₀.1 : ℕ) + 1 : ℝ) - ((d + k₀.1 : ℕ) : ℝ) - s) / 2) =
            T ^ (((M + 1 : ℝ) - (d : ℝ) - s) / 2) := by
        rw [← Real.rpow_natCast T k₀.1, ← Real.rpow_add hsum]
        congr 1
        rw [Nat.cast_sub hk₀_le, Nat.cast_add]
        ring
      calc T ^ k₀.1 / (k₀.1.factorial : ℝ) *
            (Cfun k₀ *
              T ^ ((((M - k₀.1 : ℕ) + 1 : ℝ) - ((d + k₀.1 : ℕ) : ℝ) - s) / 2))
          = Cfun k₀ / (k₀.1.factorial : ℝ) *
              (T ^ k₀.1 *
                T ^ ((((M - k₀.1 : ℕ) + 1 : ℝ) - ((d + k₀.1 : ℕ) : ℝ) - s) / 2)) := by
              ring
        _ = Cfun k₀ / (k₀.1.factorial : ℝ) * T ^ (((M + 1 : ℝ) - (d : ℝ) - s) / 2) := by
              rw [hexp]

/-- **Connes–Moscovici small-time asymptotic expansion for the even JLO cochain**:
for any regular even spectral triple `E`, degree `2q`, tuple `a : Fin (2 * q + 1) → A`, and
truncation order `M`, `jloCochain E b lam t q a` agrees with the `cmMultiIndexCoeff`-weighted
finite sum over `|k| ≤ M` up to a uniform `O(t^{q + (M + 1 - s) / 2})` error on `(0, 1]`. -/
theorem jloCochain_asymptotic_expansion {κ : Type*} (E : EvenSpectralTriple A H)
    (hreg : PaperLib.SpectralTriple.IsRegular E.toSpectralTriple)
    (b : HilbertBasis κ ℂ H) (lam : κ → ℝ)
    (heig : ∀ n, ∃ hn : b n ∈ E.dirac.domain, E.dirac ⟨b n, hn⟩ = (lam n : ℂ) • b n)
    (hfin : {k : κ | lam k = 0}.Finite) {s : ℝ} (hs : 0 ≤ s)
    (hsumm : Summable (fun k : κ ↦ if lam k = 0 then (0 : ℝ) else |lam k| ^ (-s)))
    (q : ℕ) (a : Fin (2 * q + 1) → A) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      ‖jloCochain E b lam t q a -
        ∑ k ∈ boundedMultiIndices (2 * q) M,
          ((-1 : ℂ) ^ (∑ i : Fin (2 * q), k i) * cmMultiIndexCoeff k *
            (t : ℂ) ^ (q + ∑ i : Fin (2 * q), k i)) *
          hilbertTrace (diffOpHeat b lam (∑ i : Fin (2 * q), k i)
            (mulLeftDiffOp (E.grading * E.rep (a 0))
              (nablaChainDiffOp E.toSpectralTriple (2 * q) (fun i ↦ a i.succ) k)) t)‖ ≤
        C * t ^ ((q : ℝ) + ((M + 1 : ℝ) - s) / 2) := by
  let S := E.toSpectralTriple
  let B : H →L[ℂ] H := E.grading * E.rep (a 0)
  let a' : Fin (2 * q) → A := fun i ↦ a i.succ
  let Y : Fin (2 * q) → (H →L[ℂ] H) := fun i ↦ S.commutator (a' i)
  have hB : IsSmoothFor (PaperLib.SpectralTriple.absDirac S) B :=
    isSmoothFor_mul (isSmoothFor_grading E b lam heig)
      (((PaperLib.SpectralTriple.isRegular_iff S).mp hreg (a 0)).1)
  have hY : ∀ i : Fin (2 * q), IsSmoothFor (PaperLib.SpectralTriple.absDirac S) (Y i) := fun i ↦
    ((PaperLib.SpectralTriple.isRegular_iff S).mp hreg (a' i)).2
  obtain ⟨C, hC0, hC⟩ := diffOpChainTrace_asymptotic_expansion S b lam heig hfin hs hsumm
    (2 * q) 0 M (c := fun _ : Fin 1 ↦ B) (fun _ ↦ hB) hY
  refine ⟨C / ((2 * q).factorial : ℝ), by positivity, fun {t} ht ht1 ↦ ?_⟩
  let f : (Fin (2 * q + 1) → ℝ) → ℂ := fun σ ↦
    cyclicChainTrace S b lam (Fin.cons B Y) 0 (fun i ↦ t * σ i)
  let g : (Fin (2 * q + 1) → ℝ) → ℂ := fun σ ↦
    ∑ k ∈ boundedMultiIndices (2 * q) M,
      ((-1 : ℂ) ^ (∑ i : Fin (2 * q), k i) *
        ∏ j : Fin (2 * q),
          ((simplexPartialSum (fun i ↦ t * σ i) j : ℂ) ^ (k j) / ((k j).factorial : ℂ))) *
      hilbertTrace (diffOpHeat b lam (0 + ∑ i : Fin (2 * q), k i)
        (leftAssocNablaDiffOp S 0 (fun _ ↦ B) (2 * q) Y k) t)
  have hf_eq :
      ∀ σ, f σ = diffOpChainTrace S b lam (fun _ : Fin 1 ↦ B) Y (fun i ↦ t * σ i) :=
    fun σ ↦ by
      rw [diffOpChainTrace_def, Fin.sum_univ_one]
      have hz : (Fin.cons (0 : ℕ) (0 : Fin (2 * q) → ℕ) : Fin (2 * q + 1) → ℕ) = 0 := by
        ext i; cases i using Fin.cases <;> rfl
      simp only [Fin.val_zero, hz]; rfl
  have hf_cont : ContinuousOn f (simplexSet (2 * q) 1) := by
    have hsm : ∀ i : Fin (2 * q + 1),
        IsSmoothFor (PaperLib.SpectralTriple.absDirac S)
          ((Fin.cons B Y : Fin (2 * q + 1) → (H →L[ℂ] H)) i) := fun i ↦ by
      cases i using Fin.cases with
      | zero => simpa using hB
      | succ j => simpa using hY j
    refine (continuousOn_cyclicChainTrace S b lam heig hfin hs hsumm hsm 0).comp
      (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)).continuousOn ?_
    intro σ hσ
    have hσ' := mem_simplexSet.mp hσ
    refine ⟨fun i ↦ mul_nonneg ht.le (hσ'.1 i), ?_⟩
    rw [← Finset.mul_sum, hσ'.2, mul_one]; exact ht
  have hg_cont : ContinuousOn g (simplexSet (2 * q) 1) := by
    refine continuousOn_finsetSum _ fun k _ ↦ ?_
    refine Continuous.continuousOn ?_
    refine (continuous_const.mul (continuous_finsetProd _ fun j _ ↦ ?_)).mul continuous_const
    have hps : Continuous (fun σ : Fin (2 * q + 1) → ℝ ↦
        simplexPartialSum (fun i ↦ t * σ i) j) := by
      simp_rw [simplexPartialSum_def]
      exact continuous_finsetSum _ fun x _ ↦ continuous_const.mul (continuous_apply x)
    exact ((Complex.continuous_ofReal.comp hps).pow (k j)).div_const _
  have hg_int : simplexIntegral (2 * q) g 1 =
      ∑ k ∈ boundedMultiIndices (2 * q) M,
        ((-1 : ℂ) ^ (∑ i : Fin (2 * q), k i) * cmMultiIndexCoeff k *
          (t : ℂ) ^ (∑ i : Fin (2 * q), k i)) *
        hilbertTrace (diffOpHeat b lam (∑ i : Fin (2 * q), k i)
          (mulLeftDiffOp B (nablaChainDiffOp S (2 * q) a' k)) t) := by
    have hsum_int : simplexIntegral (2 * q) g 1 =
        ∑ k ∈ boundedMultiIndices (2 * q) M,
          simplexIntegral (2 * q) (fun σ ↦
            ((-1 : ℂ) ^ (∑ i : Fin (2 * q), k i) *
              ∏ j : Fin (2 * q),
                ((simplexPartialSum (fun i ↦ t * σ i) j : ℂ) ^ (k j) /
                  ((k j).factorial : ℂ))) *
            hilbertTrace (diffOpHeat b lam (0 + ∑ i : Fin (2 * q), k i)
              (leftAssocNablaDiffOp S 0 (fun _ ↦ B) (2 * q) Y k) t)) 1 := by
      refine simplexIntegral_finset_sum (boundedMultiIndices (2 * q) M) zero_le_one fun k _ ↦ ?_
      refine Continuous.continuousOn ?_
      refine (continuous_const.mul (continuous_finsetProd _ fun j _ ↦ ?_)).mul continuous_const
      have hps : Continuous (fun σ : Fin (2 * q + 1) → ℝ ↦
          simplexPartialSum (fun i ↦ t * σ i) j) := by
        simp_rw [simplexPartialSum_def]
        exact continuous_finsetSum _ fun x _ ↦ continuous_const.mul (continuous_apply x)
      exact ((Complex.continuous_ofReal.comp hps).pow (k j)).div_const _
    rw [hsum_int]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfactor : ∀ σ : Fin (2 * q + 1) → ℝ,
        ((-1 : ℂ) ^ (∑ i : Fin (2 * q), k i) *
          ∏ j : Fin (2 * q),
            ((simplexPartialSum (fun i ↦ t * σ i) j : ℂ) ^ (k j) / ((k j).factorial : ℂ))) *
          hilbertTrace (diffOpHeat b lam (0 + ∑ i : Fin (2 * q), k i)
            (leftAssocNablaDiffOp S 0 (fun _ ↦ B) (2 * q) Y k) t) =
        ((-1 : ℂ) ^ (∑ i : Fin (2 * q), k i) * (t : ℂ) ^ (∑ i : Fin (2 * q), k i) *
          (∏ j : Fin (2 * q), ((k j).factorial : ℂ))⁻¹ *
          hilbertTrace (diffOpHeat b lam (0 + ∑ i : Fin (2 * q), k i)
            (leftAssocNablaDiffOp S 0 (fun _ ↦ B) (2 * q) Y k) t)) *
          ∏ j : Fin (2 * q), (simplexPartialSum σ j : ℂ) ^ (k j) := fun σ ↦ by
      have hprod : ∏ j : Fin (2 * q),
            ((simplexPartialSum (fun i ↦ t * σ i) j : ℂ) ^ (k j) / ((k j).factorial : ℂ)) =
          (t : ℂ) ^ (∑ i : Fin (2 * q), k i) *
            (∏ j : Fin (2 * q), ((k j).factorial : ℂ))⁻¹ *
            ∏ j : Fin (2 * q), (simplexPartialSum σ j : ℂ) ^ (k j) := by
        simp_rw [simplexPartialSum_scale, Complex.ofReal_mul, mul_pow, div_eq_mul_inv,
          Finset.prod_mul_distrib, ← Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
        ring
      rw [hprod]; ring
    simp_rw [hfactor]
    rw [simplexIntegral_const_mul, simplexIntegral_cmMonomial k zero_le_one, Complex.ofReal_one,
      one_pow, one_mul,
      diffOpHeat_leftAssoc_eq_mulLeft_nablaChain S hreg b lam heig hB (2 * q) a' k ht,
      cmMultiIndexCoeff_def, Finset.prod_mul_distrib, mul_inv]
    simp_rw [Finset.prod_inv_distrib]
    ring
  have hdiff_eq : jloCochain E b lam t q a -
      ∑ k ∈ boundedMultiIndices (2 * q) M,
        ((-1 : ℂ) ^ (∑ i : Fin (2 * q), k i) * cmMultiIndexCoeff k *
          (t : ℂ) ^ (q + ∑ i : Fin (2 * q), k i)) *
        hilbertTrace (diffOpHeat b lam (∑ i : Fin (2 * q), k i)
          (mulLeftDiffOp B (nablaChainDiffOp S (2 * q) a' k)) t) =
      (t : ℂ) ^ q * simplexIntegral (2 * q) (fun σ ↦ f σ - g σ) 1 := by
    rw [jloCochain_def, jloBracket_def, simplexIntegral_sub zero_le_one hf_cont hg_cont, mul_sub,
      hg_int, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_add]; ring
  rw [hdiff_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hbd := norm_simplexIntegral_le zero_le_one
    (mul_nonneg hC0 (Real.rpow_nonneg ht.le (((M + 1 : ℝ) - (0 : ℕ) - s) / 2)))
    (hf_cont.sub hg_cont) (fun σ hσ ↦ by
      have hσ' := mem_simplexSet.mp hσ
      have hsum_t : ∑ i : Fin (2 * q + 1), t * σ i = t := by
        rw [← Finset.mul_sum, hσ'.2, mul_one]
      have hle := hC (fun i ↦ t * σ i) (fun i ↦ mul_nonneg ht.le (hσ'.1 i))
        (by rw [hsum_t]; exact ht) (by rw [hsum_t]; exact ht1)
      rw [hsum_t, ← hf_eq σ] at hle
      exact hle)
  have hmul := mul_le_mul_of_nonneg_left hbd (pow_nonneg ht.le q)
  refine hmul.trans_eq ?_
  have hexp : t ^ q * t ^ (((M + 1 : ℝ) - (0 : ℕ) - s) / 2) =
      t ^ ((q : ℝ) + ((M + 1 : ℝ) - s) / 2) := by
    rw [← Real.rpow_natCast t q, ← Real.rpow_add ht]
    congr 1; simp
  rw [one_pow]
  calc t ^ q * (1 / ((2 * q).factorial : ℝ) * (C * t ^ (((M + 1 : ℝ) - (0 : ℕ) - s) / 2)))
      = C / ((2 * q).factorial : ℝ) *
          (t ^ q * t ^ (((M + 1 : ℝ) - (0 : ℕ) - s) / 2)) := by ring
    _ = C / ((2 * q).factorial : ℝ) * t ^ ((q : ℝ) + ((M + 1 : ℝ) - s) / 2) := by rw [hexp]

end MultiStepAsymptotics

end ConnesMoscovici
end TauCeti
