module

public import PaperLib.Probability.EmpiricalProcess.LinearSubgraph

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Polynomial Subgraph Growth and Pollard's $L^2(Q)$ Covering Theorem

General combinatorial and metric-entropy machinery extending
`PaperLib.Probability.EmpiricalProcess.LinearSubgraph`:

1. **Polynomial trace growth & subgraph invariance**: `HasPolynomialTraceGrowth` for set families
   $\mathcal{C} \subseteq \mathcal{P}(\alpha)$, closure under complementation, intersections,
   unions, family unions, monotone post-composition on `subgraphClass`, antitone post-composition
   on negation-symmetric classes, and positive affine rescaling.
2. **Pollard's Lemma II.25**: uniform $L^2(Q)$ packing and internal covering bounds
   `card_separated_l2Norm_le_of_hasPolynomialTraceGrowth`,
   `exists_finset_l2Covering_of_hasPolynomialTraceGrowth`, and
   `coveringNumber_toEmpiricalL2_le_of_hasPolynomialTraceGrowth` for uniformly bounded measurable
   function classes whose strict subgraphs satisfy `HasPolynomialTraceGrowth`, independent of the
   probability measure $Q$ and sample size $n$.

## Main declarations

- `ProbabilityTheory.HasPolynomialTraceGrowth`,
  `ProbabilityTheory.HasVCDimLe.hasPolynomialTraceGrowth`,
  `ProbabilityTheory.hasPolynomialTraceGrowth_singleton`,
  `ProbabilityTheory.hasPolynomialTraceGrowth_empty`,
  `ProbabilityTheory.HasPolynomialTraceGrowth.compl`,
  `ProbabilityTheory.HasPolynomialTraceGrowth.inter`,
  `ProbabilityTheory.HasPolynomialTraceGrowth.union`,
  `ProbabilityTheory.HasPolynomialTraceGrowth.union_family`,
  `ProbabilityTheory.HasPolynomialTraceGrowth.subgraphClass_comp_monotone`,
  `ProbabilityTheory.HasVCDimLe.subgraphClass_comp_monotone`,
  `ProbabilityTheory.HasPolynomialTraceGrowth.subgraphClass_pos_mul_add`,
  `ProbabilityTheory.HasPolynomialTraceGrowth.subgraphClass_comp_antitone`.
- `ProbabilityTheory.card_separated_l2Norm_le_of_hasPolynomialTraceGrowth`,
  `ProbabilityTheory.exists_finset_l2Covering_of_hasPolynomialTraceGrowth`,
  `ProbabilityTheory.coveringNumber_toEmpiricalL2_le_of_hasPolynomialTraceGrowth`,
  `ProbabilityTheory.exists_nontrivial_hasPolynomialTraceGrowth_and_l2Covering`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Polynomial Trace Growth, Boolean Closure, and Monotone Subgraph Invariance -/

section PolynomialTraceGrowth
variable {α : Type*}

/-- Polynomial tuple-trace growth bound: for every $N$ and $z : \mathrm{Fin}\,N \to \alpha$,
$|\mathcal{C}|_z| \le C (N + 1)^d$. -/
def HasPolynomialTraceGrowth (𝒞 : Set (Set α)) (C : ℝ) (d : ℕ) : Prop :=
  ∀ (N : ℕ) (z : Fin N → α), ((tupleTrace 𝒞 z).card : ℝ) ≤ C * ((N : ℝ) + 1) ^ d

/-- Definitional expansion of `HasPolynomialTraceGrowth`. -/
lemma hasPolynomialTraceGrowth_def (𝒞 : Set (Set α)) (C : ℝ) (d : ℕ) :
    HasPolynomialTraceGrowth 𝒞 C d =
      (∀ (N : ℕ) (z : Fin N → α), ((tupleTrace 𝒞 z).card : ℝ) ≤ C * ((N : ℝ) + 1) ^ d) :=
  rfl

/-- Characterization of `HasPolynomialTraceGrowth`. -/
@[simp, grind =] theorem hasPolynomialTraceGrowth_iff {𝒞 : Set (Set α)} {C : ℝ} {d : ℕ} :
    HasPolynomialTraceGrowth 𝒞 C d ↔
      ∀ (N : ℕ) (z : Fin N → α), ((tupleTrace 𝒞 z).card : ℝ) ≤ C * ((N : ℝ) + 1) ^ d :=
  Iff.rfl

/-- Subclass monotonicity of `HasPolynomialTraceGrowth`. -/
theorem HasPolynomialTraceGrowth.mono_left {𝒞 𝒟 : Set (Set α)} (hsub : 𝒞 ⊆ 𝒟) {C : ℝ} {d : ℕ}
    (h : HasPolynomialTraceGrowth 𝒟 C d) : HasPolynomialTraceGrowth 𝒞 C d := fun N z ↦
  (Nat.cast_le.mpr (Finset.card_le_card (tupleTrace_mono hsub z))).trans (h N z)

/-- Constant-factor monotonicity of `HasPolynomialTraceGrowth`. -/
theorem HasPolynomialTraceGrowth.mono_const {𝒞 : Set (Set α)} {C₁ C₂ : ℝ} {d : ℕ} (hC : C₁ ≤ C₂)
    (h : HasPolynomialTraceGrowth 𝒞 C₁ d) : HasPolynomialTraceGrowth 𝒞 C₂ d := fun N z ↦
  (h N z).trans (mul_le_mul_of_nonneg_right hC (by positivity))

/-- Degree monotonicity of `HasPolynomialTraceGrowth` (when $0 \le C$). -/
theorem HasPolynomialTraceGrowth.mono_dim {𝒞 : Set (Set α)} {C : ℝ} {d₁ d₂ : ℕ} (hC : 0 ≤ C)
    (hd : d₁ ≤ d₂) (h : HasPolynomialTraceGrowth 𝒞 C d₁) : HasPolynomialTraceGrowth 𝒞 C d₂ :=
  fun N z ↦ (h N z).trans <| mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) hd) hC

/-- Every VC-class of dimension $\le d$ satisfies `HasPolynomialTraceGrowth 𝒞 1 d`. -/
theorem HasVCDimLe.hasPolynomialTraceGrowth {𝒞 : Set (Set α)} {d : ℕ} (h : HasVCDimLe 𝒞 d) :
    HasPolynomialTraceGrowth 𝒞 1 d := fun N z ↦ by
  simpa using (Nat.cast_le (α := ℝ)).mpr (h.card_tupleTrace_le_add_one_pow z)

/-- Any singleton set family $\{S\}$ has constant trace growth $(1, 0)$. -/
theorem hasPolynomialTraceGrowth_singleton (S : Set α) :
    HasPolynomialTraceGrowth ({S} : Set (Set α)) 1 0 := fun N z ↦ by
  simp [card_tupleTrace_singleton]

/-- Empty set family has trace growth $(C, d)$ for any $C \ge 0$. -/
theorem hasPolynomialTraceGrowth_empty {C : ℝ} (hC : 0 ≤ C) (d : ℕ) :
    HasPolynomialTraceGrowth (∅ : Set (Set α)) C d := fun N z ↦ by
  rw [tupleTrace_empty, Finset.card_empty, Nat.cast_zero]; positivity

/-- Complement closure preserves `HasPolynomialTraceGrowth`. -/
theorem HasPolynomialTraceGrowth.compl {𝒞 : Set (Set α)} {C : ℝ} {d : ℕ}
    (h : HasPolynomialTraceGrowth 𝒞 C d) :
    HasPolynomialTraceGrowth ((Compl.compl : Set α → Set α) '' 𝒞) C d :=
  fun N z ↦ by
    let φ : Finset (Fin N) → Finset (Fin N) := fun s ↦ Finset.univ \ s
    have hsub : tupleTrace ((Compl.compl : Set α → Set α) '' 𝒞) z ⊆
        (tupleTrace 𝒞 z).image φ := fun s hs ↦ by
      obtain ⟨_, ⟨D₀, hD₀, rfl⟩, hEq⟩ := mem_tupleTrace_iff.mp hs
      have hD₀_mem : φ s ∈ tupleTrace 𝒞 z := mem_tupleTrace_iff.mpr ⟨D₀, hD₀, fun i ↦ by
        simp only [φ, Finset.mem_sdiff, Finset.mem_univ, true_and, hEq i, Set.mem_compl_iff,
          not_not]⟩
      refine Finset.mem_image.mpr ⟨φ s, hD₀_mem, ?_⟩
      ext i; simp [φ]
    exact ((Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card hsub).trans
      Finset.card_image_le)).trans (h N z)

/-- Pointwise intersection closure of `HasPolynomialTraceGrowth` adds degrees and multiplies
constants. -/
theorem HasPolynomialTraceGrowth.inter {𝒞₁ 𝒞₂ : Set (Set α)} {C₁ C₂ : ℝ} {d₁ d₂ : ℕ}
    (h₁ : HasPolynomialTraceGrowth 𝒞₁ C₁ d₁) (h₂ : HasPolynomialTraceGrowth 𝒞₂ C₂ d₂) :
    HasPolynomialTraceGrowth (Set.image2 (· ∩ ·) 𝒞₁ 𝒞₂) (C₁ * C₂) (d₁ + d₂) := fun N z ↦ by
  let _ := Classical.propDecidable
  have hsub : tupleTrace (Set.image2 (· ∩ ·) 𝒞₁ 𝒞₂) z ⊆
      (tupleTrace 𝒞₁ z ×ˢ tupleTrace 𝒞₂ z).image (fun p ↦ p.1 ∩ p.2) := fun s hs ↦ by
    obtain ⟨_, ⟨A, hA, B, hB, rfl⟩, hEq⟩ := mem_tupleTrace_iff.mp hs
    refine Finset.mem_image.mpr ⟨(Finset.univ.filter fun i ↦ z i ∈ A,
      Finset.univ.filter fun i ↦ z i ∈ B), Finset.mem_product.mpr
        ⟨filter_mem_tupleTrace hA z, filter_mem_tupleTrace hB z⟩, ?_⟩
    ext i; simp [hEq i]
  have hcard : ((tupleTrace (Set.image2 (· ∩ ·) 𝒞₁ 𝒞₂) z).card : ℝ) ≤
      ((tupleTrace 𝒞₁ z).card : ℝ) * ((tupleTrace 𝒞₂ z).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans_eq (Finset.card_product _ _))
  have hC₁ : 0 ≤ C₁ := by
    have h0 := h₁ 0 Fin.elim0
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at h0
    exact (Nat.cast_nonneg _).trans h0
  have hC₂ : 0 ≤ C₂ := by
    have h0 := h₂ 0 Fin.elim0
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at h0
    exact (Nat.cast_nonneg _).trans h0
  calc ((tupleTrace (Set.image2 (· ∩ ·) 𝒞₁ 𝒞₂) z).card : ℝ)
      ≤ ((tupleTrace 𝒞₁ z).card : ℝ) * ((tupleTrace 𝒞₂ z).card : ℝ) := hcard
    _ ≤ (C₁ * ((N : ℝ) + 1) ^ d₁) * (C₂ * ((N : ℝ) + 1) ^ d₂) :=
        mul_le_mul (h₁ N z) (h₂ N z) (Nat.cast_nonneg _) (mul_nonneg hC₁ (by positivity))
    _ = (C₁ * C₂) * ((N : ℝ) + 1) ^ (d₁ + d₂) := by rw [pow_add]; ring

/-- Pointwise union closure of `HasPolynomialTraceGrowth` adds degrees and multiplies constants. -/
theorem HasPolynomialTraceGrowth.union {𝒞₁ 𝒞₂ : Set (Set α)} {C₁ C₂ : ℝ} {d₁ d₂ : ℕ}
    (h₁ : HasPolynomialTraceGrowth 𝒞₁ C₁ d₁) (h₂ : HasPolynomialTraceGrowth 𝒞₂ C₂ d₂) :
    HasPolynomialTraceGrowth (Set.image2 (· ∪ ·) 𝒞₁ 𝒞₂) (C₁ * C₂) (d₁ + d₂) := by
  have heq : Set.image2 (· ∪ ·) 𝒞₁ 𝒞₂ =
      (Compl.compl : Set α → Set α) ''
        (Set.image2 (· ∩ ·) ((Compl.compl : Set α → Set α) '' 𝒞₁)
          ((Compl.compl : Set α → Set α) '' 𝒞₂)) := by
    ext S; simp only [Set.mem_image2, Set.mem_image]
    constructor
    · rintro ⟨A, hA, B, hB, rfl⟩
      exact ⟨Aᶜ ∩ Bᶜ, ⟨Aᶜ, ⟨A, hA, rfl⟩, Bᶜ, ⟨B, hB, rfl⟩, rfl⟩,
        by ext a; simp⟩
    · rintro ⟨_, ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩, rfl⟩
      exact ⟨A, hA, B, hB, by ext a; simp⟩
  rw [heq]
  exact (h₁.compl.inter h₂.compl).compl

/-- Union of two set families preserves `HasPolynomialTraceGrowth` by adding constants and taking
the maximum degree. -/
theorem HasPolynomialTraceGrowth.union_family {𝒞₁ 𝒞₂ : Set (Set α)} {C₁ C₂ : ℝ} {d₁ d₂ : ℕ}
    (h₁ : HasPolynomialTraceGrowth 𝒞₁ C₁ d₁) (h₂ : HasPolynomialTraceGrowth 𝒞₂ C₂ d₂) :
    HasPolynomialTraceGrowth (𝒞₁ ∪ 𝒞₂) (C₁ + C₂) (max d₁ d₂) := fun N z ↦ by
  have hsub : tupleTrace (𝒞₁ ∪ 𝒞₂) z ⊆ tupleTrace 𝒞₁ z ∪ tupleTrace 𝒞₂ z := fun s hs ↦ by
    obtain ⟨C, hC | hC, hEq⟩ := mem_tupleTrace_iff.mp hs
    · exact Finset.mem_union_left _ (mem_tupleTrace_iff.mpr ⟨C, hC, hEq⟩)
    · exact Finset.mem_union_right _ (mem_tupleTrace_iff.mpr ⟨C, hC, hEq⟩)
  have hcard : ((tupleTrace (𝒞₁ ∪ 𝒞₂) z).card : ℝ) ≤
      ((tupleTrace 𝒞₁ z).card : ℝ) + ((tupleTrace 𝒞₂ z).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hC₁ : 0 ≤ C₁ := by
    have h0 := h₁ 0 Fin.elim0
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at h0
    exact (Nat.cast_nonneg _).trans h0
  have hC₂ : 0 ≤ C₂ := by
    have h0 := h₂ 0 Fin.elim0
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at h0
    exact (Nat.cast_nonneg _).trans h0
  calc ((tupleTrace (𝒞₁ ∪ 𝒞₂) z).card : ℝ)
      ≤ ((tupleTrace 𝒞₁ z).card : ℝ) + ((tupleTrace 𝒞₂ z).card : ℝ) := hcard
    _ ≤ C₁ * ((N : ℝ) + 1) ^ max d₁ d₂ + C₂ * ((N : ℝ) + 1) ^ max d₁ d₂ :=
        add_le_add (h₁.mono_dim hC₁ (le_max_left d₁ d₂) N z)
          (h₂.mono_dim hC₂ (le_max_right d₁ d₂) N z)
    _ = (C₁ + C₂) * ((N : ℝ) + 1) ^ max d₁ d₂ := by ring

/-- Monotone post-composition preserves `HasPolynomialTraceGrowth` of strict subgraphs. -/
theorem HasPolynomialTraceGrowth.subgraphClass_comp_monotone {ℱ : Set (α → ℝ)} {C : ℝ} {d : ℕ}
    (h : HasPolynomialTraceGrowth (subgraphClass ℱ) C d) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    HasPolynomialTraceGrowth (subgraphClass ((fun f ↦ φ ∘ f) '' ℱ)) C d := by
  intro N z
  classical
  let T := tupleTrace (subgraphClass ((fun f ↦ φ ∘ f) '' ℱ)) z
  have hchoice : ∀ s ∈ T, ∃ f ∈ ℱ, ∀ i : Fin N, i ∈ s ↔ (z i).2 < φ (f (z i).1) := fun s hs ↦ by
    obtain ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, hEq⟩ := mem_tupleTrace_iff.mp hs
    exact ⟨f, hf, fun i ↦ by simpa [mem_subgraphSet_iff] using hEq i⟩
  choose f_of hf_mem hf_iff using hchoice
  let t' : Fin N → ℝ := fun i ↦
    if h₀ : ∃ s ∈ T, i ∉ s then
      if h₁ : ∃ s ∈ T, i ∈ s then
        (((T.filter (i ∉ ·)).attach.sup'
          (Finset.nonempty_iff_ne_empty.mpr fun hE ↦ by
            obtain ⟨s, hs, his⟩ := h₀
            have : ⟨s, Finset.mem_filter.mpr ⟨hs, his⟩⟩ ∈ (T.filter (i ∉ ·)).attach :=
              Finset.mem_attach _ _
            simp [hE] at this)
          (fun s ↦ f_of s.1 (Finset.mem_filter.mp s.2).1 (z i).1)) +
         ((T.filter (i ∈ ·)).attach.inf'
          (Finset.nonempty_iff_ne_empty.mpr fun hE ↦ by
            obtain ⟨s, hs, his⟩ := h₁
            have : ⟨s, Finset.mem_filter.mpr ⟨hs, his⟩⟩ ∈ (T.filter (i ∈ ·)).attach :=
              Finset.mem_attach _ _
            simp [hE] at this)
          (fun s ↦ f_of s.1 (Finset.mem_filter.mp s.2).1 (z i).1))) / 2
      else
        (T.attach.sup' (Finset.nonempty_iff_ne_empty.mpr fun hE ↦ by
          obtain ⟨s, hs, _⟩ := h₀
          have : ⟨s, hs⟩ ∈ T.attach := Finset.mem_attach _ _
          simp [hE] at this) (fun s ↦ f_of s.1 s.2 (z i).1)) + 1
    else
      if h₁ : ∃ s ∈ T, i ∈ s then
        (T.attach.inf' (Finset.nonempty_iff_ne_empty.mpr fun hE ↦ by
          obtain ⟨s, hs, _⟩ := h₁
          have : ⟨s, hs⟩ ∈ T.attach := Finset.mem_attach _ _
          simp [hE] at this) (fun s ↦ f_of s.1 s.2 (z i).1)) - 1
      else 0
  let z' : Fin N → α × ℝ := fun i ↦ ((z i).1, t' i)
  have hsub : T ⊆ tupleTrace (subgraphClass ℱ) z' := fun s hs ↦ by
    refine mem_tupleTrace_iff.mpr ⟨subgraphSet (f_of s hs),
      subgraphSet_mem_subgraphClass (hf_mem s hs), fun i ↦ ?_⟩
    simp only [mem_subgraphSet_iff, z']
    by_cases h₀ : ∃ s₀ ∈ T, i ∉ s₀
    · by_cases h₁ : ∃ s₁ ∈ T, i ∈ s₁
      · have hm_ne : (T.filter (i ∉ ·)).attach.Nonempty := by
          obtain ⟨s₀, hs₀, his₀⟩ := h₀
          exact ⟨⟨s₀, Finset.mem_filter.mpr ⟨hs₀, his₀⟩⟩, Finset.mem_attach _ _⟩
        have hM_ne : (T.filter (i ∈ ·)).attach.Nonempty := by
          obtain ⟨s₁, hs₁, his₁⟩ := h₁
          exact ⟨⟨s₁, Finset.mem_filter.mpr ⟨hs₁, his₁⟩⟩, Finset.mem_attach _ _⟩
        set m := (T.filter (i ∉ ·)).attach.sup' hm_ne
            (fun u ↦ f_of u.1 (Finset.mem_filter.mp u.2).1 (z i).1)
        set M := (T.filter (i ∈ ·)).attach.inf' hM_ne
            (fun u ↦ f_of u.1 (Finset.mem_filter.mp u.2).1 (z i).1)
        have ht'_eq : t' i = (m + M) / 2 := by simp [t', h₀, h₁, m, M]
        have hm_lt_M : m < M := by
          rw [Finset.sup'_lt_iff]
          rintro ⟨s₀, hs₀f⟩ _
          rw [Finset.lt_inf'_iff]
          rintro ⟨s₁, hs₁f⟩ _
          have hs₀ := (Finset.mem_filter.mp hs₀f).1
          have his₀ := (Finset.mem_filter.mp hs₀f).2
          have hs₁ := (Finset.mem_filter.mp hs₁f).1
          have his₁ := (Finset.mem_filter.mp hs₁f).2
          have hle0 : φ (f_of s₀ hs₀ (z i).1) ≤ (z i).2 :=
            not_lt.mp ((hf_iff s₀ hs₀ i).not.mp his₀)
          have hlt1 : (z i).2 < φ (f_of s₁ hs₁ (z i).1) := (hf_iff s₁ hs₁ i).mp his₁
          by_contra! hge
          exact (hle0.trans_lt hlt1).not_ge (hφ hge)
        rw [ht'_eq]
        constructor
        · intro his
          have hle_M : M ≤ f_of s hs (z i).1 := Finset.inf'_le
            (fun u : {x // x ∈ T.filter (i ∈ ·)} ↦ f_of u.1 (Finset.mem_filter.mp u.2).1 (z i).1)
            (Finset.mem_attach _ ⟨s, Finset.mem_filter.mpr ⟨hs, his⟩⟩)
          linarith
        · intro hlt; by_contra his
          have hle_m : f_of s hs (z i).1 ≤ m := Finset.le_sup'
            (fun u : {x // x ∈ T.filter (i ∉ ·)} ↦ f_of u.1 (Finset.mem_filter.mp u.2).1 (z i).1)
            (Finset.mem_attach _ ⟨s, Finset.mem_filter.mpr ⟨hs, his⟩⟩)
          linarith
      · have his : i ∉ s := fun hi ↦ h₁ ⟨s, hs, hi⟩
        have hT_ne : T.attach.Nonempty := ⟨⟨s, hs⟩, Finset.mem_attach _ _⟩
        have ht'_eq : t' i = (T.attach.sup' hT_ne (fun u ↦ f_of u.1 u.2 (z i).1)) + 1 := by
          simp [t', h₀, h₁]
        have hle : f_of s hs (z i).1 ≤ T.attach.sup' hT_ne (fun u ↦ f_of u.1 u.2 (z i).1) :=
          Finset.le_sup' (fun u : {x // x ∈ T} ↦ f_of u.1 u.2 (z i).1)
            (Finset.mem_attach _ ⟨s, hs⟩)
        rw [ht'_eq]; constructor <;> intro hbad
        · exact (his hbad).elim
        · linarith
    · have his : i ∈ s := by by_contra hi; exact h₀ ⟨s, hs, hi⟩
      have h₁ : ∃ s₁ ∈ T, i ∈ s₁ := ⟨s, hs, his⟩
      have hT_ne : T.attach.Nonempty := ⟨⟨s, hs⟩, Finset.mem_attach _ _⟩
      have ht'_eq : t' i = (T.attach.inf' hT_ne (fun u ↦ f_of u.1 u.2 (z i).1)) - 1 := by
        simp [t', h₀, h₁]
      have hle : T.attach.inf' hT_ne (fun u ↦ f_of u.1 u.2 (z i).1) ≤ f_of s hs (z i).1 :=
        Finset.inf'_le (fun u : {x // x ∈ T} ↦ f_of u.1 u.2 (z i).1)
          (Finset.mem_attach _ ⟨s, hs⟩)
      rw [ht'_eq]; exact ⟨fun _ ↦ by linarith, fun _ ↦ his⟩
  exact ((Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)).trans (h N z')

/-- Monotone post-composition preserves `HasVCDimLe` of `subgraphClass` (equivalently
`HasPseudoDimLe`). -/
theorem HasVCDimLe.subgraphClass_comp_monotone {ℱ : Set (α → ℝ)} {d : ℕ}
    (h : HasVCDimLe (subgraphClass ℱ) d) {φ : ℝ → ℝ} (hφ : Monotone φ) :
    HasVCDimLe (subgraphClass ((fun f ↦ φ ∘ f) '' ℱ)) d := by
  change HasPseudoDimLe ((fun f ↦ φ ∘ f) '' ℱ) d
  rw [hasPseudoDimLe_iff]
  intro x y hshat
  have hnot := hasPseudoDimLe_iff.mp h x
  choose g_of hg_mem hg_iff using fun γ ↦ hshat γ
  choose f_of hf_mem hf_eq using fun γ ↦ hg_mem γ
  let y' : Fin (d + 1) → ℝ := fun i ↦
    (((Finset.univ.filter fun γ : Fin (d + 1) → Bool ↦ γ i = false).sup'
      ⟨fun _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      fun γ ↦ f_of γ (x i)) +
     ((Finset.univ.filter fun γ : Fin (d + 1) → Bool ↦ γ i = true).inf'
      ⟨fun _ ↦ true, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      fun γ ↦ f_of γ (x i))) / 2
  refine hnot y' fun γ ↦ ⟨f_of γ, hf_mem γ, fun i ↦ ?_⟩
  set m := (Finset.univ.filter fun γ' : Fin (d + 1) → Bool ↦ γ' i = false).sup' _
      fun γ' ↦ f_of γ' (x i)
  set M := (Finset.univ.filter fun γ' : Fin (d + 1) → Bool ↦ γ' i = true).inf' _
      fun γ' ↦ f_of γ' (x i)
  have hm_lt_M : m < M := by
    rw [Finset.sup'_lt_iff]
    intro γ₀ hγ₀
    rw [Finset.lt_inf'_iff]
    intro γ₁ hγ₁
    have h0 : φ (f_of γ₀ (x i)) ≤ y i := by
      refine not_lt.mp fun hlt ↦ ?_
      have htrue : γ₀ i = true := (hg_iff γ₀ i).mp (by simpa [← hf_eq γ₀] using hlt)
      have hfalse : γ₀ i = false := (Finset.mem_filter.mp hγ₀).2
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse
    have h1 : y i < φ (f_of γ₁ (x i)) := by
      simpa [← hf_eq γ₁] using (hg_iff γ₁ i).mpr (Finset.mem_filter.mp hγ₁).2
    by_contra! hge
    exact (h0.trans_lt h1).not_ge (hφ hge)
  constructor
  · intro hlt
    by_contra hfalse
    have hgf : γ i = false := Bool.eq_false_iff.mpr hfalse
    have hle : f_of γ (x i) ≤ m := Finset.le_sup' (fun γ' ↦ f_of γ' (x i))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgf⟩)
    change (m + M) / 2 < f_of γ (x i) at hlt
    linarith
  · intro htrue
    have hle : M ≤ f_of γ (x i) := Finset.inf'_le (fun γ' ↦ f_of γ' (x i))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩)
    change (m + M) / 2 < f_of γ (x i)
    linarith

/-- Positive affine rescaling $f \mapsto (a f + b)$ preserves `HasPolynomialTraceGrowth` of strict
subgraphs. -/
theorem HasPolynomialTraceGrowth.subgraphClass_pos_mul_add {ℱ : Set (α → ℝ)} {C : ℝ} {d : ℕ}
    (h : HasPolynomialTraceGrowth (subgraphClass ℱ) C d) {a b : ℝ} (ha : 0 < a) :
    HasPolynomialTraceGrowth (subgraphClass ((fun f x ↦ a * f x + b) '' ℱ)) C d := by
  have hmono : Monotone (fun t : ℝ ↦ a * t + b) := fun _ _ hxy ↦ by nlinarith
  simpa [Function.comp_def] using h.subgraphClass_comp_monotone hmono

/-- Antitone post-composition of a negation-symmetric class preserves `HasPolynomialTraceGrowth`. -/
theorem HasPolynomialTraceGrowth.subgraphClass_comp_antitone {ℱ : Set (α → ℝ)} {C : ℝ} {d : ℕ}
    (hneg : HasPolynomialTraceGrowth (subgraphClass ((-·) '' ℱ)) C d) {φ : ℝ → ℝ}
    (hφ : Antitone φ) :
    HasPolynomialTraceGrowth (subgraphClass ((fun f ↦ φ ∘ f) '' ℱ)) C d := by
  have hmono : Monotone (fun t : ℝ ↦ φ (-t)) := fun _ _ hxy ↦ hφ (neg_le_neg hxy)
  have heq : (fun f ↦ φ ∘ f) '' ℱ = (fun g ↦ (fun t ↦ φ (-t)) ∘ g) '' ((-·) '' ℱ) := by
    ext g; simp [Function.comp_def]
  rw [heq]
  exact hneg.subgraphClass_comp_monotone hmono

end PolynomialTraceGrowth

/-! ### 2. Pollard's Lemma II.25: Uniform $L^2(Q)$ Covering of Polynomial-Subgraph Classes -/

section PollardLemmaII25
variable {α : Type*} [MeasurableSpace α]

private lemma volume_Ico_inter_Ioc {a b : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ 1) :
    (volume.restrict (Set.Ioc (0 : ℝ) 1)) (Set.Ico a b) = ENNReal.ofReal (b - a) := by
  rw [Measure.restrict_apply measurableSet_Ico]
  refine le_antisymm ?_ ?_
  · exact (measure_mono Set.inter_subset_left).trans_eq (Real.volume_Ico)
  · have hsub : Set.Ioo a b ⊆ Set.Ico a b ∩ Set.Ioc (0 : ℝ) 1 := fun t ⟨hat, htb⟩ ↦
      ⟨⟨hat.le, htb⟩, ⟨ha.trans_lt hat, htb.le.trans hb⟩⟩
    exact (Real.volume_Ioo (a := a) (b := b)).symm.trans_le (measure_mono hsub)

private lemma isProbabilityMeasure_restrict_Ioc_unit :
    IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc]; norm_num⟩

private lemma prod_real_symmDiff_subgraphSet_ge_l2Norm_sq (Q : Measure α) [IsProbabilityMeasure Q]
    {h₁ h₂ : α → ℝ} (hm₁ : Measurable h₁) (hm₂ : Measurable h₂)
    (h1_01 : ∀ a, h₁ a ∈ Set.Icc (0 : ℝ) 1) (h2_01 : ∀ a, h₂ a ∈ Set.Icc (0 : ℝ) 1) :
    let _ := isProbabilityMeasure_restrict_Ioc_unit
    let μ := Q.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))
    l2Norm Q (h₁ - h₂) ^ 2 ≤ μ.real (symmDiff (subgraphSet h₁) (subgraphSet h₂)) := by
  let _ := isProbabilityMeasure_restrict_Ioc_unit
  let μ₀ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let μ := Q.prod μ₀
  let E := symmDiff (subgraphSet h₁) (subgraphSet h₂)
  have hs₁ : MeasurableSet (subgraphSet h₁) :=
    measurableSet_lt measurable_snd (hm₁.comp measurable_fst)
  have hs₂ : MeasurableSet (subgraphSet h₂) :=
    measurableSet_lt measurable_snd (hm₂.comp measurable_fst)
  have hE_meas : MeasurableSet E := hs₁.symmDiff hs₂
  have hfiber (a : α) : (fun p : α × ℝ ↦ E.indicator (1 : α × ℝ → ℝ≥0∞) p) ∘ (a, ·) =
      (Set.Ico (min (h₁ a) (h₂ a)) (max (h₁ a) (h₂ a))).indicator (1 : ℝ → ℝ≥0∞) := by
    ext t
    simp only [Function.comp_apply, Set.indicator_apply, Pi.one_apply]
    have hiff : (a, t) ∈ E ↔ t ∈ Set.Ico (min (h₁ a) (h₂ a)) (max (h₁ a) (h₂ a)) := by
      simp only [E, Set.mem_symmDiff, mem_subgraphSet_iff, Set.mem_Ico]
      rcases le_total (h₁ a) (h₂ a) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
          · exact False.elim (h2 (h1.trans_le hle))
          · exact ⟨not_lt.mp h1, h2⟩
        · intro ⟨h1, h2⟩
          exact Or.inr ⟨h2, not_lt.mpr h1⟩
      · rw [min_eq_right hle, max_eq_left hle]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h2, h1⟩)
          · exact ⟨not_lt.mp h2, h1⟩
          · exact False.elim (h1 (h2.trans_le hle))
        · intro ⟨h1, h2⟩
          exact Or.inl ⟨h2, not_lt.mpr h1⟩
    split_ifs with hL <;> simp_all
  have hμE : μ E = ∫⁻ a : α, ENNReal.ofReal |h₁ a - h₂ a| ∂Q := by
    calc μ E = ∫⁻ p : α × ℝ, E.indicator 1 p ∂μ := (lintegral_indicator_one hE_meas).symm
      _ = ∫⁻ a : α, ∫⁻ t : ℝ, E.indicator 1 (a, t) ∂μ₀ ∂Q :=
          MeasureTheory.lintegral_prod _ (measurable_const.indicator hE_meas).aemeasurable
      _ = ∫⁻ a : α, ENNReal.ofReal |h₁ a - h₂ a| ∂Q := by
          refine lintegral_congr fun a ↦ ?_
          change ∫⁻ t : ℝ, (E.indicator 1 ∘ (a, ·)) t ∂μ₀ = _
          rw [hfiber a, lintegral_indicator_one measurableSet_Ico,
            volume_Ico_inter_Ioc (le_min (h1_01 a).1 (h2_01 a).1) min_le_max
              (max_le (h1_01 a).2 (h2_01 a).2), max_sub_min_eq_abs, abs_sub_comm]
  have hint_abs : Integrable (fun a ↦ |h₁ a - h₂ a|) Q := by
    refine (integrable_const (1 : ℝ)).mono' (hm₁.sub hm₂).norm.aestronglyMeasurable
      (ae_of_all Q fun a ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs, abs_sub_le_iff]
    exact ⟨by linarith [(h1_01 a).2, (h2_01 a).1], by linarith [(h2_01 a).2, (h1_01 a).1]⟩
  have hμE_real : μ.real E = ∫ a, |h₁ a - h₂ a| ∂Q := by
    have hle : ∫⁻ a : α, ENNReal.ofReal |h₁ a - h₂ a| ∂Q = ENNReal.ofReal (∫ a, |h₁ a - h₂ a| ∂Q) :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_abs
        (ae_of_all Q fun _ ↦ abs_nonneg _)).symm
    rw [Measure.real, hμE, hle, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hint_sq : Integrable (fun a ↦ (h₁ a - h₂ a) ^ 2) Q := by
    refine (integrable_const (1 : ℝ)).mono' ((hm₁.sub hm₂).pow_const 2).aestronglyMeasurable
      (ae_of_all Q fun a ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have habs : |h₁ a - h₂ a| ≤ 1 := abs_sub_le_iff.mpr
      ⟨by linarith [(h1_01 a).2, (h2_01 a).1], by linarith [(h2_01 a).2, (h1_01 a).1]⟩
    nlinarith [sq_abs (h₁ a - h₂ a), abs_nonneg (h₁ a - h₂ a)]
  rw [l2Norm_sq]
  calc ∫ a, (h₁ - h₂) a ^ 2 ∂Q ≤ ∫ a, |h₁ a - h₂ a| ∂Q := by
        refine integral_mono hint_sq hint_abs fun a ↦ ?_
        have habs : |h₁ a - h₂ a| ≤ 1 := abs_sub_le_iff.mpr
          ⟨by linarith [(h1_01 a).2, (h2_01 a).1], by linarith [(h2_01 a).2, (h1_01 a).1]⟩
        calc (h₁ a - h₂ a) ^ 2 = |h₁ a - h₂ a| * |h₁ a - h₂ a| := by rw [← sq_abs, sq]
          _ ≤ 1 * |h₁ a - h₂ a| := mul_le_mul_of_nonneg_right habs (abs_nonneg _)
          _ = |h₁ a - h₂ a| := one_mul _
    _ = μ.real E := hμE_real.symm

private lemma card_separated_le_of_hasPolynomialTraceGrowth_unit (Q : Measure α)
    [IsProbabilityMeasure Q] {ℱ : Set (α → ℝ)} (hm : ∀ f ∈ ℱ, Measurable f)
    (h01 : ∀ f ∈ ℱ, ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) {C : ℝ} (hC : 1 ≤ C) {d : ℕ}
    (htrace : HasPolynomialTraceGrowth (subgraphClass ℱ) C d) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) {S : Finset (α → ℝ)} (hS_sub : (S : Set (α → ℝ)) ⊆ ℱ)
    (hsep : ∀ f ∈ S, ∀ g ∈ S, f ≠ g → δ < l2Norm Q (f - g)) :
    (S.card : ℝ) ≤ (max 1 C) ^ (max 1 (2 * d)) * ((4 * (d : ℝ) + 3) / δ ^ 2) ^ (2 * d) := by
  let M : ℕ := S.card
  by_cases hM1 : M ≤ 1
  · have hM_le : (M : ℝ) ≤ 1 := by exact_mod_cast hM1
    have hpow1 : (1 : ℝ) ≤ (max 1 C) ^ (max 1 (2 * d)) :=
      one_le_pow₀ (le_max_left 1 C)
    have hpow2 : (1 : ℝ) ≤ ((4 * (d : ℝ) + 3) / δ ^ 2) ^ (2 * d) := by
      refine one_le_pow₀ ?_
      have hδsq : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0.le hδ1
      rw [one_le_div (sq_pos_of_pos hδ0)]
      linarith [Nat.cast_nonneg (α := ℝ) d]
    exact hM_le.trans (one_le_mul_of_one_le_of_one_le hpow1 hpow2)
  have hM2 : 2 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := by positivity
  let e : Fin M ≃ S := S.equivFin.symm
  let f : Fin M → α → ℝ := fun i ↦ (e i).1
  have hf_mem (i : Fin M) : f i ∈ ℱ := hS_sub (e i).2
  let N : ℕ := Nat.ceil (2 * Real.log (M : ℝ) / δ ^ 2) + 1
  let _ := isProbabilityMeasure_restrict_Ioc_unit
  let μ₀ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let μ := Q.prod μ₀
  let P_N : Measure (Fin N → α × ℝ) := Measure.pi fun _ : Fin N ↦ μ
  let badPair : Fin M → Fin M → Set (Fin N → α × ℝ) := fun i j ↦
    Set.univ.pi fun _ : Fin N ↦ (symmDiff (subgraphSet (f i)) (subgraphSet (f j)))ᶜ
  have hbad_meas (i j : Fin M) :
      MeasurableSet (symmDiff (subgraphSet (f i)) (subgraphSet (f j)))ᶜ :=
    ((measurableSet_lt measurable_snd ((hm _ (hf_mem i)).comp measurable_fst)).symmDiff
      (measurableSet_lt measurable_snd ((hm _ (hf_mem j)).comp measurable_fst))).compl
  have hbad_prob {i j : Fin M} (hij : i ≠ j) :
      P_N.real (badPair i j) ≤ Real.exp (-(N : ℝ) * δ ^ 2) := by
    have hΔ : δ ^ 2 ≤ μ.real (symmDiff (subgraphSet (f i)) (subgraphSet (f j))) := by
      have hlt : δ < l2Norm Q (f i - f j) :=
        hsep (f i) (e i).2 (f j) (e j).2 (fun hEq ↦ hij (e.injective (Subtype.ext hEq)))
      have hsq : δ ^ 2 < l2Norm Q (f i - f j) ^ 2 :=
        (sq_lt_sq₀ hδ0.le (l2Norm_nonneg Q _)).mpr hlt
      exact hsq.le.trans (prod_real_symmDiff_subgraphSet_ge_l2Norm_sq Q (hm _ (hf_mem i))
        (hm _ (hf_mem j)) (fun a ↦ h01 _ (hf_mem i) a) (fun a ↦ h01 _ (hf_mem j) a))
    have hpi : P_N (badPair i j) =
        ∏ _k : Fin N, μ (symmDiff (subgraphSet (f i)) (subgraphSet (f j)))ᶜ := by
      dsimp only [P_N, badPair]
      rw [Measure.pi_pi]
    have hpi_real : P_N.real (badPair i j) =
        (1 - μ.real (symmDiff (subgraphSet (f i)) (subgraphSet (f j)))) ^ N := by
      rw [Measure.real, hpi, ENNReal.toReal_prod, Finset.prod_const, Finset.card_fin]
      congr 1
      rw [measure_compl ((hbad_meas i j).of_compl) (measure_ne_top μ _), measure_univ,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
      rfl
    rw [hpi_real]
    have hμ_le_one : μ.real (symmDiff (subgraphSet (f i)) (subgraphSet (f j))) ≤ 1 := by
      rw [Measure.real, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have hbase_nn : 0 ≤ 1 - μ.real (symmDiff (subgraphSet (f i)) (subgraphSet (f j))) :=
      sub_nonneg.mpr hμ_le_one
    calc (1 - μ.real (symmDiff (subgraphSet (f i)) (subgraphSet (f j)))) ^ N
        ≤ (1 - δ ^ 2) ^ N := pow_le_pow_left₀ hbase_nn (by linarith) N
      _ ≤ (Real.exp (-δ ^ 2)) ^ N := pow_le_pow_left₀ (by nlinarith)
          (by linarith [Real.add_one_le_exp (-δ ^ 2)]) N
      _ = Real.exp (-(N : ℝ) * δ ^ 2) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  let offDiag := (Finset.univ : Finset (Fin M × Fin M)).filter fun p ↦ p.1 < p.2
  have hoffDiag_card : 2 * offDiag.card ≤ M * M := by
    have hdisj : Disjoint offDiag (offDiag.map ⟨Prod.swap, Prod.swap_injective⟩) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_map, Function.Embedding.coeFn_mk, Prod.exists, Prod.swap_prod_mk,
        offDiag, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      obtain ⟨c, d, hcd, heq⟩ := h2
      have := Prod.mk.inj heq
      omega
    have hsub : offDiag ∪ offDiag.map ⟨Prod.swap, Prod.swap_injective⟩ ⊆ Finset.univ :=
      Finset.subset_univ _
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin] at hc
    omega
  let badEvent : Set (Fin N → α × ℝ) := ⋃ p ∈ offDiag, badPair p.1 p.2
  have hbadEvent_lt : P_N.real badEvent < 1 := by
    have hsum := measureReal_biUnion_finset_le (μ := P_N) offDiag fun p ↦ badPair p.1 p.2
    have hterm : ∀ p ∈ offDiag, P_N.real (badPair p.1 p.2) ≤ Real.exp (-(N : ℝ) * δ ^ 2) :=
      fun p hp ↦ hbad_prob (Finset.mem_filter.mp hp).2.ne
    have hcomb : P_N.real badEvent ≤ (offDiag.card : ℝ) * Real.exp (-(N : ℝ) * δ ^ 2) := by
      refine hsum.trans ((Finset.sum_le_sum hterm).trans_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
    have hexp_lt : Real.exp (-(N : ℝ) * δ ^ 2) < ((M : ℝ) ^ 2)⁻¹ := by
      have hN_ge : 2 * Real.log (M : ℝ) / δ ^ 2 + 1 ≤ (N : ℝ) := by
        have := Nat.le_ceil (2 * Real.log (M : ℝ) / δ ^ 2)
        push_cast [N]; linarith
      have hN_gt : 2 * Real.log (M : ℝ) / δ ^ 2 < (N : ℝ) := by linarith
      have hmul : 2 * Real.log (M : ℝ) < (N : ℝ) * δ ^ 2 := by
        rwa [div_lt_iff₀ (sq_pos_of_pos hδ0)] at hN_gt
      have hneg : -(N : ℝ) * δ ^ 2 < -(2 * Real.log (M : ℝ)) := by linarith
      refine (Real.exp_lt_exp.mpr hneg).trans_eq ?_
      rw [Real.exp_neg, show 2 * Real.log (M : ℝ) = Real.log ((M : ℝ) ^ 2) by
        rw [Real.log_pow]; ring, Real.exp_log (sq_pos_of_pos hMpos)]
    have hcard_r : (offDiag.card : ℝ) ≤ (M : ℝ) ^ 2 / 2 := by
      have h1 : (2 : ℝ) * (offDiag.card : ℝ) ≤ (M : ℝ) ^ 2 := by
        exact_mod_cast hoffDiag_card.trans_eq (by ring)
      linarith
    have hstrict : (offDiag.card : ℝ) * Real.exp (-(N : ℝ) * δ ^ 2) < 1 := by
      rcases eq_or_lt_of_le (Nat.cast_nonneg (α := ℝ) offDiag.card) with hc0 | hcpos
      · simp [← hc0]
      · refine (mul_lt_mul_of_pos_left hexp_lt hcpos).trans_le ?_
        calc (offDiag.card : ℝ) * ((M : ℝ) ^ 2)⁻¹ ≤ ((M : ℝ) ^ 2 / 2) * ((M : ℝ) ^ 2)⁻¹ :=
              mul_le_mul_of_nonneg_right hcard_r (by positivity)
          _ = 1 / 2 := by field_simp [hMpos.ne']
          _ ≤ 1 := by norm_num
    exact hcomb.trans_lt hstrict
  have hexists_good : ∃ z : Fin N → α × ℝ, z ∉ badEvent := by
    by_contra! hall
    have huniv : badEvent = Set.univ := Set.eq_univ_iff_forall.mpr hall
    rw [huniv, probReal_univ] at hbadEvent_lt
    exact lt_irrefl (1 : ℝ) hbadEvent_lt
  obtain ⟨z, hz⟩ := hexists_good
  let Φ : Fin M → Finset (Fin N) := fun i ↦
    let _ := Classical.propDecidable
    Finset.univ.filter fun k ↦ z k ∈ subgraphSet (f i)
  have hΦ_mem (i : Fin M) : Φ i ∈ tupleTrace (subgraphClass ℱ) z :=
    mem_tupleTrace_iff.mpr ⟨subgraphSet (f i), subgraphSet_mem_subgraphClass (hf_mem i),
      fun k ↦ by let _ := Classical.propDecidable; simp [Φ]⟩
  have hΦ_inj : Function.Injective Φ := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hmem : (i, j) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hnot : z ∉ badPair i j := fun hbad ↦ hz (Set.mem_biUnion hmem hbad)
      simp only [badPair, Set.mem_univ_pi, Set.mem_compl_iff, not_forall, not_not] at hnot
      obtain ⟨k, hk⟩ := hnot
      have hk_iff : k ∈ Φ i ↔ k ∈ Φ j := by rw [hij]
      simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and] at hk_iff
      simp only [Set.mem_symmDiff] at hk
      exact hk.elim (fun ⟨h1, h2⟩ ↦ h2 (hk_iff.mp h1)) (fun ⟨h2, h1⟩ ↦ h1 (hk_iff.mpr h2))
    · have hmem : (j, i) ∈ offDiag := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hnot : z ∉ badPair j i := fun hbad ↦ hz (Set.mem_biUnion hmem hbad)
      simp only [badPair, Set.mem_univ_pi, Set.mem_compl_iff, not_forall, not_not] at hnot
      obtain ⟨k, hk⟩ := hnot
      have hk_iff : k ∈ Φ i ↔ k ∈ Φ j := by rw [hij]
      simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and] at hk_iff
      simp only [Set.mem_symmDiff] at hk
      exact hk.elim (fun ⟨h1, h2⟩ ↦ h2 (hk_iff.mpr h1)) (fun ⟨h2, h1⟩ ↦ h1 (hk_iff.mp h2))
  have hM_le_trace : (M : ℝ) ≤ ((tupleTrace (subgraphClass ℱ) z).card : ℝ) := by
    exact_mod_cast (show M ≤ (tupleTrace (subgraphClass ℱ) z).card from by
      simpa using Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin M))) Φ
        (fun i _ ↦ hΦ_mem i) fun i _ j _ hEq ↦ hΦ_inj hEq)
  have hN_plus_le : (N : ℝ) + 1 ≤ 2 * Real.log (M : ℝ) / δ ^ 2 + 3 := by
    have hceil : (Nat.ceil (2 * Real.log (M : ℝ) / δ ^ 2) : ℝ) <
        2 * Real.log (M : ℝ) / δ ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast [N]; linarith
  have hbound : (M : ℝ) ≤ C * (2 * Real.log (M : ℝ) / δ ^ 2 + 3) ^ d := by
    refine hM_le_trace.trans ((htrace N z).trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hN_plus_le d) (by linarith)
  rcases Nat.eq_zero_or_pos d with rfl | hdpos
  · simp only [mul_zero, pow_zero, mul_one, Nat.cast_zero, zero_add,
      Nat.max_zero, pow_one] at hbound ⊢
    exact hbound.trans (le_max_right 1 C)
  let y : ℝ := (M : ℝ) ^ ((2 * (d : ℝ))⁻¹)
  have hy_ge_one : 1 ≤ y := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ M)) (by positivity)
  have hy_pos : 0 < y := zero_lt_one.trans_le hy_ge_one
  have hy_pow : y ^ (2 * d) = (M : ℝ) := by
    dsimp [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    push_cast
    rw [inv_mul_cancel₀ (by positivity), Real.rpow_one]
  have hlogM : Real.log (M : ℝ) = 2 * (d : ℝ) * Real.log y := by
    rw [← hy_pow, Real.log_pow]; push_cast; ring
  have hlog_y : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hy_pos]
  have hN_y : 2 * Real.log (M : ℝ) / δ ^ 2 + 3 ≤ ((4 * (d : ℝ) + 3) / δ ^ 2) * y := by
    have hδsq : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0.le hδ1
    have h3 : 3 ≤ (3 / δ ^ 2) * y := by
      have h3δ : 3 ≤ 3 / δ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hδ0)).mpr (by linarith)
      nlinarith
    have h2 : 2 * Real.log (M : ℝ) / δ ^ 2 ≤ (4 * (d : ℝ) / δ ^ 2) * y := by
      rw [hlogM, show 2 * (2 * (d : ℝ) * Real.log y) / δ ^ 2 = (4 * (d : ℝ) / δ ^ 2) * Real.log y
        by ring]
      exact mul_le_mul_of_nonneg_left hlog_y (by positivity)
    linarith [show ((4 * (d : ℝ) + 3) / δ ^ 2) * y =
      (4 * (d : ℝ) / δ ^ 2) * y + (3 / δ ^ 2) * y by ring]
  have hC_pow : C ≤ C ^ d := le_self_pow₀ hC hdpos.ne'
  have hy2_pow : (y ^ 2) ^ d ≤ (C * ((4 * (d : ℝ) + 3) / δ ^ 2) * y) ^ d := by
    calc (y ^ 2) ^ d = y ^ (2 * d) := (pow_mul y 2 d).symm
      _ = (M : ℝ) := hy_pow
      _ ≤ C * (2 * Real.log (M : ℝ) / δ ^ 2 + 3) ^ d := hbound
      _ ≤ C ^ d * (((4 * (d : ℝ) + 3) / δ ^ 2) * y) ^ d :=
          mul_le_mul hC_pow (pow_le_pow_left₀ (by positivity) hN_y d)
            (by positivity) (by positivity)
      _ = (C * ((4 * (d : ℝ) + 3) / δ ^ 2) * y) ^ d := by rw [← mul_pow]; ring_nf
  have hy2_le : y ^ 2 ≤ C * ((4 * (d : ℝ) + 3) / δ ^ 2) * y :=
    le_of_pow_le_pow_left₀ hdpos.ne' (by positivity) hy2_pow
  have hy_le : y ≤ C * ((4 * (d : ℝ) + 3) / δ ^ 2) := by nlinarith
  have hy_pow_le : (M : ℝ) ≤ (C * ((4 * (d : ℝ) + 3) / δ ^ 2)) ^ (2 * d) :=
    hy_pow ▸ pow_le_pow_left₀ hy_pos.le hy_le (2 * d)
  refine hy_pow_le.trans ?_
  rw [mul_pow, show max 1 C = C from max_eq_right hC, show max 1 (2 * d) = 2 * d by omega]

/-- **Pollard's Lemma II.25 (packing bound)**: if $\mathcal{F}$ is uniformly bounded by $B$ and
its strict subgraphs satisfy `HasPolynomialTraceGrowth (subgraphClass ℱ) C d`, then any
$L^2(Q)$-$\varepsilon$-separated finite subset $S \subseteq \mathcal{F}$ has cardinality bounded
uniformly in the probability measure $Q$. -/
theorem card_separated_l2Norm_le_of_hasPolynomialTraceGrowth (Q : Measure α)
    [IsProbabilityMeasure Q] {ℱ : Set (α → ℝ)} (hm : ∀ f ∈ ℱ, Measurable f) {B : ℝ}
    (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) {C : ℝ} (hC : 1 ≤ C) {d : ℕ}
    (htrace : HasPolynomialTraceGrowth (subgraphClass ℱ) C d) {ε : ℝ} (hε : 0 < ε)
    {S : Finset (α → ℝ)} (hS_sub : (S : Set (α → ℝ)) ⊆ ℱ)
    (hsep : ∀ f ∈ S, ∀ g ∈ S, f ≠ g → ε < l2Norm Q (f - g)) :
    (S.card : ℝ) ≤
      (max 1 C) ^ (max 1 (2 * d)) *
        ((4 * (d : ℝ) + 3) * (max 1 (2 * B)) ^ 2 * (1 + ε⁻¹) ^ 2) ^ (2 * d) := by
  by_cases hεB : 2 * B < ε
  · have hM1 : S.card ≤ 1 := by
      by_contra hgt
      have : 1 < S.card := by omega
      obtain ⟨f, hf, g, hg, hne⟩ := Finset.one_lt_card.mp this
      have hle : l2Norm Q (f - g) ≤ 2 * B := by
        rw [l2Norm_def]
        refine (Real.sqrt_le_sqrt (integral_mono_of_nonneg (ae_of_all Q fun _ ↦ sq_nonneg _)
          (integrable_const ((2 * B) ^ 2)) (ae_of_all Q fun a ↦ ?_))).trans_eq ?_
        · have hfB := abs_le.mp (hbdd f (hS_sub hf) a)
          have hgB := abs_le.mp (hbdd g (hS_sub hg) a)
          have habs : |f a - g a| ≤ 2 * B := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
          change (f a - g a) ^ 2 ≤ (2 * B) ^ 2
          rw [← sq_abs (f a - g a)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        · rw [integral_const, probReal_univ, smul_eq_mul, one_mul,
            Real.sqrt_sq (by positivity)]
      exact (hsep f hf g hg hne).not_ge (hle.trans hεB.le)
    have hM_le : (S.card : ℝ) ≤ 1 := by exact_mod_cast hM1
    have hpow1 : (1 : ℝ) ≤ (max 1 C) ^ (max 1 (2 * d)) := one_le_pow₀ (le_max_left 1 C)
    have hpow2 : (1 : ℝ) ≤ ((4 * (d : ℝ) + 3) * (max 1 (2 * B)) ^ 2 * (1 + ε⁻¹) ^ 2) ^ (2 * d) := by
      refine one_le_pow₀ ?_
      have h1 : (1 : ℝ) ≤ 4 * (d : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) d]
      have h2 : (1 : ℝ) ≤ (max 1 (2 * B)) ^ 2 := one_le_pow₀ (le_max_left 1 (2 * B))
      have h3 : (1 : ℝ) ≤ (1 + ε⁻¹) ^ 2 := one_le_pow₀ (by linarith [inv_pos.mpr hε])
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    exact hM_le.trans (one_le_mul_of_one_le_of_one_le hpow1 hpow2)
  have hle2B : ε ≤ 2 * B := not_lt.mp hεB
  have hBpos : 0 < B := by linarith
  let scale : (α → ℝ) → α → ℝ := fun f a ↦ (f a + B) / (2 * B)
  let ℋ : Set (α → ℝ) := scale '' ℱ
  have hmH : ∀ h ∈ ℋ, Measurable h := by
    rintro _ ⟨f, hf, rfl⟩; exact ((hm f hf).add_const B).div_const (2 * B)
  have h01 : ∀ h ∈ ℋ, ∀ a, h a ∈ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨f, hf, rfl⟩ a
    have hab := abs_le.mp (hbdd f hf a)
    exact ⟨div_nonneg (by linarith) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith)⟩
  have htraceH : HasPolynomialTraceGrowth (subgraphClass ℋ) C d := by
    have heq : ℋ = (fun f x ↦ (2 * B)⁻¹ * f x + 1 / 2) '' ℱ := by
      ext h
      constructor
      · rintro ⟨f, hf, rfl⟩
        exact ⟨f, hf, by funext a; dsimp only [scale]; field_simp [hBpos.ne']⟩
      · rintro ⟨f, hf, rfl⟩
        exact ⟨f, hf, by funext a; dsimp only [scale]; field_simp [hBpos.ne']⟩
    rw [heq]
    exact htrace.subgraphClass_pos_mul_add (inv_pos.mpr (by positivity))
  classical
  let S' : Finset (α → ℝ) := S.image scale
  have hS'_sub : (S' : Set (α → ℝ)) ⊆ ℋ := by
    intro h hh
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hh)
    exact ⟨f, hS_sub hf, rfl⟩
  have hscale_diff (f g : α → ℝ) : l2Norm Q (scale f - scale g) = (2 * B)⁻¹ * l2Norm Q (f - g) := by
    have heq : scale f - scale g = ((2 * B)⁻¹ : ℝ) • (f - g) := by
      funext a; simp [scale, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq, l2Norm_smul, abs_of_pos (inv_pos.mpr (by positivity))]
  have hscale_inj : Set.InjOn scale (S : Set (α → ℝ)) := fun f hf g hg hEq ↦ by
    by_contra hne
    have hpos : 0 < l2Norm Q (scale f - scale g) := by
      rw [hscale_diff]
      exact mul_pos (inv_pos.mpr (by positivity)) (hε.trans (hsep f hf g hg hne))
    have hzero : l2Norm Q (scale f - scale g) = 0 := by rw [hEq, sub_self, l2Norm_zero]
    linarith
  have hcard_eq : S'.card = S.card := Finset.card_image_of_injOn hscale_inj
  let δ : ℝ := ε / (2 * B)
  have hδ0 : 0 < δ := div_pos hε (by positivity)
  have hδ1 : δ ≤ 1 := (div_le_one (by positivity)).mpr hle2B
  have hsep' : ∀ h₁ ∈ S', ∀ h₂ ∈ S', h₁ ≠ h₂ → δ < l2Norm Q (h₁ - h₂) := by
    rintro h₁ hh₁ h₂ hh₂ hne
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hh₁
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hh₂
    have hfg : f ≠ g := fun hEq ↦ hne (congrArg scale hEq)
    rw [hscale_diff, show (2 * B)⁻¹ * l2Norm Q (f - g) = l2Norm Q (f - g) / (2 * B) by ring]
    exact div_lt_div_of_pos_right (hsep f hf g hg hfg) (by positivity)
  have hunit := card_separated_le_of_hasPolynomialTraceGrowth_unit Q hmH h01 hC htraceH hδ0 hδ1
    hS'_sub hsep'
  rw [hcard_eq] at hunit
  refine hunit.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _)
    (by positivity))
  have h2B_le : 2 * B ≤ max 1 (2 * B) := le_max_right 1 (2 * B)
  have hinv_le : ε⁻¹ ≤ 1 + ε⁻¹ := by linarith
  calc (4 * (d : ℝ) + 3) / δ ^ 2
      = (4 * (d : ℝ) + 3) * (2 * B) ^ 2 * (ε⁻¹) ^ 2 := by
          dsimp [δ]; field_simp [hBpos.ne', hε.ne']
    _ ≤ (4 * (d : ℝ) + 3) * (max 1 (2 * B)) ^ 2 * (1 + ε⁻¹) ^ 2 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) h2B_le 2) (by positivity))
          (pow_le_pow_left₀ (by positivity) hinv_le 2) (by positivity) (by positivity)

/-- **Pollard's Lemma II.25 (existence of a finite internal $L^2(Q)$ cover)**: every bounded
measurable class $\mathcal{F}$ with polynomial subgraph growth admits a finite internal
$L^2(Q)$-$\varepsilon$-net of size bounded uniformly in $Q$. -/
theorem exists_finset_l2Covering_of_hasPolynomialTraceGrowth (Q : Measure α)
    [IsProbabilityMeasure Q] {ℱ : Set (α → ℝ)} (hℱ : ℱ.Nonempty) (hm : ∀ f ∈ ℱ, Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) {C : ℝ} (hC : 1 ≤ C) {d : ℕ}
    (htrace : HasPolynomialTraceGrowth (subgraphClass ℱ) C d) {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒢 : Finset (α → ℝ), 𝒢.Nonempty ∧ (∀ g ∈ 𝒢, g ∈ ℱ) ∧
      (𝒢.card : ℝ) ≤ (max 1 C) ^ (max 1 (2 * d)) *
        ((4 * (d : ℝ) + 3) * (max 1 (2 * B)) ^ 2 * (1 + ε⁻¹) ^ 2) ^ (2 * d) ∧
      ∀ f ∈ ℱ, ∃ g ∈ 𝒢, l2Norm Q (f - g) ≤ ε := by
  classical
  let K : ℝ := (max 1 C) ^ (max 1 (2 * d)) *
    ((4 * (d : ℝ) + 3) * (max 1 (2 * B)) ^ 2 * (1 + ε⁻¹) ^ 2) ^ (2 * d)
  let N_max : ℕ := Nat.floor K
  let IsSep (S : Finset (α → ℝ)) : Prop :=
    (∀ f ∈ S, f ∈ ℱ) ∧ ∀ f ∈ S, ∀ g ∈ S, f ≠ g → ε < l2Norm Q (f - g)
  have hle_N (S : Finset (α → ℝ)) (hS : IsSep S) : S.card ≤ N_max :=
    Nat.le_floor (card_separated_l2Norm_le_of_hasPolynomialTraceGrowth Q hm hB hbdd hC htrace hε
      hS.1 hS.2)
  let cards :=
    (Finset.range (N_max + 1)).filter fun k ↦ ∃ S : Finset (α → ℝ), S.card = k ∧ IsSep S
  have h1_mem : 1 ∈ cards := by
    obtain ⟨f₀, hf₀⟩ := hℱ
    have h1_sep : IsSep {f₀} := ⟨fun g hg ↦ by
        simp only [Finset.mem_singleton] at hg; exact hg ▸ hf₀,
      fun g hg h hh hne ↦ by simp_all⟩
    have h1_le : 1 ≤ N_max := by simpa using hle_N {f₀} h1_sep
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), ⟨{f₀}, Finset.card_singleton f₀, h1_sep⟩⟩
  let k_max := cards.max' ⟨1, h1_mem⟩
  have hk_max_mem := Finset.max'_mem cards ⟨1, h1_mem⟩
  obtain ⟨𝒢, h𝒢_card, h𝒢_sep⟩ := (Finset.mem_filter.mp hk_max_mem).2
  have hk_ge_1 : 1 ≤ k_max := Finset.le_max' cards 1 h1_mem
  have h𝒢_ne : 𝒢.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨𝒢, h𝒢_ne, h𝒢_sep.1, (Nat.cast_le.mpr (hle_N 𝒢 h𝒢_sep)).trans (Nat.floor_le ?_),
    fun f hf ↦ ?_⟩
  · positivity
  by_contra! hnot
  have hf_not : f ∉ 𝒢 := fun hmem ↦
    (hnot f hmem).not_ge (by rw [sub_self, l2Norm_zero]; exact hε.le)
  let 𝒢' := insert f 𝒢
  have h𝒢'_sep : IsSep 𝒢' := by
    refine ⟨fun g hg ↦ ?_, fun g₁ hg₁ g₂ hg₂ hne ↦ ?_⟩
    · rcases Finset.mem_insert.mp hg with rfl | hg <;> [exact hf; exact h𝒢_sep.1 g hg]
    · rcases Finset.mem_insert.mp hg₁ with h1 | h1 <;>
          rcases Finset.mem_insert.mp hg₂ with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · rw [h1]; exact hnot g₂ h2
      · rw [h2, ← l2Norm_neg, neg_sub]; exact hnot g₁ h1
      · exact h𝒢_sep.2 g₁ h1 g₂ h2 hne
  have h𝒢'_card : 𝒢'.card = k_max + 1 := by rw [Finset.card_insert_of_notMem hf_not, h𝒢_card]
  have hk1_le : k_max + 1 ≤ N_max := h𝒢'_card ▸ hle_N 𝒢' h𝒢'_sep
  have hk1_mem : k_max + 1 ∈ cards :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨𝒢', h𝒢'_card, h𝒢'_sep⟩⟩
  have := Finset.le_max' cards (k_max + 1) hk1_mem
  omega

/-- Specialized to a finite sample $x : \kappa \to \alpha$, `Metric.coveringNumber` in
`EmpiricalL2 x` enjoys the exact same measure-free Pollard bound. -/
theorem coveringNumber_toEmpiricalL2_le_of_hasPolynomialTraceGrowth {κ : Type*} [Fintype κ]
    [Nonempty κ] (x : κ → α) {ℱ : Set (α → ℝ)} (hm : ∀ f ∈ ℱ, Measurable f) {B : ℝ}
    (hB : 0 ≤ B) (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ B) {C : ℝ} (hC : 1 ≤ C) {d : ℕ}
    (htrace : HasPolynomialTraceGrowth (subgraphClass ℱ) C d) {ε : ℝ} (hε : 0 < ε) :
    ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ)).toNat : ℝ) ≤
      (max 1 C) ^ (max 1 (2 * d)) *
        ((4 * (d : ℝ) + 3) * (max 1 (2 * B)) ^ 2 * (1 + ε⁻¹) ^ 2) ^ (2 * d) := by
  classical
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ
  · simp only [Set.image_empty, Metric.coveringNumber_empty, ENat.toNat_zero, Nat.cast_zero]
    positivity
  let Q : Measure α := (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α)
  have hQ_norm {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
      l2Norm Q (f - g) = empiricalL2Dist x f g := by
    rw [l2Norm_def, empiricalL2Dist_def, empiricalExpectation_def]
    congr 1
    simpa only [Q, Pi.sub_apply, smul_eq_mul] using
      TauCeti.Probability.integral_empiricalMeasureOfFintype (x := x)
        (f := fun a ↦ (f a - g a) ^ 2) (((hf.sub hg).pow_const 2).stronglyMeasurable)
  obtain ⟨𝒢, _, h𝒢_sub, h𝒢_card, h𝒢_cov⟩ :=
    exists_finset_l2Covering_of_hasPolynomialTraceGrowth Q hℱ hm hB hbdd hC htrace hε
  let G : Set (EmpiricalL2 x) := toEmpiricalL2 x '' (𝒢 : Set (α → ℝ))
  have hG_sub : G ⊆ toEmpiricalL2 x '' ℱ := Set.image_mono h𝒢_sub
  have hG_cov : Metric.IsCover (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ) G := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨g, hg, hfg⟩ := h𝒢_cov f hf
    refine ⟨toEmpiricalL2 x g, ⟨g, hg, rfl⟩, ?_⟩
    change edist (toEmpiricalL2 x f) (toEmpiricalL2 x g) ≤ Real.toNNReal ε
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal ε hε.le]
    refine ENNReal.ofReal_le_ofReal ?_
    change empiricalL2Dist x f g ≤ ε
    simpa only [← hQ_norm (hm f hf) (hm g (h𝒢_sub g hg))] using hfg
  have hcov_le : Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ) ≤ G.encard :=
    hG_cov.coveringNumber_le_encard hG_sub
  have hG_encard : G.encard ≤ 𝒢.card :=
    (Set.encard_image_le (toEmpiricalL2 x) (𝒢 : Set (α → ℝ))).trans_eq
      (Set.encard_coe_eq_coe_finsetCard 𝒢)
  have hcov_nat : (Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ)).toNat ≤
      𝒢.card :=
    ENat.toNat_le_of_le_natCast (hcov_le.trans hG_encard)
  exact (Nat.cast_le.mpr hcov_nat).trans h𝒢_card

end PollardLemmaII25

/-! ### 3. Non-Vacuity Separation Witness on `ℝ` -/

section Witnesses

/-- Nontrivial separation witness on `ℝ`: closed left half-rays satisfy
`HasPolynomialTraceGrowth closedLeftHalfRays 1 1` with a non-degenerate `L^2` Pollard cover,
whereas the full powerset `Set.univ : Set (Set ℝ)` fails `HasPolynomialTraceGrowth _ 1 1`. -/
theorem exists_nontrivial_hasPolynomialTraceGrowth_and_l2Covering :
    Nontrivial ℝ ∧
      HasPolynomialTraceGrowth closedLeftHalfRays 1 1 ∧
      ¬ HasPolynomialTraceGrowth (Set.univ : Set (Set ℝ)) 1 1 ∧
      ∃ (Q : Measure ℝ) (_ : IsProbabilityMeasure Q) (ℱ : Set (ℝ → ℝ)),
        ℱ.Nonempty ∧ (∀ f ∈ ℱ, Measurable f) ∧ (∀ f ∈ ℱ, ∀ x, |f x| ≤ 1) ∧
        HasPolynomialTraceGrowth (subgraphClass ℱ) 1 1 ∧
        ∃ 𝒢 : Finset (ℝ → ℝ), 𝒢.Nonempty ∧ (∀ g ∈ 𝒢, g ∈ ℱ) ∧
          ∀ f ∈ ℱ, ∃ g ∈ 𝒢, l2Norm Q (f - g) ≤ 1 / 4 := by
  classical
  let f₀ : ℝ → ℝ := fun _ ↦ 0
  let f₁ : ℝ → ℝ := fun x ↦ if x ≤ 0 then 0 else 1
  let ℱ₀ : Finset (ℝ → ℝ) := {f₀, f₁}
  have hf₀_mem : f₀ ∈ (ℱ₀ : Set (ℝ → ℝ)) := Finset.mem_coe.mpr (Finset.mem_insert_self _ _)
  have hm : ∀ f ∈ (ℱ₀ : Set (ℝ → ℝ)), Measurable f := by
    rintro f hf
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hf) with rfl | hf1
    · exact measurable_const
    · rw [Finset.mem_singleton.mp hf1]
      exact Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hbdd : ∀ f ∈ (ℱ₀ : Set (ℝ → ℝ)), ∀ x, |f x| ≤ 1 := by
    rintro f hf x
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hf) with rfl | hf1
    · simp [f₀]
    · rw [Finset.mem_singleton.mp hf1]
      dsimp only [f₁]; split_ifs <;> norm_num
  have htr : HasPolynomialTraceGrowth (subgraphClass (ℱ₀ : Set (ℝ → ℝ))) 1 1 := by
    intro N z
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · have hsub0 : tupleTrace (subgraphClass (ℱ₀ : Set (ℝ → ℝ))) z ⊆ {∅} := by
        intro s _; simp [Finset.eq_empty_of_isEmpty s]
      have hc0 : ((tupleTrace (subgraphClass (ℱ₀ : Set (ℝ → ℝ))) z).card : ℝ) ≤ 1 := by
        exact_mod_cast (Finset.card_le_card hsub0).trans_eq (Finset.card_singleton _)
      norm_num at hc0 ⊢; exact hc0
    have hsub : tupleTrace (subgraphClass (ℱ₀ : Set (ℝ → ℝ))) z ⊆
        ℱ₀.image (fun f ↦
          let _ := Classical.propDecidable
          Finset.univ.filter fun i : Fin N ↦ z i ∈ subgraphSet f) := by
      intro s hs
      obtain ⟨_, ⟨f, hf, rfl⟩, hEq⟩ := mem_tupleTrace_iff.mp hs
      refine Finset.mem_image.mpr ⟨f, Finset.mem_coe.mp hf, ?_⟩
      ext i; let _ := Classical.propDecidable; simp [hEq i]
    have hc1 : ((tupleTrace (subgraphClass (ℱ₀ : Set (ℝ → ℝ))) z).card : ℝ) ≤ (ℱ₀.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
    have hc2 : (ℱ₀.card : ℝ) ≤ 2 := by exact_mod_cast Finset.card_insert_le _ _
    have hN1 : (2 : ℝ) ≤ 1 * ((N : ℝ) + 1) ^ 1 := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
      rw [pow_one]
      linarith
    exact hc1.trans (hc2.trans hN1)
  obtain ⟨𝒢, hne, hsub, _, hcov⟩ := exists_finset_l2Covering_of_hasPolynomialTraceGrowth
    (Measure.dirac (0 : ℝ)) ⟨f₀, hf₀_mem⟩ hm zero_le_one hbdd le_rfl htr
    (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨inferInstance, hasVCDimLe_closedLeftHalfRays_one.hasPolynomialTraceGrowth, fun huniv ↦ ?_,
    Measure.dirac (0 : ℝ), inferInstance, (ℱ₀ : Set (ℝ → ℝ)), ⟨f₀, hf₀_mem⟩, hm, hbdd, htr,
    𝒢, hne, hsub, hcov⟩
  have h3 := huniv 3 (fun i : Fin 3 ↦ (i : ℝ))
  have hfull : tupleTrace (Set.univ : Set (Set ℝ)) (fun i : Fin 3 ↦ (i : ℝ)) = Finset.univ := by
    ext s; simp only [mem_tupleTrace_iff, Set.mem_univ, true_and, Finset.mem_univ, iff_true]
    refine ⟨(fun i : Fin 3 ↦ (i : ℝ)) '' (s : Set (Fin 3)), fun i ↦ ⟨fun his ↦ ⟨i, his, rfl⟩,
      fun ⟨j, hjs, hji⟩ ↦ ?_⟩⟩
    have hij : j = i := Fin.ext (Nat.cast_injective (R := ℝ) hji)
    exact hij ▸ hjs
  rw [hfull, Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h3
  norm_num at h3

end Witnesses

end ProbabilityTheory
