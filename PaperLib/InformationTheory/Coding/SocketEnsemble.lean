module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.Distributions.Uniform

/-!
# Regular Bipartite Socket Configurations, Parity Identities, and Uniform Subset Laws

This module develops the universe-polymorphic `(k, j)`-regular bipartite Tanner-graph socket
configuration carrier over `ZMod 2`, indicator-vector active-socket parity characterizations,
deterministic row/column parity sum identities, and finite uniform probability and subset-preimage
laws, following Richardson and Urbanke (*Modern Coding Theory*, Cambridge University Press, 2008,
Sections 3.3–3.4), verified under standard Lean axioms.

## Main declarations

* `InformationTheory.BipartiteSocketConfig`: universe-polymorphic `(k, j)`-regular bipartite
  socket configuration `(R × Fin k) ≃ (C × Fin j)`, with transpose symmetry
  `BipartiteSocketConfig.symm` and binary projection `BipartiteSocketConfig.parityCheckMatrix`.
* `InformationTheory.socketIndicatorVec`, `InformationTheory.powersetCardEquivWeightShell`:
  binary indicator vector `1_U : α → ZMod 2`, weight-shell equivalence, active-socket parity
  syndrome characterizations, and deterministic all-ones row/column sum identities.
* `InformationTheory.socketUniformExpect`, `InformationTheory.socketUniformProb`,
  `InformationTheory.socketUniformExpect_equiv_preimage_finset`,
  `InformationTheory.socketUniformProb_equiv_preimage_finset`: finite uniform expectation and
  probability bridged to `MeasureTheory.Measure.uniformOfFinset`, product independence, Markov's
  inequality, and uniform subset-preimage laws under random bijections.
* `InformationTheory.exists_bipartiteSocketConfig_fin2_fin4_witness`: concrete non-degenerate
  `(4, 2)`-regular bipartite socket configuration witness on `Fin 2 × Fin 4`.

## Source correspondence

* T. Richardson and R. Urbanke, *Modern Coding Theory*, Cambridge University Press, 2008,
  Sections 3.3–3.4.
-/

public section

open scoped BigOperators Matrix Nat

namespace InformationTheory

/-! ### 1. Regular Bipartite Socket Configuration Carrier and Transpose Symmetry -/

section Carrier

/-- A `(k, j)`-regular bipartite Tanner-graph socket configuration matching `k` sockets on each
row `r : R` bijectively to `j` sockets on each column `c : C`. -/
@[ext]
structure BipartiteSocketConfig (R C : Type*) (k j : ℕ) where
  /-- The underlying bijection between row sockets `R × Fin k` and column sockets `C × Fin j`. -/
  toEquiv : (R × Fin k) ≃ (C × Fin j)

/-- Canonical equivalence between `BipartiteSocketConfig R C k j` and `(R × Fin k) ≃ (C × Fin j)`.
-/
def BipartiteSocketConfig.equivEquiv (R C : Type*) (k j : ℕ) :
    BipartiteSocketConfig R C k j ≃ ((R × Fin k) ≃ (C × Fin j)) :=
  ⟨BipartiteSocketConfig.toEquiv, BipartiteSocketConfig.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable {R C : Type*} {k j : ℕ}

@[simp, grind =]
theorem BipartiteSocketConfig.equivEquiv_apply (π : BipartiteSocketConfig R C k j) :
    BipartiteSocketConfig.equivEquiv R C k j π = π.toEquiv := by rfl

@[simp, grind =]
theorem BipartiteSocketConfig.equivEquiv_symm_apply (e : (R × Fin k) ≃ (C × Fin j)) :
    (BipartiteSocketConfig.equivEquiv R C k j).symm e = ⟨e⟩ := by rfl

/-- Decidable equality on `BipartiteSocketConfig R C k j` inherited from the socket bijection. -/
instance BipartiteSocketConfig.instDecidableEq [Fintype R] [DecidableEq C] :
    DecidableEq (BipartiteSocketConfig R C k j) :=
  Equiv.decidableEq (BipartiteSocketConfig.equivEquiv R C k j)

/-- Finite enumeration of `(k, j)`-regular bipartite socket configurations on finite index sets. -/
instance BipartiteSocketConfig.instFintype [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C] :
    Fintype (BipartiteSocketConfig R C k j) :=
  Fintype.ofEquiv ((R × Fin k) ≃ (C × Fin j)) (BipartiteSocketConfig.equivEquiv R C k j).symm

/-- A `(k, j)`-regular bipartite socket configuration exists iff `|R| * k = |C| * j`. -/
theorem BipartiteSocketConfig.nonempty_iff [Fintype R] [Fintype C] :
    Nonempty (BipartiteSocketConfig R C k j) ↔ Fintype.card R * k = Fintype.card C * j := by
  rw [(BipartiteSocketConfig.equivEquiv R C k j).nonempty_congr, ← Fintype.card_eq,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Under `|R| * k = |C| * j`, there are `(|C| * j)!` bipartite socket configurations. -/
theorem BipartiteSocketConfig.card_eq_factorial
    [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq C]
    (hbal : Fintype.card R * k = Fintype.card C * j) :
    Fintype.card (BipartiteSocketConfig R C k j) = (Fintype.card C * j)! := by
  have hcard : Fintype.card (R × Fin k) = Fintype.card (C × Fin j) := by
    simpa [Fintype.card_prod, Fintype.card_fin] using hbal
  rw [Fintype.card_congr (BipartiteSocketConfig.equivEquiv R C k j),
    Fintype.card_congr (Equiv.equivCongr (Fintype.equivOfCardEq hcard) (Equiv.refl _)),
    Fintype.card_perm, Fintype.card_prod, Fintype.card_fin]

/-- Dual socket configuration obtained by inverting the row-to-column socket bijection. -/
def BipartiteSocketConfig.symm (π : BipartiteSocketConfig R C k j) :
    BipartiteSocketConfig C R j k := ⟨π.toEquiv.symm⟩

@[simp, grind =]
theorem BipartiteSocketConfig.symm_toEquiv (π : BipartiteSocketConfig R C k j) :
    π.symm.toEquiv = π.toEquiv.symm := by rfl

@[simp, grind =]
theorem BipartiteSocketConfig.symm_symm (π : BipartiteSocketConfig R C k j) :
    π.symm.symm = π := by rfl

/-- Involution equivalence swapping rows with columns and socket degrees `k` with `j`. -/
def BipartiteSocketConfig.symmEquiv (R C : Type*) (k j : ℕ) :
    BipartiteSocketConfig R C k j ≃ BipartiteSocketConfig C R j k :=
  ⟨BipartiteSocketConfig.symm, BipartiteSocketConfig.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp]
theorem BipartiteSocketConfig.symmEquiv_apply (π : BipartiteSocketConfig R C k j) :
    BipartiteSocketConfig.symmEquiv R C k j π = π.symm := by rfl

@[simp]
theorem BipartiteSocketConfig.symmEquiv_symm_apply (π : BipartiteSocketConfig C R j k) :
    (BipartiteSocketConfig.symmEquiv R C k j).symm π = π.symm := by rfl

/-- Binary parity-check matrix `H(π) ∈ (ZMod 2)^{R × C}` of a socket configuration `π`, whose
`(r, c)` entry is the modulo-`2` count of parallel edges between row `r` and column `c`. -/
def BipartiteSocketConfig.parityCheckMatrix [DecidableEq C]
    (π : BipartiteSocketConfig R C k j) : Matrix R C (ZMod 2) :=
  Matrix.of fun r c ↦
    (((Finset.univ.filter fun a : Fin k ↦ (π.toEquiv (r, a)).1 = c).card : ℕ) : ZMod 2)

theorem BipartiteSocketConfig.parityCheckMatrix_def [DecidableEq C]
    (π : BipartiteSocketConfig R C k j) :
    π.parityCheckMatrix = Matrix.of fun r c ↦
      (((Finset.univ.filter fun a : Fin k ↦ (π.toEquiv (r, a)).1 = c).card : ℕ) : ZMod 2) := by rfl

@[simp, grind =]
theorem BipartiteSocketConfig.parityCheckMatrix_apply [DecidableEq C]
    (π : BipartiteSocketConfig R C k j) (r : R) (c : C) :
    π.parityCheckMatrix r c =
      (((Finset.univ.filter fun a : Fin k ↦ (π.toEquiv (r, a)).1 = c).card : ℕ) : ZMod 2) := by rfl

/-- Inverting a socket configuration transposes its binary parity-check matrix. -/
theorem BipartiteSocketConfig.parityCheckMatrix_symm [DecidableEq R] [DecidableEq C]
    (π : BipartiteSocketConfig R C k j) : π.symm.parityCheckMatrix = π.parityCheckMatrixᵀ := by
  ext c r
  rw [parityCheckMatrix_apply, Matrix.transpose_apply, parityCheckMatrix_apply, symm_toEquiv]
  congr 1; refine Finset.card_bij (fun b _ ↦ (π.toEquiv.symm (c, b)).2) ?_ ?_ ?_
  · intro b hb; rw [Finset.mem_filter] at hb ⊢
    have happ := congrArg π.toEquiv (Prod.ext hb.2 rfl :
      π.toEquiv.symm (c, b) = (r, (π.toEquiv.symm (c, b)).2))
    rw [Equiv.apply_symm_apply] at happ
    exact ⟨Finset.mem_univ _, (congrArg Prod.fst happ).symm⟩
  · intro b₁ hb₁ b₂ hb₂ heq; rw [Finset.mem_filter] at hb₁ hb₂
    exact congrArg Prod.snd (π.toEquiv.symm.injective (Prod.ext (hb₁.2.trans hb₂.2.symm) heq))
  · intro a ha; rw [Finset.mem_filter] at ha
    have hpair : (c, (π.toEquiv (r, a)).2) = π.toEquiv (r, a) := Prod.ext ha.2.symm rfl
    exact ⟨(π.toEquiv (r, a)).2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [hpair, Equiv.symm_apply_apply]⟩, by rw [hpair, Equiv.symm_apply_apply]⟩

end Carrier

/-! ### 2. Indicator Vectors, Active-Socket Parity, and Deterministic Row/Column Sums -/

section IndicatorAndParity

private lemma zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) x

private lemma natCast_zmod_two_eq_zero_iff (m : ℕ) : (m : ZMod 2) = 0 ↔ Even m := by
  rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma natCast_zmod_two_eq_one_iff (m : ℕ) : (m : ZMod 2) = 1 ↔ Odd m := by
  rw [← Nat.not_even_iff_odd, ← natCast_zmod_two_eq_zero_iff]
  rcases zmod_two_eq_zero_or_one (m : ZMod 2) with h | h <;> simp [h]

/-- Binary indicator vector `1_U : α → ZMod 2` of a coordinate finset `U`. -/
def socketIndicatorVec {α : Type*} [DecidableEq α] (U : Finset α) : α → ZMod 2 :=
  fun i ↦ if i ∈ U then 1 else 0

theorem socketIndicatorVec_def {α : Type*} [DecidableEq α] (U : Finset α) :
    socketIndicatorVec U = fun i ↦ if i ∈ U then 1 else 0 := by rfl

@[simp, grind =]
theorem socketIndicatorVec_apply {α : Type*} [DecidableEq α] (U : Finset α) (i : α) :
    socketIndicatorVec U i = if i ∈ U then 1 else 0 := by rfl

@[simp]
theorem socketIndicatorVec_empty {α : Type*} [DecidableEq α] :
    socketIndicatorVec (∅ : Finset α) = 0 := by ext i; simp

@[simp]
theorem socketIndicatorVec_univ {α : Type*} [Fintype α] [DecidableEq α] :
    socketIndicatorVec (Finset.univ : Finset α) = fun _ ↦ 1 := by ext i; simp

/-- Complementing a coordinate finset shifts its `ZMod 2` indicator vector by the all-ones word.
-/
theorem socketIndicatorVec_sdiff_univ {α : Type*} [Fintype α] [DecidableEq α] (U : Finset α) :
    socketIndicatorVec (Finset.univ \ U) = (fun _ ↦ 1) + socketIndicatorVec U := by
  ext i; by_cases hi : i ∈ U
  · simp only [socketIndicatorVec_apply, Finset.mem_sdiff, Finset.mem_univ, true_and, hi,
      not_true_eq_false, ↓reduceIte, Pi.add_apply]; decide
  · simp [hi]

theorem socketIndicatorVec_injective {α : Type*} [DecidableEq α] :
    Function.Injective (socketIndicatorVec (α := α)) := by
  intro U V h; ext i; have hi := congrFun h i
  by_cases hU : i ∈ U <;> by_cases hV : i ∈ V <;> simp [hU, hV] at hi ⊢

@[simp]
theorem hammingNorm_socketIndicatorVec {α : Type*} [Fintype α] [DecidableEq α] (U : Finset α) :
    hammingNorm (socketIndicatorVec U) = U.card := by
  unfold hammingNorm; congr 1; ext i; by_cases hi : i ∈ U <;> simp [hi]

theorem eq_socketIndicatorVec_support {α : Type*} [Fintype α] [DecidableEq α] (v : α → ZMod 2) :
    v = socketIndicatorVec (Finset.univ.filter fun i ↦ v i ≠ 0) := by
  ext i; rcases zmod_two_eq_zero_or_one (v i) with h | h <;> simp [h]

/-- Weight-`s` binary words in `α → ZMod 2` are the image of `s`-subsets under `socketIndicatorVec`.
-/
theorem filter_hammingNorm_eq_image_socketIndicatorVec {α : Type*} [Fintype α] [DecidableEq α]
    (s : ℕ) : (Finset.univ.filter fun v : α → ZMod 2 ↦ hammingNorm v = s) =
      (Finset.powersetCard s (Finset.univ : Finset α)).image socketIndicatorVec := by
  ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_powersetCard, Finset.subset_univ]
  exact ⟨fun hv ↦ ⟨Finset.univ.filter fun i ↦ v i ≠ 0, hv, (eq_socketIndicatorVec_support v).symm⟩,
    by rintro ⟨U, rfl, rfl⟩; exact hammingNorm_socketIndicatorVec U⟩

/-- Bijection between `s`-subsets of `α` and binary words `v : α → ZMod 2` of Hamming weight `s`.
-/
def powersetCardEquivWeightShell {α : Type*} [Fintype α] [DecidableEq α] (s : ℕ) :
    {U : Finset α // U ∈ Finset.powersetCard s (Finset.univ : Finset α)} ≃
      {v : α → ZMod 2 // hammingNorm v = s} :=
  ⟨fun U ↦ ⟨socketIndicatorVec U.1,
      (hammingNorm_socketIndicatorVec U.1).trans (Finset.mem_powersetCard.mp U.2).2⟩,
   fun v ↦ ⟨Finset.univ.filter fun i ↦ v.1 i ≠ 0,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, v.2⟩⟩,
   fun U ↦ by ext i; by_cases hi : i ∈ U.1 <;> simp [hi],
   fun v ↦ Subtype.ext (eq_socketIndicatorVec_support v.1).symm⟩

variable {R C : Type*} {k j : ℕ}

/-- Active-socket syndrome formula: entry `r` of `H(π) *ᵥ 1_U` is the modulo-`2` number of row-`r`
sockets mapped into `U × Fin j`. -/
theorem BipartiteSocketConfig.mulVec_socketIndicatorVec_apply [Fintype C] [DecidableEq C]
    (π : BipartiteSocketConfig R C k j) (U : Finset C) (r : R) :
    (π.parityCheckMatrix *ᵥ socketIndicatorVec U) r =
      (((Finset.univ.filter fun a : Fin k ↦ (π.toEquiv (r, a)).1 ∈ U).card : ℕ) : ZMod 2) := by
  simp only [Matrix.mulVec, dotProduct, parityCheckMatrix_apply, socketIndicatorVec_apply,
    mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, ← Nat.cast_sum]
  congr 1; rw [← Finset.card_biUnion]
  · congr 1; ext a; simp
  · intro c₁ _ c₂ _ hne; exact Finset.disjoint_left.mpr fun a ha₁ ha₂ ↦
      hne ((Finset.mem_filter.mp ha₁).2.symm.trans (Finset.mem_filter.mp ha₂).2)

theorem BipartiteSocketConfig.mulVec_socketIndicatorVec_eq_zero_iff [Fintype C] [DecidableEq C]
    (π : BipartiteSocketConfig R C k j) (U : Finset C) (r : R) :
    (π.parityCheckMatrix *ᵥ socketIndicatorVec U) r = 0 ↔
      Even (Finset.univ.filter fun a : Fin k ↦ (π.toEquiv (r, a)).1 ∈ U).card := by
  rw [π.mulVec_socketIndicatorVec_apply, natCast_zmod_two_eq_zero_iff]

theorem BipartiteSocketConfig.mulVec_socketIndicatorVec_eq_one_iff [Fintype C] [DecidableEq C]
    (π : BipartiteSocketConfig R C k j) (U : Finset C) (r : R) :
    (π.parityCheckMatrix *ᵥ socketIndicatorVec U) r = 1 ↔
      Odd (Finset.univ.filter fun a : Fin k ↦ (π.toEquiv (r, a)).1 ∈ U).card := by
  rw [π.mulVec_socketIndicatorVec_apply, natCast_zmod_two_eq_one_iff]

/-- Dual column-side active-socket formula for `H(π)ᵀ *ᵥ 1_S`. -/
theorem BipartiteSocketConfig.transpose_mulVec_socketIndicatorVec_apply
    [Fintype R] [DecidableEq R] [DecidableEq C]
    (π : BipartiteSocketConfig R C k j) (S : Finset R) (c : C) :
    (π.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S) c =
      (((Finset.univ.filter fun b : Fin j ↦ (π.toEquiv.symm (c, b)).1 ∈ S).card : ℕ) : ZMod 2) := by
  rw [← π.parityCheckMatrix_symm, π.symm.mulVec_socketIndicatorVec_apply, symm_toEquiv]

theorem BipartiteSocketConfig.transpose_mulVec_socketIndicatorVec_eq_zero_iff
    [Fintype R] [DecidableEq R] [DecidableEq C]
    (π : BipartiteSocketConfig R C k j) (S : Finset R) (c : C) :
    (π.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S) c = 0 ↔
      Even (Finset.univ.filter fun b : Fin j ↦ (π.toEquiv.symm (c, b)).1 ∈ S).card := by
  rw [π.transpose_mulVec_socketIndicatorVec_apply, natCast_zmod_two_eq_zero_iff]

theorem BipartiteSocketConfig.transpose_mulVec_socketIndicatorVec_eq_one_iff
    [Fintype R] [DecidableEq R] [DecidableEq C]
    (π : BipartiteSocketConfig R C k j) (S : Finset R) (c : C) :
    (π.parityCheckMatrixᵀ *ᵥ socketIndicatorVec S) c = 1 ↔
      Odd (Finset.univ.filter fun b : Fin j ↦ (π.toEquiv.symm (c, b)).1 ∈ S).card := by
  rw [π.transpose_mulVec_socketIndicatorVec_apply, natCast_zmod_two_eq_one_iff]

/-- Deterministic row-sum identity: `H(π) *ᵥ 1 = (k mod 2) · 1`. -/
@[simp]
theorem BipartiteSocketConfig.parityCheckMatrix_mulVec_ones [Fintype C] [DecidableEq C]
    (π : BipartiteSocketConfig R C k j) :
    π.parityCheckMatrix *ᵥ (fun _ ↦ 1) = fun _ ↦ (k : ZMod 2) := by
  ext r; rw [← socketIndicatorVec_univ, π.mulVec_socketIndicatorVec_apply]; simp

theorem BipartiteSocketConfig.parityCheckMatrix_mulVec_ones_of_even [Fintype C] [DecidableEq C]
    (π : BipartiteSocketConfig R C k j) (hk : Even k) :
    π.parityCheckMatrix *ᵥ (fun _ ↦ 1) = 0 := by
  rw [π.parityCheckMatrix_mulVec_ones]; ext r; exact (natCast_zmod_two_eq_zero_iff k).mpr hk

theorem BipartiteSocketConfig.parityCheckMatrix_mulVec_ones_of_odd [Fintype C] [DecidableEq C]
    (π : BipartiteSocketConfig R C k j) (hk : Odd k) :
    π.parityCheckMatrix *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  rw [π.parityCheckMatrix_mulVec_ones]; ext r; exact (natCast_zmod_two_eq_one_iff k).mpr hk

/-- Deterministic column-sum identity: `H(π)ᵀ *ᵥ 1 = (j mod 2) · 1`. -/
@[simp]
theorem BipartiteSocketConfig.transpose_parityCheckMatrix_mulVec_ones [Fintype R] [DecidableEq C]
    (π : BipartiteSocketConfig R C k j) :
    π.parityCheckMatrixᵀ *ᵥ (fun _ ↦ 1) = fun _ ↦ (j : ZMod 2) := by
  classical rw [← π.parityCheckMatrix_symm, π.symm.parityCheckMatrix_mulVec_ones]

theorem BipartiteSocketConfig.transpose_parityCheckMatrix_mulVec_ones_of_even
    [Fintype R] [DecidableEq C] (π : BipartiteSocketConfig R C k j) (hj : Even j) :
    π.parityCheckMatrixᵀ *ᵥ (fun _ ↦ 1) = 0 := by
  classical rw [← π.parityCheckMatrix_symm]; exact π.symm.parityCheckMatrix_mulVec_ones_of_even hj

theorem BipartiteSocketConfig.transpose_parityCheckMatrix_mulVec_ones_of_odd
    [Fintype R] [DecidableEq C] (π : BipartiteSocketConfig R C k j) (hj : Odd j) :
    π.parityCheckMatrixᵀ *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
  classical rw [← π.parityCheckMatrix_symm]; exact π.symm.parityCheckMatrix_mulVec_ones_of_odd hj

end IndicatorAndParity

/-! ### 3. Uniform Socket Distribution and Subset-Preimage Laws -/

section UniformLaws

/-- Expectation `(∑ ω : Ω, f ω) / |Ω|` under the uniform distribution on a finite type `Ω`. -/
noncomputable def socketUniformExpect {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)

/-- Uniform probability `|{ω : Ω | ω ∈ P}| / |Ω|` of an event `P : Set Ω` on a finite type `Ω`. -/
noncomputable def socketUniformProb {Ω : Type*} [Fintype Ω] (P : Set Ω) : ℝ := by
  classical exact ((Finset.univ.filter (· ∈ P)).card : ℝ) / (Fintype.card Ω : ℝ)

section UniformAPI

variable {Ω Ω₁ Ω₂ : Type*} [Fintype Ω] [Fintype Ω₁] [Fintype Ω₂]

theorem socketUniformExpect_def (f : Ω → ℝ) :
    socketUniformExpect f = (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ) := by rfl

theorem socketUniformProb_def (P : Set Ω) [DecidablePred (· ∈ P)] :
    socketUniformProb P = ((Finset.univ.filter (· ∈ P)).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold socketUniformProb; congr 3; ext ω; simp

/-- `socketUniformProb` agrees with `MeasureTheory.Measure.uniformOfFinset Finset.univ` on any
discrete measurable finite type. -/
theorem socketUniformProb_eq_uniformOfFinset_real
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (P : Set Ω) :
    socketUniformProb P =
      (MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset Ω)).real P := by
  classical rw [socketUniformProb_def, MeasureTheory.Measure.real_def,
    MeasureTheory.Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    Finset.card_univ, ENNReal.toReal_natCast]

theorem socketUniformProb_eq_expect_indicator (P : Set Ω) :
    socketUniformProb P = socketUniformExpect (P.indicator fun _ ↦ (1 : ℝ)) := by
  classical rw [socketUniformProb_def, socketUniformExpect_def]; congr 1; simp [Set.indicator_apply]

theorem socketUniformExpect_add (f g : Ω → ℝ) :
    socketUniformExpect (fun ω ↦ f ω + g ω) = socketUniformExpect f + socketUniformExpect g := by
  rw [socketUniformExpect_def, socketUniformExpect_def, socketUniformExpect_def,
    Finset.sum_add_distrib, add_div]

theorem socketUniformExpect_const_mul (c : ℝ) (f : Ω → ℝ) :
    socketUniformExpect (fun ω ↦ c * f ω) = c * socketUniformExpect f := by
  rw [socketUniformExpect_def, socketUniformExpect_def, ← Finset.mul_sum, mul_div_assoc]

theorem socketUniformExpect_div_const (f : Ω → ℝ) (c : ℝ) :
    socketUniformExpect (fun ω ↦ f ω / c) = socketUniformExpect f / c := by
  rw [socketUniformExpect_def, socketUniformExpect_def, ← Finset.sum_div, div_right_comm]

theorem socketUniformExpect_sum {ι : Type*} (s : Finset ι) (f : ι → Ω → ℝ) :
    socketUniformExpect (fun ω ↦ ∑ i ∈ s, f i ω) = ∑ i ∈ s, socketUniformExpect (f i) := by
  rw [socketUniformExpect_def, Finset.sum_comm, Finset.sum_div]; rfl

theorem socketUniformExpect_nonneg {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ socketUniformExpect f :=
  div_nonneg (Finset.sum_nonneg fun ω _ ↦ hf ω) (Nat.cast_nonneg _)

theorem socketUniformExpect_mono {f g : Ω → ℝ} (hfg : ∀ ω, f ω ≤ g ω) :
    socketUniformExpect f ≤ socketUniformExpect g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ ↦ hfg ω) (Nat.cast_nonneg _)

theorem socketUniformExpect_equiv (e : Ω₁ ≃ Ω₂) (f : Ω₂ → ℝ) :
    socketUniformExpect (fun ω₁ ↦ f (e ω₁)) = socketUniformExpect f := by
  rw [socketUniformExpect_def, socketUniformExpect_def, e.sum_comp, Fintype.card_congr e]

theorem socketUniformExpect_prod (f₁ : Ω₁ → ℝ) (f₂ : Ω₂ → ℝ) :
    socketUniformExpect (fun ω : Ω₁ × Ω₂ ↦ f₁ ω.1 * f₂ ω.2) =
      socketUniformExpect f₁ * socketUniformExpect f₂ := by
  rw [socketUniformExpect_def, socketUniformExpect_def, socketUniformExpect_def,
    Fintype.sum_prod_type, ← Finset.sum_mul_sum, Fintype.card_prod, Nat.cast_mul, div_mul_div_comm]

theorem socketUniformProb_nonneg (P : Set Ω) : 0 ≤ socketUniformProb P := by
  rw [socketUniformProb_eq_expect_indicator]
  exact socketUniformExpect_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω

theorem socketUniformProb_le_one (P : Set Ω) : socketUniformProb P ≤ 1 := by
  classical rw [socketUniformProb_def]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · simp [h0]
  · exact (div_le_one (Nat.cast_pos.mpr hpos)).mpr (by exact_mod_cast Finset.card_le_univ _)

theorem socketUniformProb_mono {P Q : Set Ω} (h : P ⊆ Q) :
    socketUniformProb P ≤ socketUniformProb Q := by
  rw [socketUniformProb_eq_expect_indicator, socketUniformProb_eq_expect_indicator]
  exact socketUniformExpect_mono fun ω ↦
    Set.indicator_le_indicator_of_subset h (fun _ ↦ zero_le_one) ω

theorem socketUniformProb_preimage_equiv (e : Ω₁ ≃ Ω₂) (P : Set Ω₂) :
    socketUniformProb (e ⁻¹' P) = socketUniformProb P := by
  rw [socketUniformProb_eq_expect_indicator, socketUniformProb_eq_expect_indicator]
  exact socketUniformExpect_equiv e (P.indicator fun _ ↦ (1 : ℝ))

/-- Product independence of `socketUniformProb` across Cartesian products of finite spaces. -/
theorem socketUniformProb_prod (P₁ : Set Ω₁) (P₂ : Set Ω₂) :
    socketUniformProb (P₁ ×ˢ P₂) = socketUniformProb P₁ * socketUniformProb P₂ := by
  rw [socketUniformProb_eq_expect_indicator, socketUniformProb_eq_expect_indicator,
    socketUniformProb_eq_expect_indicator, ← socketUniformExpect_prod]
  congr 1; ext ⟨ω₁, ω₂⟩; by_cases h₁ : ω₁ ∈ P₁ <;> by_cases h₂ : ω₂ ∈ P₂ <;> simp [h₁, h₂]

/-- Markov's inequality for nonnegative random variables under `socketUniformProb`. -/
theorem socketUniformProb_ge_le_div {f : Ω → ℝ} {a : ℝ} (ha : 0 < a) (hf : ∀ ω, 0 ≤ f ω) :
    socketUniformProb {ω | a ≤ f ω} ≤ socketUniformExpect f / a := by
  classical rw [socketUniformProb_def, socketUniformExpect_def, div_div,
    mul_comm (Fintype.card Ω : ℝ) a, ← div_div]
  refine div_le_div_of_nonneg_right ((le_div_iff₀ ha).mpr ?_) (Nat.cast_nonneg _)
  rw [mul_comm]
  calc a * ((Finset.univ.filter fun ω ↦ a ≤ f ω).card : ℝ)
      = ∑ _ω ∈ Finset.univ.filter (fun ω ↦ a ≤ f ω), a := by simp [mul_comm]
    _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω ↦ a ≤ f ω), f ω :=
        Finset.sum_le_sum fun ω hω ↦ (Finset.mem_filter.mp hω).2
    _ ≤ ∑ ω : Ω, f ω := Finset.sum_le_univ_sum_of_nonneg hf

end UniformAPI

private lemma card_equiv_preimage_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (hcard : Fintype.card α = Fintype.card β)
    {B : Finset β} {A : Finset α} (hAB : A.card = B.card) :
    (Finset.univ.filter fun e : α ≃ β ↦ (Finset.univ.filter fun a ↦ e a ∈ B) = A).card =
      B.card ! * (Fintype.card α - B.card)! := by
  have hAcBc : Fintype.card {a : α // a ∉ A} = Fintype.card {b : β // b ∉ B} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcard, hAB]
  let eSplit : ({a : α // a ∈ A} ≃ {b : β // b ∈ B}) × ({a : α // a ∉ A} ≃ {b : β // b ∉ B}) ≃
      {e : α ≃ β // (Finset.univ.filter fun a ↦ e a ∈ B) = A} :=
    { toFun := fun p ↦
        ⟨(Equiv.sumCompl (· ∈ A)).symm.trans ((p.1.sumCongr p.2).trans (Equiv.sumCompl (· ∈ B))), by
          ext a; simp only [Equiv.trans_apply]; by_cases ha : a ∈ A
          · simp [Equiv.sumCompl, ha, (p.1 ⟨a, ha⟩).2]
          · simp [Equiv.sumCompl, ha, (p.2 ⟨a, ha⟩).2]⟩
      invFun := fun ⟨e, he⟩ ↦
        (e.subtypeEquiv (fun a ↦ by simp [← he]),
         e.subtypeEquiv (fun a ↦ not_congr (by simp [← he])))
      left_inv := fun p ↦ by
        ext x
        · simp [Equiv.sumCompl]
        · simp [Equiv.sumCompl, x.2]
      right_inv := fun ⟨e, _⟩ ↦ by ext a; by_cases ha : a ∈ A <;> simp [Equiv.sumCompl, ha] }
  have hsub : (Finset.univ.filter fun e : α ≃ β ↦ (Finset.univ.filter fun a ↦ e a ∈ B) = A).card =
      Fintype.card {e : α ≃ β // (Finset.univ.filter fun a ↦ e a ∈ B) = A} :=
    (Fintype.card_of_subtype
      (Finset.univ.filter fun e : α ≃ β ↦ (Finset.univ.filter fun a ↦ e a ∈ B) = A)
      (fun _ ↦ by simp)).symm
  have heq1 : Fintype.card {a : α // a ∈ A} = Fintype.card {b : β // b ∈ B} := by simp [hAB]
  rw [hsub, ← Fintype.card_congr eSplit, Fintype.card_prod,
    Fintype.card_congr (Equiv.equivCongr (Fintype.equivOfCardEq heq1) (Equiv.refl _)),
    Fintype.card_congr (Equiv.equivCongr (Fintype.equivOfCardEq hAcBc) (Equiv.refl _)),
    Fintype.card_perm, Fintype.card_perm]
  simp [Fintype.card_subtype_compl, hcard]

/-- Uniform bijection subset-preimage expectation law: for `|α| = |β|` and fixed `B ⊆ β`, the
preimage `e⁻¹(B)` under a uniform bijection `e : α ≃ β` is uniform on `|B|`-subsets of `α`. -/
theorem socketUniformExpect_equiv_preimage_finset {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hcard : Fintype.card α = Fintype.card β) (B : Finset β) (g : Finset α → ℝ) :
    socketUniformExpect (fun e : α ≃ β ↦ g (Finset.univ.filter fun a ↦ e a ∈ B)) =
      (∑ A ∈ Finset.powersetCard B.card (Finset.univ : Finset α), g A) /
        ((Fintype.card α).choose B.card : ℝ) := by
  rw [socketUniformExpect_def]
  have hB_le : B.card ≤ Fintype.card α := hcard ▸ Finset.card_le_univ B
  have hmap : ∀ e : α ≃ β, (Finset.univ.filter fun a ↦ e a ∈ B) ∈
      Finset.powersetCard B.card (Finset.univ : Finset α) := fun e ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_bij (fun a _ ↦ e a)
      (fun a ha ↦ (Finset.mem_filter.mp ha).2) (fun _ _ _ _ h ↦ e.injective h)
      fun b hb ↦ ⟨e.symm b, by simp [hb], e.apply_symm_apply b⟩⟩
  have hsum : (∑ e : α ≃ β, g (Finset.univ.filter fun a ↦ e a ∈ B)) =
      ∑ A ∈ Finset.powersetCard B.card (Finset.univ : Finset α),
        ((B.card ! * (Fintype.card α - B.card)! : ℕ) : ℝ) * g A := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun e _ ↦ hmap e)]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [Finset.sum_congr rfl (fun e he ↦ by rw [(Finset.mem_filter.mp he).2]), Finset.sum_const,
      card_equiv_preimage_eq hcard (Finset.mem_powersetCard.mp hA).2, nsmul_eq_mul]
  have hfact : Fintype.card (α ≃ β) =
      (Fintype.card α).choose B.card * (B.card ! * (Fintype.card α - B.card)!) := by
    rw [Fintype.card_congr (Equiv.equivCongr (Fintype.equivOfCardEq hcard) (Equiv.refl _)),
      Fintype.card_perm, ← hcard, ← Nat.choose_mul_factorial_mul_factorial hB_le, mul_assoc]
  set K : ℝ := ((B.card ! * (Fintype.card α - B.card)! : ℕ) : ℝ)
  rw [hsum, ← Finset.mul_sum, hfact, Nat.cast_mul,
    mul_comm ((Fintype.card α).choose B.card : ℝ) K, mul_div_mul_left _ _ (by positivity : K ≠ 0)]

/-- Uniform bijection subset-preimage probability law for events `Q : Finset α → Prop`. -/
theorem socketUniformProb_equiv_preimage_finset {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (hcard : Fintype.card α = Fintype.card β) {B : Finset β} {M : ℕ} (hB : B.card = M)
    (Q : Finset α → Prop) [DecidablePred Q] :
    socketUniformProb {e : α ≃ β | Q (Finset.univ.filter fun a ↦ e a ∈ B)} =
      (((Finset.powersetCard M (Finset.univ : Finset α)).filter Q).card : ℝ) /
        ((Fintype.card α).choose M : ℝ) := by
  subst hB; rw [socketUniformProb_eq_expect_indicator]
  convert socketUniformExpect_equiv_preimage_finset hcard B
      (fun A ↦ if Q A then (1 : ℝ) else 0) using 2
  · ext e; simp [Set.indicator_apply]
  · simp [Finset.sum_boole]

/-- Concrete `(4, 2)`-regular bipartite socket configuration witness on `Fin 2 × Fin 4` whose
binary parity-check matrix is nonzero and annihilates the all-ones vector on both sides. -/
theorem exists_bipartiteSocketConfig_fin2_fin4_witness :
    ∃ π : BipartiteSocketConfig (Fin 2) (Fin 4) 4 2,
      Fintype.card (BipartiteSocketConfig (Fin 2) (Fin 4) 4 2) = 40320 ∧
      π.parityCheckMatrix ≠ 0 ∧
      π.parityCheckMatrix *ᵥ (fun _ ↦ 1) = 0 ∧
      π.parityCheckMatrixᵀ *ᵥ (fun _ ↦ 1) = 0 := by
  let e : (Fin 2 × Fin 4) ≃ (Fin 4 × Fin 2) :=
    { toFun := fun ⟨r, a⟩ ↦ (a, r)
      invFun := fun ⟨c, b⟩ ↦ (b, c)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine ⟨⟨e⟩, ?_, ?_, ?_, ?_⟩
  · rw [BipartiteSocketConfig.card_eq_factorial (by decide)]; decide
  · intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp only [BipartiteSocketConfig.parityCheckMatrix_apply, Matrix.zero_apply, e] at h00
    exact absurd h00 (by decide)
  · exact BipartiteSocketConfig.parityCheckMatrix_mulVec_ones_of_even ⟨e⟩ (by decide)
  · exact BipartiteSocketConfig.transpose_parityCheckMatrix_mulVec_ones_of_even ⟨e⟩ (by decide)

end UniformLaws

end InformationTheory
