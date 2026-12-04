module

public import PaperLib.Combinatorics.MatroidHodge.ChowChain

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chow Ring Degree Map and Weisner Mixed Intersection Formula

Constructs the canonical top-degree linear form `chowDegFull` and `chowDeg` on `ChowRing ℝ M` for
every finite loopless matroid `M` of rank `d + 1` via strong recursion on `d` using the global
Euler partial-derivative functional, establishes Gysin pushforward compatibility, proves Weisner's
theorem on `M.Flat`, and derives the mixed intersection identity
`mixedIntersection (chowPiece ℝ M) d (chowDeg M hd) hβ hα k hk = M.reducedCharCoeff k`.

## Main declarations
- `Matroid.tensorMulLinear`: tensor product of two `ℝ`-linear functionals.
- `Matroid.chowDegFull`, `Matroid.chowDeg`: canonical degree map on `ChowRing ℝ M` and
  `chowPiece ℝ M d`.
- `Matroid.chowDegFull_eq_zero_of_ne`, `Matroid.chowDegFull_flagMonomial`,
  `Matroid.chowDeg_flagMonomial`: degree vanishing and maximal-chain normalization.
- `Matroid.chowDegFull_chowGysinMap`, `Matroid.chowDegFull_mul_chowFlatClass`:
  Gysin compatibility and divisor-class evaluation.
- `Matroid.sum_weisner_flatMobius`, `Matroid.restrictFlat_flatMobius_bot_top`:
  Weisner's theorem and restriction Möbius invariance on `M.Flat`.
- `Matroid.chowDegFull_beta_pow_mul_alpha_pow`,
  `Matroid.mixedIntersection_chowDeg_eq_reducedCharCoeff`:
  exact recovery of `M.reducedCharCoeff k` as mixed intersection numbers.
-/

@[expose] public section

open Set Finset GradedAlgebra
open scoped TensorProduct

namespace Matroid

/-! ### 1. Partial-Derivative and Tensor-Functional Helpers -/

section PDerivHelpers
variable {α : Type*}

private lemma pderiv_prod_X {σ : Type*} [DecidableEq σ] (s : Finset σ) (G : σ) :
    MvPolynomial.pderiv G (∏ F ∈ s, (MvPolynomial.X F : MvPolynomial σ ℝ)) =
      if G ∈ s then ∏ F ∈ s.erase G, MvPolynomial.X F else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply,
      smul_eq_mul, smul_eq_mul, ih]
    by_cases hGa : G = a
    · subst hGa
      simp [hat, Finset.erase_insert hat]
    · have haG : a ≠ G := Ne.symm hGa
      by_cases hGt : G ∈ t
      · rw [ite_eq_right haG, mul_zero, add_zero, ite_eq_left hGt,
          ite_eq_left (Finset.mem_insert_of_mem hGt), Finset.erase_insert_of_ne haG,
          Finset.prod_insert (fun h ↦ hat (Finset.mem_of_mem_erase h))]
      · simp [hGa, haG, hGt]

private lemma pderiv_chowIncidenceForm {M : Matroid α} [M.Finite] (e : α) (G : M.ProperFlat)
    [Decidable (e ∈ (G.carrier : Set α))] :
    MvPolynomial.pderiv G (chowIncidenceForm ℝ M e) =
      if e ∈ (G.carrier : Set α) then 1 else 0 := by
  classical
  let _ := Fintype.ofFinite M.ProperFlat
  rw [chowIncidenceForm_eq_sum, map_sum]
  simp_rw [MvPolynomial.pderiv_X, Pi.single_apply]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Tensor product of two `ℝ`-linear functionals `f₁ : A →ₗ[ℝ] ℝ` and `f₂ : B →ₗ[ℝ] ℝ`. -/
noncomputable def tensorMulLinear {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (f₁ : A →ₗ[ℝ] ℝ) (f₂ : B →ₗ[ℝ] ℝ) :
    A ⊗[ℝ] B →ₗ[ℝ] ℝ :=
  TensorProduct.lift (LinearMap.mk₂ ℝ (fun a b ↦ f₁ a * f₂ b)
    (fun a₁ a₂ b ↦ by rw [map_add, add_mul])
    (fun c a b ↦ by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_assoc])
    (fun a b₁ b₂ ↦ by rw [map_add, mul_add])
    (fun c a b ↦ by rw [map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm]))

@[simp] lemma tensorMulLinear_tmul {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (f₁ : A →ₗ[ℝ] ℝ) (f₂ : B →ₗ[ℝ] ℝ) (a : A) (b : B) :
    tensorMulLinear f₁ f₂ (a ⊗ₜ[ℝ] b) = f₁ a * f₂ b := rfl

lemma tensorMulLinear_eq_zero_of_ne {A B : Type*} [CommRing A] [Algebra ℝ A]
    [CommRing B] [Algebra ℝ B] {𝒜 : ℕ → Submodule ℝ A} {ℬ : ℕ → Submodule ℝ B}
    {d₁ d₂ k : ℕ} (f₁ : A →ₗ[ℝ] ℝ) (f₂ : B →ₗ[ℝ] ℝ)
    (h1 : ∀ i, i ≠ d₁ → ∀ a ∈ 𝒜 i, f₁ a = 0) (h2 : ∀ j, j ≠ d₂ → ∀ b ∈ ℬ j, f₂ b = 0)
    (hk : k ≠ d₁ + d₂) {z : A ⊗[ℝ] B} (hz : z ∈ tensorPiece 𝒜 ℬ k) :
    tensorMulLinear f₁ f₂ z = 0 := by
  refine Submodule.span_induction (p := fun w _ ↦ tensorMulLinear f₁ f₂ w = 0) ?_ (map_zero _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun r _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hz
  rintro _ ⟨i, j, hij, a, ha, b, hb, rfl⟩
  rw [tensorMulLinear_tmul]
  by_cases hi : i = d₁
  · exact mul_eq_zero_of_right _ (h2 j (by omega) b hb)
  · exact mul_eq_zero_of_left (h1 i hi a ha) _

end PDerivHelpers

end Matroid

end

public section

open Set Finset GradedAlgebra
open scoped TensorProduct

namespace Matroid

/-! ### 2. Inductive Degree Map Construction via Euler Partial-Derivative Functional -/

section DegreeMap
variable {α : Type*}

private lemma chowDeg_chain_eval {M : Matroid α} [M.Finite] [M.Loopless] {m : ℕ}
    (hd : M.rank = (m + 1) + 1)
    (degL : ∀ G : M.ProperFlat, ChowRing ℝ (M ↾ (G : Set α)) →ₗ[ℝ] ℝ)
    (degR : ∀ G : M.ProperFlat, ChowRing ℝ (M ／ (G : Set α)) →ₗ[ℝ] ℝ)
    (hL0 : ∀ G : M.ProperFlat, ∀ k, k ≠ M.rk (G : Set α) - 1 →
      ∀ x ∈ chowPiece ℝ (M ↾ (G : Set α)) k, degL G x = 0)
    (hR0 : ∀ G : M.ProperFlat, ∀ k, k ≠ M.rank - M.rk (G : Set α) - 1 →
      ∀ x ∈ chowPiece ℝ (M ／ (G : Set α)) k, degR G x = 0)
    (hL1 : ∀ G : M.ProperFlat, ∀ s : Finset (M ↾ (G : Set α)).ProperFlat,
      IsChain (· ≤ ·) (s : Set (M ↾ (G : Set α)).ProperFlat) →
      s.card = M.rk (G : Set α) - 1 → degL G (chowFlagMonomial ℝ (M ↾ (G : Set α)) s) = 1)
    (hR1 : ∀ G : M.ProperFlat, ∀ s : Finset (M ／ (G : Set α)).ProperFlat,
      IsChain (· ≤ ·) (s : Set (M ／ (G : Set α)).ProperFlat) →
      s.card = M.rank - M.rk (G : Set α) - 1 → degR G (chowFlagMonomial ℝ (M ／ (G : Set α)) s) = 1)
    {s : Finset M.ProperFlat} (hs : IsChain (· ≤ ·) (s : Set M.ProperFlat))
    (hcard : s.card = m) (e₁ : α) (he₁ : e₁ ∈ M.E) (e₂ : α) (he₂ : e₂ ∈ M.E) :
    let _ := Fintype.ofFinite M.ProperFlat
    let _ := Classical.decPred (fun G : M.ProperFlat ↦ e₁ ∈ (G : Set α))
    let _ := Classical.decPred (fun G : M.ProperFlat ↦ e₂ ∈ (G : Set α))
    (∑ G ∈ Finset.univ.filter (fun G : M.ProperFlat ↦ e₁ ∈ (G : Set α)),
      tensorMulLinear (degL G) (degR G) (chowDivisorMap G (chowFlagMonomial ℝ M s))) =
    (∑ G ∈ Finset.univ.filter (fun G : M.ProperFlat ↦ e₂ ∈ (G : Set α)),
      tensorMulLinear (degL G) (degR G) (chowDivisorMap G (chowFlagMonomial ℝ M s))) := by
  classical
  let _ := Fintype.ofFinite M.ProperFlat
  obtain ⟨r₀, L, U, hr1, hrd, hLr, hUr, hLU, hLbot, hUtop, hR_eq, hF_side, hFL_ex, hFU_ex,
    _, hcomp_iff⟩ := chain_sub_one_gap hd (Nat.succ_pos m) hs (by simpa using hcard)
  let gapSet := Finset.univ.filter fun G : M.ProperFlat ↦ L < G.carrier ∧ G.carrier < U
  have hG_eval : ∀ G : M.ProperFlat,
      tensorMulLinear (degL G) (degR G) (chowDivisorMap G (chowFlagMonomial ℝ M s)) =
        if L < G.carrier ∧ G.carrier < U then (1 : ℝ)
        else if G.carrier = L then -((gapSet.card : ℝ) - 1)
        else if G.carrier = U then -1
        else 0 := by
    intro G
    let _ : (M ↾ (G : Set α)).Loopless := restrictProperFlat_loopless M G
    let _ : (M ／ (G : Set α)).Loopless := contractProperFlat_loopless M G
    by_cases hGs : G ∈ s
    · have hnotgap : ¬ (L < G.carrier ∧ G.carrier < U) := fun h ↦ ((hcomp_iff G).mpr h).1 hGs
      rw [ite_eq_right hnotgap]
      obtain ⟨s₁, s₂, hch1, hch2, hcard_sum, hmem1, hmem2, hphi_erase⟩ := chain_split_at hs hGs
      have hphi_s : chowDivisorMap G (chowFlagMonomial ℝ M s) =
          -((bergmanBetaClass ℝ (M ↾ (G : Set α)) *
              chowFlagMonomial ℝ (M ↾ (G : Set α)) s₁) ⊗ₜ[ℝ]
            chowFlagMonomial ℝ (M ／ (G : Set α)) s₂) -
          (chowFlagMonomial ℝ (M ↾ (G : Set α)) s₁ ⊗ₜ[ℝ]
            (bergmanAlphaClass ℝ (M ／ (G : Set α)) *
              chowFlagMonomial ℝ (M ／ (G : Set α)) s₂)) := by
        rw [← Finset.insert_erase hGs, chowFlagMonomial_insert ℝ M (Finset.notMem_erase G s),
          map_mul, chowDivisorMap_chowFlatClass_self, hphi_erase, sub_mul, neg_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [hphi_s, map_sub, map_neg, tensorMulLinear_tmul, tensorMulLinear_tmul]
      have hle1 : s₁.card ≤ M.rk (G : Set α) - 1 :=
        chain_card_le (by rw [restrictProperFlat_rank]; have := G.one_le_rk; omega) hch1
      have hle2 : s₂.card ≤ M.rank - M.rk (G : Set α) - 1 :=
        chain_card_le (by rw [contractProperFlat_rank]; have := G.rk_lt_rank; omega) hch2
      rcases hF_side G hGs with ⟨hGL, hGr⟩ | ⟨hUG, hGr⟩
      · have hs1_eq : s₁.card = M.rk (G : Set α) - 1 := by
          have hsub : Finset.Ico 1 (M.rk (G : Set α)) ⊆
              s₁.image (fun K : (M ↾ (G : Set α)).ProperFlat ↦
                (M ↾ (G : Set α)).rk (K : Set α)) := by
            intro r hr; obtain ⟨hr1', hrG⟩ := Finset.mem_Ico.mp hr
            have hr_mem : r ∈ s.image (fun F : M.ProperFlat ↦ M.rk (F : Set α)) := by
              rw [hR_eq]; exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨hr1', by omega⟩⟩
            obtain ⟨F, hFs, hFr⟩ := Finset.mem_image.mp hr_mem
            have hFG : F < G := (hs.total hFs hGs).elim
              (fun hle ↦ lt_of_le_of_ne hle fun hEq ↦ by subst hEq; omega)
              (fun hle ↦ absurd (M.rk_mono hle) (by omega))
            refine Finset.mem_image.mpr ⟨ProperFlat.restrictOfLt hFG,
              (hmem1 _).mpr (by rwa [ProperFlat.restrictEmb_restrictOfLt]), ?_⟩
            have hrr := ProperFlat.rk_restrictEmb G (ProperFlat.restrictOfLt hFG)
            rwa [ProperFlat.restrictEmb_restrictOfLt, hFr] at hrr
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injOn (chain_rk_injOn hch1), Nat.card_Ico] at hc; omega
        have hs2_eq : s₂.card = (M.rank - M.rk (G : Set α) - 1) - 1 := by
          have := G.one_le_rk; have := G.rk_lt_rank; omega
        have hbeta0 : degL G (bergmanBetaClass ℝ (M ↾ (G : Set α)) *
            chowFlagMonomial ℝ (M ↾ (G : Set α)) s₁) = 0 :=
          hL0 G (1 + s₁.card) (by omega) _ (SetLike.GradedMul.mul_mem
            (bergmanBetaClass_mem_chowPiece_one ℝ _) (chowFlagMonomial_mem_chowPiece ℝ _ s₁))
        rw [hbeta0, zero_mul, neg_zero, zero_sub, hL1 G s₁ hch1 hs1_eq, one_mul]
        let N := M ／ (G : Set α)
        have hdN : N.rank = (M.rank - M.rk (G : Set α) - 1) + 1 := by
          rw [contractProperFlat_rank]; have := G.rk_lt_rank; omega
        have hdN1 : 1 ≤ M.rank - M.rk (G : Set α) - 1 := by have := G.rk_lt_rank; omega
        obtain ⟨r₀', L', U', hr1', hrd', hLr', hUr', hLU', hLbot', hUtop', hR_eq', _, hFL_ex',
          hFU_ex', hother', hcomp_iff'⟩ := chain_sub_one_gap hdN hdN1 hch2 hs2_eq
        have hα := (eval_beta_and_alpha_mul_chain hdN1 (degR G) (hR1 G) hch2 hs2_eq
          hLr' hUr' hr1' hLU' hFL_ex' hFU_ex' hother' hcomp_iff').2
        rw [hα]
        have hr0_eq : r₀' = r₀ - M.rk (G : Set α) := by
          by_contra hne
          have hmem : r₀' + M.rk (G : Set α) ∈
              s.image (fun F : M.ProperFlat ↦ M.rk (F : Set α)) := by
            rw [hR_eq]
            exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
          obtain ⟨F, hFs, hFr⟩ := Finset.mem_image.mp hmem
          have hGF : G < F := (hs.total hGs hFs).elim
            (fun hle ↦ lt_of_le_of_ne hle fun hEq ↦ by subst hEq; omega)
            (fun hle ↦ absurd (M.rk_mono hle) (by omega))
          have hmem2' : r₀' ∈ s₂.image (fun K : N.ProperFlat ↦ N.rk (K : Set α)) := by
            refine Finset.mem_image.mpr ⟨ProperFlat.contractOfGt hGF,
              (hmem2 _).mpr (by rwa [ProperFlat.contractEmb_contractOfGt]), ?_⟩
            have hcr := ProperFlat.rk_contractEmb G (ProperFlat.contractOfGt hGF)
            rw [ProperFlat.contractEmb_contractOfGt, hFr] at hcr
            change N.rk ((ProperFlat.contractOfGt hGF : N.ProperFlat) : Set α) +
              M.rk (G : Set α) = r₀' + M.rk (G : Set α) at hcr
            omega
          rw [hR_eq'] at hmem2'; exact (Finset.mem_erase.mp hmem2').1 rfl
        by_cases hGeqL : G.carrier = L
        · rw [ite_eq_left hGeqL]
          have hrG : M.rk (G : Set α) = r₀ - 1 := by rw [← ProperFlat.coe_carrier, hGeqL, hLr]
          have hLb' : L' = ⊥ := hLbot'.mpr (by omega)
          rw [ite_eq_left hLb']
          let _ := Fintype.ofFinite N.ProperFlat
          have hcard_gap : ({K : N.ProperFlat | L' < K.carrier ∧ K.carrier < U'} :
              Set N.ProperFlat).ncard = gapSet.card := by
            rw [← Set.ncard_coe_finset]
            have hSet : ({K : N.ProperFlat | L' < K.carrier ∧ K.carrier < U'} : Set N.ProperFlat) =
                ((Finset.univ.filter fun K : N.ProperFlat ↦ L' < K.carrier ∧ K.carrier < U') :
                  Set N.ProperFlat) := by ext K; simp
            rw [hSet, Set.ncard_coe_finset, Set.ncard_coe_finset]
            refine Finset.card_bij (fun K _ ↦ G.contractEmb K) (fun K hK ↦ ?_)
              (fun _ _ _ _ h ↦ ProperFlat.contractEmb_injective G h) (fun H hH ↦ ?_)
            · have hK' := (Finset.mem_filter.mp hK).2
              have hKG : L < (G.contractEmb K).carrier := hGeqL ▸ G.lt_contractEmb K
              have hKU : (G.contractEmb K).carrier < U := by
                by_cases hUt : U = ⊤
                · rw [hUt]; exact (G.contractEmb K).lt_top
                · obtain ⟨FU, hFUs, hFUeq, _, _⟩ := hFU_ex hUt
                  have hGFU : G < FU := by
                    rw [← ProperFlat.carrier_lt_carrier, hGeqL, hFUeq]; exact hLU
                  let K_U : N.ProperFlat := ProperFlat.contractOfGt hGFU
                  have hKUrk : N.rk (K_U : Set α) = r₀' + 1 := by
                    have hcr := ProperFlat.rk_contractEmb G K_U
                    rw [ProperFlat.contractEmb_contractOfGt] at hcr
                    have hFUrk : M.rk (FU : Set α) = r₀ + 1 := by
                      rw [← ProperFlat.coe_carrier, hFUeq, hUr]
                    change N.rk (K_U : Set α) + M.rk (G : Set α) = M.rk (FU : Set α) at hcr
                    omega
                  have hUt' : U' ≠ ⊤ := fun h ↦ by
                    have := hUtop'.mp h; have := K_U.rk_lt_rank; rw [hdN] at this; omega
                  obtain ⟨FU', hFU's, hFU'eq, _, _⟩ := hFU_ex' hUt'
                  have hKU_eq : K_U = FU' := chain_rk_injOn hch2
                    ((hmem2 K_U).mpr (by simpa [K_U] using hFUs)) hFU's (by
                      dsimp only
                      change N.rk (K_U : Set α) = N.rk (FU' : Set α)
                      rw [hKUrk, ← ProperFlat.coe_carrier, hFU'eq, hUr'])
                  have hlt' : K < K_U := by
                    rw [hKU_eq, ← ProperFlat.carrier_lt_carrier, hFU'eq]; exact hK'.2
                  rw [← hFUeq, ProperFlat.carrier_lt_carrier,
                    ← ProperFlat.contractEmb_contractOfGt hGFU]
                  exact lt_of_le_of_ne ((ProperFlat.contractEmb_le_iff G).mpr hlt'.le)
                    fun hEq ↦ hlt'.ne (ProperFlat.contractEmb_injective G hEq)
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKG, hKU⟩
            · have hH' := (Finset.mem_filter.mp hH).2
              have hGH : G < H := by rw [← ProperFlat.carrier_lt_carrier, hGeqL]; exact hH'.1
              refine ⟨ProperFlat.contractOfGt hGH, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by rw [hLb']; exact (ProperFlat.contractOfGt hGH).bot_lt, ?_⟩,
                ProperFlat.contractEmb_contractOfGt hGH⟩
              by_cases hUt' : U' = ⊤
              · rw [hUt']; exact (ProperFlat.contractOfGt hGH).lt_top
              · obtain ⟨FU', hFU's, hFU'eq, _, _⟩ := hFU_ex' hUt'
                have hFU'_rk : M.rk ((G.contractEmb FU' : M.ProperFlat) : Set α) = r₀ + 1 := by
                  have hcr := ProperFlat.rk_contractEmb G FU'
                  have hFU'rk : N.rk (FU' : Set α) = r₀' + 1 := by
                    rw [← ProperFlat.coe_carrier, hFU'eq, hUr']
                  change N.rk (FU' : Set α) + M.rk (G : Set α) =
                    M.rk ((G.contractEmb FU' : M.ProperFlat) : Set α) at hcr
                  omega
                have hUt : U ≠ ⊤ := fun h ↦ by
                  have := hUtop.mp h; have := (G.contractEmb FU').rk_lt_rank; omega
                obtain ⟨FU, hFUs, hFUeq, _, _⟩ := hFU_ex hUt
                have hFU_eq : G.contractEmb FU' = FU := chain_rk_injOn hs ((hmem2 FU').mp hFU's)
                  hFUs (by dsimp only; rw [hFU'_rk, ← ProperFlat.coe_carrier, hFUeq, hUr])
                rw [← hFU'eq, ProperFlat.carrier_lt_carrier]
                have hle : H < G.contractEmb FU' := by
                  rw [hFU_eq, ← ProperFlat.carrier_lt_carrier, hFUeq]; exact hH'.2
                exact lt_of_le_of_ne ((ProperFlat.contractEmb_le_iff G).mp (by
                  rw [ProperFlat.contractEmb_contractOfGt]; exact hle.le)) fun hEq ↦
                  hle.ne (by rw [← hEq, ProperFlat.contractEmb_contractOfGt])
          rw [hcard_gap]
        · have hGneU : G.carrier ≠ U := fun hEq ↦ not_lt_of_ge hGL (hEq ▸ hLU)
          rw [ite_eq_right hGeqL, ite_eq_right hGneU]
          have h1 : M.rk (G : Set α) < M.rk (L : Set α) :=
            grade_strictMono (𝕆 := ℕ) (lt_of_le_of_ne hGL hGeqL)
          have hLnb' : L' ≠ ⊥ := fun h ↦ by have := hLbot'.mp h; omega
          rw [ite_eq_right hLnb', neg_zero]
      · have hs2_eq : s₂.card = M.rank - M.rk (G : Set α) - 1 := by
          have hsub : Finset.Icc 1 (M.rank - M.rk (G : Set α) - 1) ⊆
              s₂.image (fun K : (M ／ (G : Set α)).ProperFlat ↦
                (M ／ (G : Set α)).rk (K : Set α)) := by
            intro r hr; obtain ⟨hr1', hrm⟩ := Finset.mem_Icc.mp hr
            have hr_mem : r + M.rk (G : Set α) ∈
                s.image (fun F : M.ProperFlat ↦ M.rk (F : Set α)) := by
              rw [hR_eq]
              exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
            obtain ⟨F, hFs, hFr⟩ := Finset.mem_image.mp hr_mem
            have hGF : G < F := (hs.total hGs hFs).elim
              (fun hle ↦ lt_of_le_of_ne hle fun hEq ↦ by subst hEq; omega)
              (fun hle ↦ absurd (M.rk_mono hle) (by omega))
            refine Finset.mem_image.mpr ⟨ProperFlat.contractOfGt hGF,
              (hmem2 _).mpr (by rwa [ProperFlat.contractEmb_contractOfGt]), ?_⟩
            have hcr := ProperFlat.rk_contractEmb G (ProperFlat.contractOfGt hGF)
            rw [ProperFlat.contractEmb_contractOfGt, hFr] at hcr; omega
          have hc := Finset.card_le_card hsub
          rw [Finset.card_image_of_injOn (chain_rk_injOn hch2), Nat.card_Icc] at hc; omega
        have hs1_eq : s₁.card = (M.rk (G : Set α) - 1) - 1 := by
          have := G.one_le_rk; have := G.rk_lt_rank; omega
        have halpha0 : degR G (bergmanAlphaClass ℝ (M ／ (G : Set α)) *
            chowFlagMonomial ℝ (M ／ (G : Set α)) s₂) = 0 :=
          hR0 G (1 + s₂.card) (by omega) _ (SetLike.GradedMul.mul_mem
            (bergmanAlphaClass_mem_chowPiece_one ℝ _) (chowFlagMonomial_mem_chowPiece ℝ _ s₂))
        rw [halpha0, mul_zero, sub_zero, hR1 G s₂ hch2 hs2_eq, mul_one]
        let N := M ↾ (G : Set α)
        have hdN : N.rank = (M.rk (G : Set α) - 1) + 1 := by
          rw [restrictProperFlat_rank]; have := G.one_le_rk; omega
        have hdN1 : 1 ≤ M.rk (G : Set α) - 1 := by omega
        obtain ⟨r₀', L', U', hr1', hrd', hLr', hUr', hLU', _, hUtop', hR_eq', _, hFL_ex',
          hFU_ex', hother', hcomp_iff'⟩ := chain_sub_one_gap hdN hdN1 hch1 hs1_eq
        have hβ := (eval_beta_and_alpha_mul_chain hdN1 (degL G) (hL1 G) hch1 hs1_eq
          hLr' hUr' hr1' hLU' hFL_ex' hFU_ex' hother' hcomp_iff').1
        rw [hβ]
        have hr0_eq : r₀' = r₀ := by
          by_contra hne
          have hmem : r₀' ∈ s.image (fun F : M.ProperFlat ↦ M.rk (F : Set α)) := by
            rw [hR_eq]; exact Finset.mem_erase.mpr
              ⟨hne, Finset.mem_Icc.mpr ⟨hr1', by have := G.rk_lt_rank; omega⟩⟩
          obtain ⟨F, hFs, hFr⟩ := Finset.mem_image.mp hmem
          have hFG : F < G := (hs.total hFs hGs).elim
            (fun hle ↦ lt_of_le_of_ne hle fun hEq ↦ by subst hEq; omega)
            (fun hle ↦ absurd (M.rk_mono hle) (by omega))
          have hmem1' : r₀' ∈ s₁.image (fun K : N.ProperFlat ↦ N.rk (K : Set α)) := by
            refine Finset.mem_image.mpr ⟨ProperFlat.restrictOfLt hFG,
              (hmem1 _).mpr (by rwa [ProperFlat.restrictEmb_restrictOfLt]), ?_⟩
            have hrr := ProperFlat.rk_restrictEmb G (ProperFlat.restrictOfLt hFG)
            rwa [ProperFlat.restrictEmb_restrictOfLt, hFr] at hrr
          rw [hR_eq'] at hmem1'; exact (Finset.mem_erase.mp hmem1').1 rfl
        have hGneL : G.carrier ≠ L := fun hEq ↦ not_lt_of_ge hUG (hEq.symm ▸ hLU)
        rw [ite_eq_right hGneL]
        by_cases hGeqU : G.carrier = U
        · rw [ite_eq_left hGeqU]
          have hrG : M.rk (G : Set α) = r₀ + 1 := by rw [← ProperFlat.coe_carrier, hGeqU, hUr]
          rw [ite_eq_left (hUtop'.mpr (by omega))]
        · rw [ite_eq_right hGeqU]
          have h1 : M.rk (U : Set α) < M.rk (G : Set α) :=
            grade_strictMono (𝕆 := ℕ) (lt_of_le_of_ne hUG (Ne.symm hGeqU))
          have hUnt' : U' ≠ ⊤ := fun h ↦ by have := hUtop'.mp h; omega
          rw [ite_eq_right hUnt', neg_zero]
    · by_cases hgap : L < G.carrier ∧ G.carrier < U
      · rw [ite_eq_left hgap]
        have hcomp := (hcomp_iff G).mpr hgap
        have hins_ch : IsChain (· ≤ ·)
            ((insert G s : Finset M.ProperFlat) : Set M.ProperFlat) := by
          rw [Finset.coe_insert]; exact hs.insert fun H hH _ ↦ (hcomp.2 H hH).symm
        obtain ⟨s₁, s₂, hch1, hch2, hc1, hc2, hphi⟩ := maximalChain_split hd hins_ch
          (by rw [Finset.card_insert_of_notMem hGs, hcard]) (Finset.mem_insert_self G s)
        rw [Finset.erase_insert hGs] at hphi
        rw [hphi, tensorMulLinear_tmul, hL1 G s₁ hch1 hc1, hR1 G s₂ hch2 hc2, mul_one]
      · rw [ite_eq_right hgap]
        have hGneL : G.carrier ≠ L := fun hEq ↦ by
          obtain ⟨FL, hFLs, hFLeq, _, _⟩ := hFL_ex (hEq ▸ G.bot_lt.ne')
          exact hGs (ProperFlat.carrier_injective (hEq.trans hFLeq.symm) ▸ hFLs)
        have hGneU : G.carrier ≠ U := fun hEq ↦ by
          obtain ⟨FU, hFUs, hFUeq, _, _⟩ := hFU_ex (hEq ▸ G.lt_top.ne)
          exact hGs (ProperFlat.carrier_injective (hEq.trans hFUeq.symm) ▸ hFUs)
        rw [ite_eq_right hGneL, ite_eq_right hGneU]
        have hnotcomp : ¬ (∀ H ∈ s, H ≤ G ∨ G ≤ H) := fun hc ↦ hgap ((hcomp_iff G).mp ⟨hGs, hc⟩)
        push Not at hnotcomp
        obtain ⟨H, hHs, h1, h2⟩ := hnotcomp
        rw [chowFlagMonomial_def, ← Finset.insert_erase hHs,
          Finset.prod_insert (Finset.notMem_erase H s), map_mul,
          chowDivisorMap_chowFlatClass_of_incomp ⟨h1, h2⟩, zero_mul, map_zero]
  have heval_e : ∀ e ∈ M.E,
      (∑ G ∈ Finset.univ.filter (fun G : M.ProperFlat ↦ e ∈ (G : Set α)),
        tensorMulLinear (degL G) (degR G) (chowDivisorMap G (chowFlagMonomial ℝ M s))) =
      if U = ⊤ then 1 else 0 := by
    intro e heE
    rw [Finset.sum_congr rfl fun G _ ↦ hG_eval G]
    by_cases heL : e ∈ (L : Set α)
    · have hLnb : L ≠ ⊥ := fun h ↦ by rw [h, Flat.coe_bot, loops_eq_empty] at heL; exact heL
      obtain ⟨FL, _, hFLeq, _, _⟩ := hFL_ex hLnb
      have h1 : ∀ G : M.ProperFlat,
          (if L < G.carrier ∧ G.carrier < U then (1 : ℝ)
           else if G.carrier = L then -((gapSet.card : ℝ) - 1)
           else if G.carrier = U then -1 else 0) =
          (if G ∈ gapSet then (1 : ℝ) else 0) +
          (if G = FL then -((gapSet.card : ℝ) - 1) else 0) +
          (if G.carrier = U then -1 else 0) := fun G ↦ by
        by_cases hg : L < G.carrier ∧ G.carrier < U
        · have hneL : G ≠ FL := fun h ↦ hg.1.ne' (h ▸ hFLeq)
          simp [hg, gapSet, hneL, hg.2.ne]
        · have hng : G ∉ gapSet := fun hm ↦ hg (Finset.mem_filter.mp hm).2
          by_cases hGL : G = FL
          · subst hGL; simp [hng, hFLeq, hLU.ne]
          · have hGL' : G.carrier ≠ L := fun h ↦
              hGL (ProperFlat.carrier_injective (h.trans hFLeq.symm))
            by_cases hGU : G.carrier = U <;> simp [hg, hng, hGL, hGL', hGU, hLU.ne']
      simp_rw [h1, Finset.sum_add_distrib]
      have hgap_sub : gapSet ⊆ Finset.univ.filter (fun G : M.ProperFlat ↦ e ∈ (G : Set α)) :=
        fun G hG ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ G, (Finset.mem_filter.mp hG).2.1.le heL⟩
      have hS1 : ∑ G ∈ Finset.univ.filter (fun G : M.ProperFlat ↦ e ∈ (G : Set α)),
          (if G ∈ gapSet then (1 : ℝ) else 0) = (gapSet.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hgap_sub,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      have hS2 : ∑ G ∈ Finset.univ.filter (fun G : M.ProperFlat ↦ e ∈ (G : Set α)),
          (if G = FL then -((gapSet.card : ℝ) - 1) else 0) = -((gapSet.card : ℝ) - 1) := by
        rw [Finset.sum_ite_eq']
        exact ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ FL, by
          rw [← ProperFlat.coe_carrier, hFLeq]; exact heL⟩)
      have hS3 : ∑ G ∈ Finset.univ.filter (fun G : M.ProperFlat ↦ e ∈ (G : Set α)),
          (if G.carrier = U then (-1 : ℝ) else 0) = if U = ⊤ then 0 else -1 := by
        by_cases hUt : U = ⊤
        · rw [ite_eq_left hUt]; exact Finset.sum_eq_zero fun G _ ↦ ite_eq_right (hUt ▸ G.lt_top.ne)
        · rw [ite_eq_right hUt]; obtain ⟨FU, _, hFUeq, _, _⟩ := hFU_ex hUt
          rw [Finset.sum_eq_single FU]
          · simp [hFUeq]
          · intro G _ hne
            exact ite_eq_right fun hEq ↦ hne (ProperFlat.carrier_injective (hEq.trans hFUeq.symm))
          · intro hnot
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ FU, by
              rw [← ProperFlat.coe_carrier, hFUeq]; exact hLU.le heL⟩) hnot
      rw [hS1, hS2, hS3]; split_ifs <;> ring
    · by_cases heU : e ∈ (U : Set α)
      · obtain ⟨hLGe, hGeU, heGe, huniq_e⟩ := unique_between_of_mem hLU (by omega) ⟨heU, heL⟩
        let Ge : M.ProperFlat := ⟨Flat.ofClosure M (insert e (L : Set α)),
          bot_le.trans_lt hLGe, hGeU.trans_le le_top⟩
        have h1 : ∀ G : M.ProperFlat, e ∈ (G : Set α) →
            (if L < G.carrier ∧ G.carrier < U then (1 : ℝ)
             else if G.carrier = L then -((gapSet.card : ℝ) - 1)
             else if G.carrier = U then -1 else 0) =
            (if G = Ge then (1 : ℝ) else 0) + (if G.carrier = U then -1 else 0) := fun G heG ↦ by
          have hGneL : G.carrier ≠ L := fun hEq ↦ heL (hEq ▸ heG)
          by_cases hg : L < G.carrier ∧ G.carrier < U
          · have hEq : G = Ge := ProperFlat.carrier_injective (huniq_e G.carrier hg.1 hg.2 heG)
            subst hEq; simp [hg, hg.2.ne]
          · have hneGe : G ≠ Ge := fun hEq ↦ hg (hEq ▸ ⟨hLGe, hGeU⟩)
            by_cases hGU : G.carrier = U <;> simp [hg, hGneL, hGU, hneGe, hLU.ne']
        rw [Finset.sum_congr rfl fun G hG ↦ h1 G (Finset.mem_filter.mp hG).2,
          Finset.sum_add_distrib]
        have hS1 : ∑ G ∈ Finset.univ.filter (fun G : M.ProperFlat ↦ e ∈ (G : Set α)),
            (if G = Ge then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_ite_eq']
          exact ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ Ge, heGe⟩)
        have hS2 : ∑ G ∈ Finset.univ.filter (fun G : M.ProperFlat ↦ e ∈ (G : Set α)),
            (if G.carrier = U then (-1 : ℝ) else 0) = if U = ⊤ then 0 else -1 := by
          by_cases hUt : U = ⊤
          · rw [ite_eq_left hUt]
            exact Finset.sum_eq_zero fun G _ ↦ ite_eq_right (hUt ▸ G.lt_top.ne)
          · rw [ite_eq_right hUt]; obtain ⟨FU, _, hFUeq, _, _⟩ := hFU_ex hUt
            rw [Finset.sum_eq_single FU]
            · simp [hFUeq]
            · intro G _ hne
              exact ite_eq_right fun hEq ↦ hne (ProperFlat.carrier_injective (hEq.trans hFUeq.symm))
            · intro hnot
              exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ FU, by
                rw [← ProperFlat.coe_carrier, hFUeq]; exact heU⟩) hnot
        rw [hS1, hS2]; split_ifs <;> ring
      · have hUt : U ≠ ⊤ := fun h ↦ heU (h.symm ▸ heE)
        rw [ite_eq_right hUt]
        refine Finset.sum_eq_zero fun G hG ↦ ?_
        have heG : e ∈ (G : Set α) := (Finset.mem_filter.mp hG).2
        have hGneL : G.carrier ≠ L := fun hEq ↦ heL (hEq ▸ heG)
        have hGneU : G.carrier ≠ U := fun hEq ↦ heU (hEq ▸ heG)
        have hng : ¬ (L < G.carrier ∧ G.carrier < U) := fun h ↦ heU (h.2.le heG)
        simp [hng, hGneL, hGneU]
  dsimp only
  calc _ = ∑ G ∈ Finset.univ.filter (fun G : M.ProperFlat ↦ e₁ ∈ (G : Set α)),
          tensorMulLinear (degL G) (degR G) (chowDivisorMap G (chowFlagMonomial ℝ M s)) :=
        Finset.sum_congr (by ext G; simp) fun _ _ ↦ rfl
    _ = if U = ⊤ then 1 else 0 := heval_e e₁ he₁
    _ = ∑ G ∈ Finset.univ.filter (fun G : M.ProperFlat ↦ e₂ ∈ (G : Set α)),
          tensorMulLinear (degL G) (degR G) (chowDivisorMap G (chowFlagMonomial ℝ M s)) :=
        (heval_e e₂ he₂).symm
    _ = _ := Finset.sum_congr (by ext G; simp) fun _ _ ↦ rfl

private noncomputable def chowDegFullRec :
    ∀ (d : ℕ) (M : Matroid α) [M.Finite] [M.Loopless], M.rank = d + 1 →
      { f : ChowRing ℝ M →ₗ[ℝ] ℝ //
        (∀ k, k ≠ d → ∀ x ∈ chowPiece ℝ M k, f x = 0) ∧
        (∀ s : Finset M.ProperFlat, IsChain (· ≤ ·) (s : Set M.ProperFlat) →
          s.card = d → f (chowFlagMonomial ℝ M s) = 1) } := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro M hfin hloop hd
    cases d with
    | zero =>
      let e : ChowRing ℝ M ≃ₐ[ℝ] ℝ := chowRingAlgEquivOfRankLeOne ℝ (by omega)
      refine ⟨e.toLinearMap, fun k hk x hx ↦ ?_, fun s _ hcard ↦ ?_⟩
      · rw [chowPiece_eq_bot_of_rank_le ℝ (by omega) (by omega), Submodule.mem_bot] at hx
        rw [hx, map_zero]
      · rw [Finset.card_eq_zero.mp hcard, chowFlagMonomial_empty]; exact map_one e
    | succ m =>
      classical
      let _ := Fintype.ofFinite M.ProperFlat
      let degL (G : M.ProperFlat) :=
        let _ : (M ↾ (G : Set α)).Loopless := restrictProperFlat_loopless M G
        ih (M.rk (G : Set α) - 1) (by have := G.rk_lt_rank; omega) (M ↾ (G : Set α))
          (by rw [restrictProperFlat_rank]; have := G.one_le_rk; omega)
      let degR (G : M.ProperFlat) :=
        let _ : (M ／ (G : Set α)).Loopless := contractProperFlat_loopless M G
        ih (M.rank - M.rk (G : Set α) - 1) (by have := G.one_le_rk; omega) (M ／ (G : Set α))
          (by rw [contractProperFlat_rank]; have := G.rk_lt_rank; omega)
      let pairDeg (G : M.ProperFlat) :
          ChowRing ℝ (M ↾ (G : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (G : Set α)) →ₗ[ℝ] ℝ :=
        tensorMulLinear (degL G).1 (degR G).1
      let Φ : MvPolynomial M.ProperFlat ℝ →ₗ[ℝ] ℝ :=
        ((m + 1 : ℝ)⁻¹) • ∑ G : M.ProperFlat,
          (pairDeg G).comp ((chowDivisorMap G).toLinearMap.comp
            ((Ideal.Quotient.mkₐ ℝ (chowIdeal ℝ M)).toLinearMap.comp
              (MvPolynomial.pderiv G).toLinearMap))
      have hΦ_apply : ∀ p : MvPolynomial M.ProperFlat ℝ,
          Φ p = ((m + 1 : ℝ)⁻¹) * ∑ G : M.ProperFlat,
            pairDeg G (chowDivisorMap G (Ideal.Quotient.mk (chowIdeal ℝ M)
              (MvPolynomial.pderiv G p))) := fun p ↦ by
        simp [Φ, LinearMap.smul_apply, LinearMap.coe_sum, Finset.sum_apply, smul_eq_mul]
      have hΦ_mul_ideal : ∀ (r q : MvPolynomial M.ProperFlat ℝ), q ∈ chowIdeal ℝ M →
          Φ (r * q) = ((m + 1 : ℝ)⁻¹) * ∑ G : M.ProperFlat,
            pairDeg G (chowDivisorMap G (Ideal.Quotient.mk (chowIdeal ℝ M) r *
              Ideal.Quotient.mk (chowIdeal ℝ M) (MvPolynomial.pderiv G q))) := fun r q hq ↦ by
        rw [hΦ_apply]
        congr 1
        refine Finset.sum_congr rfl fun G _ ↦ ?_
        have hq0 : Ideal.Quotient.mk (chowIdeal ℝ M) q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hq
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hq0,
          zero_mul, add_zero]
      have hΦ_ideal : ∀ p ∈ chowIdeal ℝ M, Φ p = 0 := by
        intro p hp
        rw [chowIdeal_def] at hp
        obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hp
        rw [map_add]
        rw [incomparableFlatIdeal_def] at hu
        rw [chowLinearIdeal_def] at hv
        have hu_all : ∀ r : MvPolynomial M.ProperFlat ℝ, Φ (r * u) = 0 := by
          refine Submodule.span_induction
            (p := fun u _ ↦ ∀ r : MvPolynomial M.ProperFlat ℝ, Φ (r * u) = 0)
            (fun u hgen r ↦ ?_)
            (fun r ↦ by rw [mul_zero, map_zero])
            (fun _ _ _ _ h1 h2 r ↦ by rw [mul_add, map_add, h1 r, h2 r, add_zero])
            (fun a _ _ h1 r ↦ by rw [smul_eq_mul, ← mul_assoc]; exact h1 (r * a)) hu
          obtain ⟨F₁, F₂, hinc, hEq⟩ := hgen
          have hu_mem : u ∈ chowIdeal ℝ M := by
            rw [chowIdeal_def]; exact Ideal.mem_sup_left (by
              rw [incomparableFlatIdeal_def]; exact Ideal.subset_span ⟨F₁, F₂, hinc, hEq⟩)
          rw [hΦ_mul_ideal r u hu_mem, hEq]
          suffices h0 : ∑ G : M.ProperFlat, pairDeg G (chowDivisorMap G
              (Ideal.Quotient.mk (chowIdeal ℝ M) r * Ideal.Quotient.mk (chowIdeal ℝ M)
                (MvPolynomial.pderiv G (MvPolynomial.X F₁ * MvPolynomial.X F₂)))) = 0 by
            rw [h0, mul_zero]
          refine Finset.sum_eq_zero fun G _ ↦ ?_
          rw [Derivation.leibniz, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X,
            Pi.single_apply, Pi.single_apply, smul_eq_mul, smul_eq_mul]
          by_cases h1 : G = F₁
          · subst h1
            have hne : F₂ ≠ G := fun h ↦ hinc.2 h.le
            rw [ite_eq_right hne, ite_eq_left rfl, mul_zero, mul_one, zero_add,
              map_mul, ← chowFlatClass_def, chowDivisorMap_chowFlatClass_of_incomp hinc.symm,
              mul_zero, map_zero]
          · by_cases h2 : G = F₂
            · subst h2
              have hne : F₁ ≠ G := Ne.symm h1
              rw [ite_eq_left rfl, ite_eq_right hne, mul_one, mul_zero, add_zero,
                map_mul, ← chowFlatClass_def, chowDivisorMap_chowFlatClass_of_incomp hinc,
                mul_zero, map_zero]
            · rw [ite_eq_right (Ne.symm h2), ite_eq_right (Ne.symm h1), mul_zero, mul_zero,
                add_zero, map_zero, mul_zero, map_zero, map_zero]
        have hv_all : ∀ r : MvPolynomial M.ProperFlat ℝ, Φ (r * v) = 0 := by
          refine Submodule.span_induction
            (p := fun v _ ↦ ∀ r : MvPolynomial M.ProperFlat ℝ, Φ (r * v) = 0)
            (fun v hgen r ↦ ?_)
            (fun r ↦ by rw [mul_zero, map_zero])
            (fun _ _ _ _ h1 h2 r ↦ by rw [mul_add, map_add, h1 r, h2 r, add_zero])
            (fun a _ _ h1 r ↦ by rw [smul_eq_mul, ← mul_assoc]; exact h1 (r * a)) hv
          obtain ⟨e₁, he₁, e₂, he₂, hEq⟩ := hgen
          have hv_mem : v ∈ chowIdeal ℝ M := by
            rw [chowIdeal_def]; exact Ideal.mem_sup_right (by
              rw [chowLinearIdeal_def]; exact Ideal.subset_span ⟨e₁, he₁, e₂, he₂, hEq⟩)
          rw [hΦ_mul_ideal r v hv_mem, hEq]
          let ψ : ChowRing ℝ M →ₗ[ℝ] ℝ :=
            (∑ G ∈ Finset.univ.filter (fun G : M.ProperFlat ↦ e₁ ∈ (G : Set α)),
              (pairDeg G).comp (chowDivisorMap G).toLinearMap) -
            (∑ G ∈ Finset.univ.filter (fun G : M.ProperFlat ↦ e₂ ∈ (G : Set α)),
              (pairDeg G).comp (chowDivisorMap G).toLinearMap)
          have hsum_eq : ∑ G : M.ProperFlat, pairDeg G (chowDivisorMap G
              (Ideal.Quotient.mk (chowIdeal ℝ M) r * Ideal.Quotient.mk (chowIdeal ℝ M)
                (MvPolynomial.pderiv G (chowIncidenceForm ℝ M e₁ -
                  chowIncidenceForm ℝ M e₂)))) =
              ψ (Ideal.Quotient.mk (chowIdeal ℝ M) r) := by
            have hterm : ∀ G : M.ProperFlat,
                pairDeg G (chowDivisorMap G (Ideal.Quotient.mk (chowIdeal ℝ M) r *
                  Ideal.Quotient.mk (chowIdeal ℝ M)
                    (MvPolynomial.pderiv G (chowIncidenceForm ℝ M e₁ -
                      chowIncidenceForm ℝ M e₂)))) =
                (if e₁ ∈ (G : Set α) then
                  pairDeg G (chowDivisorMap G (Ideal.Quotient.mk (chowIdeal ℝ M) r)) else 0) -
                (if e₂ ∈ (G : Set α) then
                  pairDeg G (chowDivisorMap G
                    (Ideal.Quotient.mk (chowIdeal ℝ M) r)) else 0) := by
              intro G
              rw [map_sub, pderiv_chowIncidenceForm, pderiv_chowIncidenceForm, map_sub, mul_sub,
                map_sub, map_sub]
              simp only [ProperFlat.coe_carrier]
              congr 1
              · by_cases h : e₁ ∈ (G : Set α)
                · rw [ite_eq_left h, ite_eq_left h, map_one, mul_one]
                · rw [ite_eq_right h, ite_eq_right h, map_zero, mul_zero, map_zero, map_zero]
              · by_cases h : e₂ ∈ (G : Set α)
                · rw [ite_eq_left h, ite_eq_left h, map_one, mul_one]
                · rw [ite_eq_right h, ite_eq_right h, map_zero, mul_zero, map_zero, map_zero]
            rw [Finset.sum_congr rfl fun G _ ↦ hterm G, Finset.sum_sub_distrib,
              ← Finset.sum_filter, ← Finset.sum_filter]
            simp [ψ, LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply]
          have hψ0 : ∀ x : ChowRing ℝ M, ψ x = 0 := by
            let _ : DirectSum.Decomposition (chowPiece ℝ M) :=
              (gradedAlgebraChowPiece ℝ M).toDecomposition
            have hpiece : ∀ k : ℕ, ∀ x ∈ chowPiece ℝ M k, ψ x = 0 := by
              intro k x hx
              by_cases hkm : k = m
              · subst hkm
                rw [chowPiece_eq_span_flagMonomials] at hx
                refine Submodule.span_induction (p := fun y _ ↦ ψ y = 0) ?_ (map_zero _)
                  (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
                  (fun c _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hx
                rintro _ ⟨s, hs, hcard, rfl⟩
                simp only [ψ, LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply,
                  LinearMap.comp_apply, AlgHom.toLinearMap_apply]
                exact sub_eq_zero.mpr (chowDeg_chain_eval hd (fun G ↦ (degL G).1)
                  (fun G ↦ (degR G).1) (fun G ↦ (degL G).2.1) (fun G ↦ (degR G).2.1)
                  (fun G ↦ (degL G).2.2) (fun G ↦ (degR G).2.2) hs hcard e₁ he₁.1 e₂ he₂.1)
              · simp only [ψ, LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply,
                  LinearMap.comp_apply, AlgHom.toLinearMap_apply]
                have hzeroG : ∀ G : M.ProperFlat, pairDeg G (chowDivisorMap G x) = 0 := fun G ↦
                  tensorMulLinear_eq_zero_of_ne (degL G).1 (degR G).1 (degL G).2.1 (degR G).2.1
                    (by have := G.one_le_rk; have := G.rk_lt_rank; omega)
                    (chowDivisorMap_mem_tensorPiece G hx)
                simp [hzeroG]
            intro x
            have hdecomp := DirectSum.sum_support_decompose (chowPiece ℝ M) x
            rw [← hdecomp, map_sum]
            exact Finset.sum_eq_zero fun k _ ↦
              hpiece k _ (DirectSum.decompose (chowPiece ℝ M) x k).2
          rw [hsum_eq, hψ0, mul_zero]
        rw [← one_mul u, hu_all 1, ← one_mul v, hv_all 1, add_zero]
      let f : ChowRing ℝ M →ₗ[ℝ] ℝ :=
        { toFun := Quot.lift Φ fun p q hrel ↦ by
            have hmem : p - q ∈ chowIdeal ℝ M :=
              (Submodule.quotientRel_def (chowIdeal ℝ M)).mp hrel
            exact sub_eq_zero.mp (by rw [← map_sub]; exact hΦ_ideal _ hmem)
          map_add' := fun x y ↦ Quot.inductionOn x fun p ↦ Quot.inductionOn y fun q ↦
            map_add Φ p q
          map_smul' := fun r x ↦ Quot.inductionOn x fun p ↦ map_smul Φ r p }
      have hf_flag : ∀ s : Finset M.ProperFlat,
          f (chowFlagMonomial ℝ M s) = ((m + 1 : ℝ)⁻¹) *
            ∑ G ∈ s, pairDeg G (chowDivisorMap G (chowFlagMonomial ℝ M (s.erase G))) := by
        intro s
        have hmk : chowFlagMonomial ℝ M s =
            Ideal.Quotient.mk (chowIdeal ℝ M) (∏ F ∈ s, MvPolynomial.X F) := by
          simp [chowFlagMonomial_def, chowFlatClass_def]
        rw [hmk]
        change Φ (∏ F ∈ s, MvPolynomial.X F) = _
        rw [hΦ_apply]
        congr 1
        rw [← Finset.sum_subset (Finset.subset_univ s)]
        · refine Finset.sum_congr rfl fun G hGs ↦ ?_
          rw [pderiv_prod_X, ite_eq_left hGs]
          congr 2; simp [chowFlagMonomial_def, chowFlatClass_def]
        · intro G _ hGs
          rw [pderiv_prod_X, ite_eq_right hGs, map_zero, map_zero, map_zero]
      refine ⟨f, fun k hk x hx ↦ ?_, fun s hs hcard ↦ ?_⟩
      · rw [chowPiece_eq_span_flagMonomials] at hx
        refine Submodule.span_induction (p := fun y _ ↦ f y = 0) ?_ (map_zero _)
          (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
          (fun c _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hx
        rintro _ ⟨s, _, rfl, rfl⟩
        rw [hf_flag]
        suffices h0 : ∑ G ∈ s,
            pairDeg G (chowDivisorMap G (chowFlagMonomial ℝ M (s.erase G))) = 0 by
          rw [h0, mul_zero]
        refine Finset.sum_eq_zero fun G hGs ↦ ?_
        have hmem : chowFlagMonomial ℝ M (s.erase G) ∈ chowPiece ℝ M (s.card - 1) := by
          rw [← Finset.card_erase_of_mem hGs]; exact chowFlagMonomial_mem_chowPiece ℝ M _
        have hpos : 1 ≤ s.card := Finset.card_pos.mpr ⟨G, hGs⟩
        exact tensorMulLinear_eq_zero_of_ne (degL G).1 (degR G).1 (degL G).2.1 (degR G).2.1
          (by have := G.one_le_rk; have := G.rk_lt_rank; omega)
          (chowDivisorMap_mem_tensorPiece G hmem)
      · rw [hf_flag]
        have hterm : ∀ G ∈ s,
            pairDeg G (chowDivisorMap G (chowFlagMonomial ℝ M (s.erase G))) = 1 := by
          intro G hGs
          obtain ⟨s₁, s₂, hch1, hch2, hc1, hc2, hphi⟩ := maximalChain_split hd hs hcard hGs
          rw [hphi, tensorMulLinear_tmul, (degL G).2.2 s₁ hch1 hc1, (degR G).2.2 s₂ hch2 hc2,
            mul_one]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, hcard,
          Nat.cast_add, Nat.cast_one, inv_mul_cancel₀ (by positivity)]

/-- Canonical full-ring degree map `chowDegFull M hd : ChowRing ℝ M →ₗ[ℝ] ℝ` on a finite loopless
matroid `M` of rank `d + 1`, vanishing on all pieces of degree `≠ d` and equal to `1` on every
maximal chain monomial of length `d`. -/
noncomputable def chowDegFull (M : Matroid α) [M.Finite] [M.Loopless] {d : ℕ}
    (hd : M.rank = d + 1) : ChowRing ℝ M →ₗ[ℝ] ℝ :=
  (chowDegFullRec d M hd).1

/-- `chowDegFull M hd` vanishes on every homogeneous piece of degree `k ≠ d`. -/
theorem chowDegFull_eq_zero_of_ne (M : Matroid α) [M.Finite] [M.Loopless] {d k : ℕ}
    (hd : M.rank = d + 1) (hk : k ≠ d) {x : ChowRing ℝ M} (hx : x ∈ chowPiece ℝ M k) :
    chowDegFull M hd x = 0 :=
  (chowDegFullRec d M hd).2.1 k hk x hx

/-- `chowDegFull M hd` evaluates to `1` on every maximal chain monomial of cardinality `d`. -/
theorem chowDegFull_flagMonomial (M : Matroid α) [M.Finite] [M.Loopless] {d : ℕ}
    (hd : M.rank = d + 1) {s : Finset M.ProperFlat} (hs : IsChain (· ≤ ·) (s : Set M.ProperFlat))
    (hcard : s.card = d) : chowDegFull M hd (chowFlagMonomial ℝ M s) = 1 :=
  (chowDegFullRec d M hd).2.2 s hs hcard

end DegreeMap

end Matroid

end

@[expose] public section

open Set Finset GradedAlgebra
open scoped TensorProduct

namespace Matroid

section DegreeMapCompat
variable {α : Type*}

/-- Canonical top-degree linear form `chowDeg M hd : chowPiece ℝ M d →ₗ[ℝ] ℝ`. -/
noncomputable def chowDeg (M : Matroid α) [M.Finite] [M.Loopless] {d : ℕ}
    (hd : M.rank = d + 1) : chowPiece ℝ M d →ₗ[ℝ] ℝ :=
  (chowDegFull M hd).comp (chowPiece ℝ M d).subtype

@[simp] lemma chowDeg_apply (M : Matroid α) [M.Finite] [M.Loopless] {d : ℕ}
    (hd : M.rank = d + 1) (x : chowPiece ℝ M d) :
    chowDeg M hd x = chowDegFull M hd x.1 := rfl

/-- `chowDeg M hd` evaluates to `1` on every maximal chain monomial of cardinality `d`. -/
theorem chowDeg_flagMonomial (M : Matroid α) [M.Finite] [M.Loopless] {d : ℕ}
    (hd : M.rank = d + 1) {s : Finset M.ProperFlat} (hs : IsChain (· ≤ ·) (s : Set M.ProperFlat))
    (hcard : s.card = d) :
    chowDeg M hd ⟨chowFlagMonomial ℝ M s, hcard ▸ chowFlagMonomial_mem_chowPiece ℝ M s⟩ = 1 :=
  chowDegFull_flagMonomial M hd hs hcard

/-- **Gysin Degree Compatibility**: `deg_M (chowGysinMap G z) = (deg_{M ↾ G} ⊗ deg_{M ／ G})(z)`. -/
theorem chowDegFull_chowGysinMap (M : Matroid α) [M.Finite] [M.Loopless] {d : ℕ}
    (hd : M.rank = d + 1) (G : M.ProperFlat)
    (z : ChowRing ℝ (M ↾ (G : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (G : Set α))) :
    let _ : (M ↾ (G : Set α)).Loopless := restrictProperFlat_loopless M G
    let _ : (M ／ (G : Set α)).Loopless := contractProperFlat_loopless M G
    chowDegFull M hd (chowGysinMap G z) =
      tensorMulLinear
        (chowDegFull (M ↾ (G : Set α)) (d := M.rk (G : Set α) - 1)
          (by rw [restrictProperFlat_rank]; have := G.one_le_rk; omega))
        (chowDegFull (M ／ (G : Set α)) (d := M.rank - M.rk (G : Set α) - 1)
          (by rw [contractProperFlat_rank]; have := G.rk_lt_rank; omega))
        z := by
  classical
  let _ : (M ↾ (G : Set α)).Loopless := restrictProperFlat_loopless M G
  let _ : (M ／ (G : Set α)).Loopless := contractProperFlat_loopless M G
  have hdL : (M ↾ (G : Set α)).rank = (M.rk (G : Set α) - 1) + 1 := by
    rw [restrictProperFlat_rank]; have := G.one_le_rk; omega
  have hdR : (M ／ (G : Set α)).rank = (M.rank - M.rk (G : Set α) - 1) + 1 := by
    rw [contractProperFlat_rank]; have := G.rk_lt_rank; omega
  let LHS : ChowRing ℝ (M ↾ (G : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (G : Set α)) →ₗ[ℝ] ℝ :=
    (chowDegFull M hd).comp (chowGysinMap G)
  let RHS : ChowRing ℝ (M ↾ (G : Set α)) ⊗[ℝ] ChowRing ℝ (M ／ (G : Set α)) →ₗ[ℝ] ℝ :=
    tensorMulLinear (chowDegFull (M ↾ (G : Set α)) hdL) (chowDegFull (M ／ (G : Set α)) hdR)
  change LHS z = RHS z
  have htmul : ∀ (a : ChowRing ℝ (M ↾ (G : Set α))) (b : ChowRing ℝ (M ／ (G : Set α))),
      LHS (a ⊗ₜ[ℝ] b) = RHS (a ⊗ₜ[ℝ] b) := by
    have hpiece : ∀ (i j : ℕ), ∀ a ∈ chowPiece ℝ (M ↾ (G : Set α)) i,
        ∀ b ∈ chowPiece ℝ (M ／ (G : Set α)) j, LHS (a ⊗ₜ[ℝ] b) = RHS (a ⊗ₜ[ℝ] b) := by
      intro i j a ha b hb
      by_cases hij : i = M.rk (G : Set α) - 1 ∧ j = M.rank - M.rk (G : Set α) - 1
      · rcases hij with ⟨rfl, rfl⟩
        rw [chowPiece_eq_span_flagMonomials] at ha hb
        refine Submodule.span_induction
          (p := fun x _ ↦ LHS (x ⊗ₜ[ℝ] b) = RHS (x ⊗ₜ[ℝ] b)) ?_
          (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [TensorProduct.add_tmul, map_add, map_add, h1, h2])
          (fun c _ _ h1 ↦ by rw [← TensorProduct.smul_tmul', map_smul, map_smul, h1]) ha
        rintro _ ⟨s₁, hs₁, hc₁, rfl⟩
        refine Submodule.span_induction
          (p := fun y _ ↦ LHS (chowFlagMonomial ℝ (M ↾ (G : Set α)) s₁ ⊗ₜ[ℝ] y) =
            RHS (chowFlagMonomial ℝ (M ↾ (G : Set α)) s₁ ⊗ₜ[ℝ] y)) ?_
          (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [TensorProduct.tmul_add, map_add, map_add, h1, h2])
          (fun c _ _ h1 ↦ by rw [TensorProduct.tmul_smul, map_smul, map_smul, h1]) hb
        rintro _ ⟨s₂, hs₂, hc₂, rfl⟩
        change chowDegFull M hd (chowGysinMap G (chowFlagMonomial ℝ (M ↾ (G : Set α)) s₁ ⊗ₜ[ℝ]
            chowFlagMonomial ℝ (M ／ (G : Set α)) s₂)) =
          chowDegFull (M ↾ (G : Set α)) hdL (chowFlagMonomial ℝ (M ↾ (G : Set α)) s₁) *
          chowDegFull (M ／ (G : Set α)) hdR (chowFlagMonomial ℝ (M ／ (G : Set α)) s₂)
        rw [chowDegFull_flagMonomial _ hdL hs₁ hc₁, chowDegFull_flagMonomial _ hdR hs₂ hc₂,
          mul_one, chowGysinMap_flagMonomial_tmul]
        let tL : Finset M.ProperFlat := s₁.image G.restrictEmb
        let tR : Finset M.ProperFlat := s₂.image G.contractEmb
        have hdisjLR : Disjoint tL tR := Finset.disjoint_left.mpr fun F h1 h2 ↦ by
          obtain ⟨K₁, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨K₂, _, hEq⟩ := Finset.mem_image.mp h2
          exact lt_asymm (G.restrictEmb_lt K₁) (hEq ▸ G.lt_contractEmb K₂)
        have hGnot : G ∉ tL ∪ tR := fun h ↦ (Finset.mem_union.mp h).elim
          (fun h1 ↦ by obtain ⟨K₁, _, hEq⟩ := Finset.mem_image.mp h1
                       exact (G.restrictEmb_lt K₁).ne hEq)
          (fun h2 ↦ by obtain ⟨K₂, _, hEq⟩ := Finset.mem_image.mp h2
                       exact (G.lt_contractEmb K₂).ne' hEq)
        let s : Finset M.ProperFlat := insert G (tL ∪ tR)
        have hprod_eq : (∏ K ∈ s₁, chowFlatClass ℝ M (G.restrictEmb K)) *
            (∏ K ∈ s₂, chowFlatClass ℝ M (G.contractEmb K)) * chowFlatClass ℝ M G =
            chowFlagMonomial ℝ M s := by
          rw [chowFlagMonomial_def, Finset.prod_insert hGnot, Finset.prod_union hdisjLR,
            Finset.prod_image (fun _ _ _ _ h ↦ ProperFlat.restrictEmb_injective G h),
            Finset.prod_image (fun _ _ _ _ h ↦ ProperFlat.contractEmb_injective G h)]
          ring
        have hs_ch : IsChain (· ≤ ·) (s : Set M.ProperFlat) := by
          intro F₁ hF₁ F₂ hF₂ _
          simp only [s, Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff,
            Set.mem_union, Finset.mem_coe, tL, tR, Finset.mem_image] at hF₁ hF₂
          rcases hF₁ with h1 | ⟨K₁, hK₁, h1⟩ | ⟨K₁, hK₁, h1⟩
          · rw [h1]
            rcases hF₂ with h2 | ⟨K₂, _, h2⟩ | ⟨K₂, _, h2⟩
            · rw [h2]; exact Or.inl le_rfl
            · rw [← h2]; exact Or.inr (G.restrictEmb_lt K₂).le
            · rw [← h2]; exact Or.inl (G.lt_contractEmb K₂).le
          · rw [← h1]
            rcases hF₂ with h2 | ⟨K₂, hK₂, h2⟩ | ⟨K₂, _, h2⟩
            · rw [h2]; exact Or.inl (G.restrictEmb_lt K₁).le
            · rw [← h2]
              exact (hs₁.total hK₁ hK₂).imp (ProperFlat.restrictEmb_le_iff G).mpr
                (ProperFlat.restrictEmb_le_iff G).mpr
            · rw [← h2]; exact Or.inl ((G.restrictEmb_lt K₁).le.trans (G.lt_contractEmb K₂).le)
          · rw [← h1]
            rcases hF₂ with h2 | ⟨K₂, _, h2⟩ | ⟨K₂, hK₂, h2⟩
            · rw [h2]; exact Or.inr (G.lt_contractEmb K₁).le
            · rw [← h2]; exact Or.inr ((G.restrictEmb_lt K₂).le.trans (G.lt_contractEmb K₁).le)
            · rw [← h2]
              exact (hs₂.total hK₁ hK₂).imp (ProperFlat.contractEmb_le_iff G).mpr
                (ProperFlat.contractEmb_le_iff G).mpr
        have hs_card : s.card = d := by
          rw [Finset.card_insert_of_notMem hGnot, Finset.card_union_of_disjoint hdisjLR,
            Finset.card_image_of_injective _ (ProperFlat.restrictEmb_injective G),
            Finset.card_image_of_injective _ (ProperFlat.contractEmb_injective G), hc₁, hc₂]
          have := G.one_le_rk; have := G.rk_lt_rank; omega
        rw [hprod_eq, chowDegFull_flagMonomial M hd hs_ch hs_card]
      · have hRHS0 : RHS (a ⊗ₜ[ℝ] b) = 0 := by
          change chowDegFull (M ↾ (G : Set α)) hdL a * chowDegFull (M ／ (G : Set α)) hdR b = 0
          by_cases hi : i = M.rk (G : Set α) - 1
          · exact mul_eq_zero_of_right _
              (chowDegFull_eq_zero_of_ne _ hdR (fun hj ↦ hij ⟨hi, hj⟩) hb)
          · exact mul_eq_zero_of_left (chowDegFull_eq_zero_of_ne _ hdL hi ha) _
        have hLHS0 : LHS (a ⊗ₜ[ℝ] b) = 0 := by
          by_cases hsum : i + j + 1 = d
          · have h1 := G.one_le_rk; have h2 := G.rk_lt_rank
            by_cases hi_gt : M.rk (G : Set α) - 1 < i
            · have ha0 : a = 0 := by
                rwa [chowPiece_eq_bot_of_rank_le ℝ (by rw [restrictProperFlat_rank]; omega)
                  (by omega), Submodule.mem_bot] at ha
              rw [ha0, TensorProduct.zero_tmul, map_zero]
            · have hj_gt : M.rank - M.rk (G : Set α) - 1 < j := by omega
              have hb0 : b = 0 := by
                rwa [chowPiece_eq_bot_of_rank_le ℝ (by rw [contractProperFlat_rank]; omega)
                  (by omega), Submodule.mem_bot] at hb
              rw [hb0, TensorProduct.tmul_zero, map_zero]
          · exact chowDegFull_eq_zero_of_ne M hd hsum
              (chowGysinMap_mem_chowPiece G (tmul_mem_tensorPiece ha hb))
        rw [hLHS0, hRHS0]
    intro a b
    let _ : DirectSum.Decomposition (chowPiece ℝ (M ↾ (G : Set α))) :=
      (gradedAlgebraChowPiece ℝ (M ↾ (G : Set α))).toDecomposition
    let _ : DirectSum.Decomposition (chowPiece ℝ (M ／ (G : Set α))) :=
      (gradedAlgebraChowPiece ℝ (M ／ (G : Set α))).toDecomposition
    have hda := DirectSum.sum_support_decompose (chowPiece ℝ (M ↾ (G : Set α))) a
    have hdb := DirectSum.sum_support_decompose (chowPiece ℝ (M ／ (G : Set α))) b
    rw [← hda, ← hdb, TensorProduct.sum_tmul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TensorProduct.tmul_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hpiece i j _
      (DirectSum.decompose (chowPiece ℝ (M ↾ (G : Set α))) a i).2 _
      (DirectSum.decompose (chowPiece ℝ (M ／ (G : Set α))) b j).2
  induction z using TensorProduct.inductionOn with
  | tmul a b => exact htmul a b
  | add z₁ z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]

/-- **Divisor-Class Degree Evaluation**: `deg_M (a * x_G) = (deg_{M ↾ G} ⊗ deg_{M ／ G})(φ_G(a))`. -/
theorem chowDegFull_mul_chowFlatClass (M : Matroid α) [M.Finite] [M.Loopless] {d : ℕ}
    (hd : M.rank = d + 1) (G : M.ProperFlat) (a : ChowRing ℝ M) :
    let _ : (M ↾ (G : Set α)).Loopless := restrictProperFlat_loopless M G
    let _ : (M ／ (G : Set α)).Loopless := contractProperFlat_loopless M G
    chowDegFull M hd (a * chowFlatClass ℝ M G) =
      tensorMulLinear
        (chowDegFull (M ↾ (G : Set α)) (d := M.rk (G : Set α) - 1)
          (by rw [restrictProperFlat_rank]; have := G.one_le_rk; omega))
        (chowDegFull (M ／ (G : Set α)) (d := M.rank - M.rk (G : Set α) - 1)
          (by rw [contractProperFlat_rank]; have := G.rk_lt_rank; omega))
        (chowDivisorMap G a) := by
  rw [← chowGysinMap_one_tmul_one G, mul_chowGysinMap, ← Algebra.TensorProduct.one_def, mul_one]
  exact chowDegFull_chowGysinMap M hd G (chowDivisorMap G a)

end DegreeMapCompat

/-! ### 3. Weisner's Theorem and Mixed Intersection Identity -/

section WeisnerMixedIntersection
variable {α : Type*}

/-- **Weisner's Theorem on `M.Flat`**: for any non-bottom flat `a` and flat `F`,
`∑_{G ≤ F, G ⊔ a = F} M.flatMobius ⊥ G = 0`. -/
theorem sum_weisner_flatMobius (M : Matroid α) [M.Finite] [DecidableEq M.Flat]
    {a F : M.Flat} (ha : a ≠ ⊥) :
    ∑ G ∈ (Finset.Icc (⊥ : M.Flat) F).filter (fun G ↦ G ⊔ a = F), M.flatMobius ⊥ G = 0 := by
  classical
  have hstep1 : ∑ G ∈ (Finset.Icc (⊥ : M.Flat) F).filter (fun G ↦ G ⊔ a = F), M.flatMobius ⊥ G =
      ∑ G ∈ Finset.Icc (⊥ : M.Flat) F,
        M.flatMobius ⊥ G * ∑ H ∈ Finset.Icc (G ⊔ a) F, M.flatMobius H F := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun G _ ↦ ?_
    rw [sum_Icc_flatMobius_left]; split_ifs <;> simp
  rw [hstep1]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma']
  have hswap : (∑ p ∈ (Finset.Icc (⊥ : M.Flat) F).sigma (fun G ↦ Finset.Icc (G ⊔ a) F),
      M.flatMobius ⊥ p.1 * M.flatMobius p.2 F) =
      ∑ q ∈ (Finset.Icc a F).sigma (fun H ↦ Finset.Icc (⊥ : M.Flat) H),
        M.flatMobius q.1 F * M.flatMobius ⊥ q.2 := by
    refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun q hq ↦ ?_) (fun p _ ↦ mul_comm _ _)
    · obtain ⟨hG, hH⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hGaH, hHF⟩ := Finset.mem_Icc.mp hH
      exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨le_sup_right.trans hGaH, hHF⟩,
        Finset.mem_Icc.mpr ⟨bot_le, le_sup_left.trans hGaH⟩⟩
    · cases p₁; cases p₂; cases h; rfl
    · obtain ⟨hH, hG⟩ := Finset.mem_sigma.mp hq
      obtain ⟨haH, hHF⟩ := Finset.mem_Icc.mp hH
      obtain ⟨_, hGH⟩ := Finset.mem_Icc.mp hG
      exact ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨bot_le, hGH.trans hHF⟩,
        Finset.mem_Icc.mpr ⟨sup_le hGH haH, hHF⟩⟩, rfl⟩
  rw [hswap, ← Finset.sum_sigma' (s := Finset.Icc a F) (t := fun H ↦ Finset.Icc (⊥ : M.Flat) H)
    (f := fun H G ↦ M.flatMobius H F * M.flatMobius ⊥ G)]
  refine Finset.sum_eq_zero fun H hH ↦ ?_
  rw [← Finset.mul_sum, sum_Icc_flatMobius_right]
  have hHne : (⊥ : M.Flat) ≠ H := fun hEq ↦ ha (le_bot_iff.mp (hEq ▸ (Finset.mem_Icc.mp hH).1))
  rw [ite_eq_right hHne, mul_zero]

/-- **Restriction Möbius Invariance**: `(M ↾ F).flatMobius ⊥ ⊤ = M.flatMobius ⊥ F` for any flat `F`
of a finite loopless matroid `M`. -/
theorem restrictFlat_flatMobius_bot_top (M : Matroid α) [M.Finite] [M.Loopless] (F : M.Flat) :
    (M ↾ (F : Set α)).flatMobius ⊥ ⊤ = M.flatMobius ⊥ F := by
  let _ : (M ↾ (F : Set α)).Loopless := restrict_loopless M F.subset_ground
  rw [flatMobius_bot_eq_finsum_closure, flatMobius_bot_eq_finsum_closure]
  refine finsum_mem_congr ?_ fun _ _ ↦ rfl
  ext A
  simp only [Set.mem_ofPred_eq, Flat.coe_top, restrict_ground_eq]
  constructor
  · rintro ⟨hAF, hcl⟩
    have hsub : M.closure A ⊆ (F : Set α) := F.closure_coe ▸ M.closure_subset_closure hAF
    rw [restrict_closure_eq M hAF F.subset_ground, inter_eq_self_of_subset_left hsub] at hcl
    exact ⟨hAF, hcl⟩
  · rintro ⟨hAF, hcl⟩
    refine ⟨hAF, ?_⟩
    rw [restrict_closure_eq M hAF F.subset_ground, hcl, Set.inter_self]

private lemma sum_rank_flatMobius_notMem_eq_reducedCharCoeff (M : Matroid α) [M.Finite]
    [M.Loopless] {d k : ℕ} (hd : M.rank = d + 1) (hk : k ≤ d) {e : α} (he : e ∈ M.E) :
    let _ := Fintype.ofFinite M.Flat
    let _ := Classical.decPred (fun G : M.Flat ↦ M.rk (G : Set α) = k ∧ e ∉ (G : Set α))
    ((-1 : ℤ) ^ k *
      ∑ G ∈ Finset.univ.filter (fun G : M.Flat ↦ M.rk (G : Set α) = k ∧ e ∉ (G : Set α)),
        M.flatMobius ⊥ G) = M.reducedCharCoeff k := by
  classical
  let _ := Fintype.ofFinite M.Flat
  let a : M.Flat := Flat.ofClosure M {e}
  have ha_ne : a ≠ ⊥ := fun hEq ↦ by
    have he_mem : e ∈ (a : Set α) := M.mem_closure_of_mem' (mem_singleton e) he
    rw [hEq, Flat.coe_bot, loops_eq_empty] at he_mem
    exact he_mem
  have ha_le_iff : ∀ F : M.Flat, a ≤ F ↔ e ∈ (F : Set α) := fun F ↦
    ⟨fun h ↦ h (M.mem_closure_of_mem' (mem_singleton e) he),
     fun heF ↦ Flat.ofClosure_le_iff.mpr (inter_subset_left.trans (singleton_subset_iff.mpr heF))⟩
  let A : ℕ → ℤ := fun j ↦
    ∑ F ∈ Finset.univ.filter (fun F : M.Flat ↦ M.rk (F : Set α) = j ∧ e ∈ (F : Set α)),
      M.flatMobius ⊥ F
  let B : ℕ → ℤ := fun j ↦
    ∑ G ∈ Finset.univ.filter (fun G : M.Flat ↦ M.rk (G : Set α) = j ∧ e ∉ (G : Set α)),
      M.flatMobius ⊥ G
  have hA0 : A 0 = 0 := by
    refine Finset.sum_eq_zero fun F hF ↦ ?_
    have ⟨h0, heF⟩ := (Finset.mem_filter.mp hF).2
    have hFb : F = ⊥ := by
      by_contra hne
      have hlt : M.rk ((⊥ : M.Flat) : Set α) < M.rk (F : Set α) :=
        grade_strictMono (𝕆 := ℕ) (bot_lt_iff_ne_bot.mpr hne)
      rw [Flat.coe_bot, loops_eq_empty, rk_empty] at hlt; omega
    rw [hFb, Flat.coe_bot, loops_eq_empty] at heF; exact False.elim heF
  have hw_split : ∀ j : ℕ, M.whitneyFirst j = A j + B j := fun j ↦ by
    rw [whitneyFirst_def, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _)]
    have hset : (Set.toFinite {F : M.Flat | M.rk (F : Set α) = j}).toFinset =
        Finset.univ.filter (fun F : M.Flat ↦ M.rk (F : Set α) = j) := by ext F; simp
    rw [hset]
    dsimp only [A, B]
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun F _ ↦ by by_cases h1 : M.rk (F : Set α) = j <;>
      by_cases h2 : e ∈ (F : Set α) <;> simp [h1, h2]
  have hAB : ∀ j : ℕ, A (j + 1) + B j = 0 := fun j ↦ by
    have hsup_rk : ∀ G : M.Flat, e ∉ (G : Set α) →
        M.rk ((G ⊔ a : M.Flat) : Set α) = M.rk (G : Set α) + 1 := fun G heG ↦ by
      have hGa : ((G ⊔ a : M.Flat) : Set α) = M.closure (insert e (G : Set α)) := by
        apply le_antisymm
        · exact show G ⊔ a ≤ Flat.ofClosure M (insert e (G : Set α)) from
            sup_le (show (G : Set α) ⊆ M.closure (insert e (G : Set α)) from
                (Set.subset_insert e _).trans
                  (M.subset_closure _ (insert_subset he G.subset_ground)))
              ((ha_le_iff _).mpr (M.mem_closure_of_mem' (mem_insert e _) he))
        · have hGsub : (G : Set α) ⊆ ((G ⊔ a : M.Flat) : Set α) := le_sup_left (a := G) (b := a)
          have hsub : insert e (G : Set α) ⊆ ((G ⊔ a : M.Flat) : Set α) :=
            insert_subset ((ha_le_iff _).mp le_sup_right) hGsub
          exact (M.closure_subset_closure hsub).trans (G ⊔ a).closure_coe.le
      rw [hGa, rk_closure_eq]
      have h1 := M.eRk_insert_eq_add_one (X := (G : Set α)) ⟨he, by rwa [G.closure_coe]⟩
      rwa [← cast_rk_eq (M.isRkFinite_set _), ← cast_rk_eq (M.isRkFinite_set _),
        ← Nat.cast_one, ← Nat.cast_add, Nat.cast_inj] at h1
    have hWsum : ∑ F ∈ Finset.univ.filter
          (fun F : M.Flat ↦ M.rk (F : Set α) = j + 1 ∧ e ∈ (F : Set α)),
        ∑ G ∈ (Finset.Icc (⊥ : M.Flat) F).filter (fun G ↦ G ⊔ a = F), M.flatMobius ⊥ G = 0 :=
      Finset.sum_eq_zero fun F _ ↦ sum_weisner_flatMobius M ha_ne
    have hsplit_F : ∀ F : M.Flat, M.rk (F : Set α) = j + 1 → e ∈ (F : Set α) →
        (∑ G ∈ (Finset.Icc (⊥ : M.Flat) F).filter (fun G ↦ G ⊔ a = F), M.flatMobius ⊥ G) =
        M.flatMobius ⊥ F + ∑ G ∈ Finset.univ.filter
            (fun G : M.Flat ↦ (M.rk (G : Set α) = j ∧ e ∉ (G : Set α)) ∧ G ⊔ a = F),
          M.flatMobius ⊥ G := fun F hFr heF ↦ by
      have hFmem : F ∈ (Finset.Icc (⊥ : M.Flat) F).filter (fun G ↦ G ⊔ a = F) :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨bot_le, le_rfl⟩,
          sup_eq_left.mpr ((ha_le_iff F).mpr heF)⟩
      rw [← Finset.add_sum_erase _ _ hFmem]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext G
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc, bot_le, true_and,
        Finset.mem_univ]
      constructor
      · rintro ⟨hGF, ⟨_, hGa⟩⟩
        have heG : e ∉ (G : Set α) := fun heG ↦
          hGF (by rw [← hGa, sup_eq_left.mpr ((ha_le_iff G).mpr heG)])
        have hGrk := hsup_rk G heG
        rw [hGa, hFr] at hGrk
        exact ⟨⟨by omega, heG⟩, hGa⟩
      · rintro ⟨⟨_, heG⟩, hGa⟩
        exact ⟨fun hEq ↦ heG (hEq ▸ heF), ⟨hGa ▸ le_sup_left, hGa⟩⟩
    rw [Finset.sum_congr rfl fun F hF ↦ hsplit_F F (Finset.mem_filter.mp hF).2.1
        (Finset.mem_filter.mp hF).2.2, Finset.sum_add_distrib] at hWsum
    have hfiber : ∑ F ∈ Finset.univ.filter
          (fun F : M.Flat ↦ M.rk (F : Set α) = j + 1 ∧ e ∈ (F : Set α)),
        ∑ G ∈ Finset.univ.filter
            (fun G : M.Flat ↦ (M.rk (G : Set α) = j ∧ e ∉ (G : Set α)) ∧ G ⊔ a = F),
          M.flatMobius ⊥ G = B j := by
      have hmaps : ∀ G ∈ Finset.univ.filter
            (fun G : M.Flat ↦ M.rk (G : Set α) = j ∧ e ∉ (G : Set α)),
          G ⊔ a ∈ Finset.univ.filter
            (fun F : M.Flat ↦ M.rk (F : Set α) = j + 1 ∧ e ∈ (F : Set α)) := by
        intro G hG; obtain ⟨hGr, heG⟩ := (Finset.mem_filter.mp hG).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsup_rk G heG, hGr],
          (ha_le_iff _).mp le_sup_right⟩
      dsimp only [B]
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun F _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext G; simp [and_assoc]
    rw [hfiber] at hWsum
    exact hWsum
  have hsum_w : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1), M.whitneyFirst j = B m := by
    intro m
    induction m with
    | zero => rw [Finset.sum_range_one, hw_split 0, hA0, zero_add]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, hw_split (m + 1), ← add_assoc, add_comm (B m) (A (m + 1)),
        hAB m, zero_add]
  rw [reducedCharCoeff_eq_neg_one_pow_mul_sum_whitneyFirst M hd hk, hsum_w k]
  congr 1
  exact Finset.sum_congr (by ext G; simp) fun _ _ ↦ rfl

/-- **Bergman Top Power**: `deg_M (β_M^d) = 1` for every finite loopless matroid of rank `d + 1`. -/
theorem chowDegFull_bergmanBeta_pow (M : Matroid α) [M.Finite] [M.Loopless] {d : ℕ}
    (hd : M.rank = d + 1) :
    chowDegFull M hd (bergmanBetaClass ℝ M ^ d) = 1 := by
  induction d generalizing M with
  | zero =>
    rw [pow_zero, ← chowFlagMonomial_empty ℝ M]
    exact chowDegFull_flagMonomial M hd (by simp) rfl
  | succ m ih =>
    classical
    let _ := Fintype.ofFinite M.ProperFlat
    have hEne : M.E.Nonempty := by
      by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
      have h0 : M.rank = 0 := by rw [← rk_ground, h, rk_empty]
      omega
    obtain ⟨e, he⟩ := hEne
    have he' : e ∈ M.E \ M.loops := mem_sdiff_loops_of_loopless he
    have hβ_eq : bergmanBetaClass ℝ M =
        ∑ G ∈ Finset.univ.filter (fun G : M.ProperFlat ↦ e ∈ (G.carrier : Set α)),
          chowFlatClass ℝ M G := by
      rw [← chowBetaClass_eq_bergmanBetaClass ℝ he', chowBetaClass_def,
        chowIncidenceForm_eq_sum, map_sum]
      simp_rw [← chowFlatClass_def]
    rw [pow_succ]
    conv_lhs => arg 2; arg 2; rw [hβ_eq]
    rw [Finset.mul_sum, map_sum]
    let G₀_flat : M.Flat := Flat.ofClosure M {e}
    have hG₀_rk : M.rk (G₀_flat : Set α) = 1 := by
      have h1 := M.eRk_insert_eq_add_one (X := (∅ : Set α))
        ⟨he, by rw [closure_empty, loops_eq_empty]; exact notMem_empty e⟩
      rw [insert_empty_eq, eRk_empty, zero_add, ← cast_rk_eq (M.isRkFinite_set _)] at h1
      rw [Flat.coe_ofClosure, rk_closure_eq]
      exact_mod_cast h1
    have hG₀_bot : (⊥ : M.Flat) < G₀_flat := by
      refine lt_of_le_of_ne bot_le fun hEq ↦ ?_
      have h0 : M.rk (G₀_flat : Set α) = 0 := by rw [← hEq, Flat.coe_bot, loops_eq_empty, rk_empty]
      omega
    have hG₀_top : G₀_flat < ⊤ := by
      refine lt_of_le_of_ne le_top fun hEq ↦ ?_
      have hr : M.rk (G₀_flat : Set α) = m + 2 := by rw [hEq, Flat.coe_top, rk_ground, hd]
      omega
    let G₀ : M.ProperFlat := ⟨G₀_flat, hG₀_bot, hG₀_top⟩
    have heG₀ : e ∈ (G₀.carrier : Set α) := M.mem_closure_of_mem' (mem_singleton e) he
    rw [Finset.sum_eq_single G₀]
    · rw [chowDegFull_mul_chowFlatClass M hd G₀, map_pow, chowDivisorMap_bergmanBetaClass]
      have hpow : ((1 : ChowRing ℝ (M ↾ (G₀ : Set α))) ⊗ₜ[ℝ]
          bergmanBetaClass ℝ (M ／ (G₀ : Set α))) ^ m =
          (1 : ChowRing ℝ (M ↾ (G₀ : Set α))) ⊗ₜ[ℝ]
            (bergmanBetaClass ℝ (M ／ (G₀ : Set α)) ^ m) := by
        simp
      rw [hpow, tensorMulLinear_tmul]
      let _ : (M ↾ (G₀ : Set α)).Loopless := restrictProperFlat_loopless M G₀
      let _ : (M ／ (G₀ : Set α)).Loopless := contractProperFlat_loopless M G₀
      have hL1 : chowDegFull (M ↾ (G₀ : Set α)) (d := M.rk (G₀ : Set α) - 1)
          (by rw [restrictProperFlat_rank]; have := G₀.one_le_rk; omega) 1 = 1 := by
        have h0 : M.rk (G₀ : Set α) - 1 = 0 := by
          rw [← ProperFlat.coe_carrier]; change M.rk (G₀_flat : Set α) - 1 = 0; omega
        rw [← chowFlagMonomial_empty ℝ (M ↾ (G₀ : Set α))]
        exact chowDegFull_flagMonomial _ _ (by simp) h0.symm
      have hR1 : chowDegFull (M ／ (G₀ : Set α)) (d := M.rank - M.rk (G₀ : Set α) - 1)
          (by rw [contractProperFlat_rank]; have := G₀.rk_lt_rank; omega)
          (bergmanBetaClass ℝ (M ／ (G₀ : Set α)) ^ m) = 1 := by
        have hm : M.rank - M.rk (G₀ : Set α) - 1 = m := by
          have : M.rk (G₀ : Set α) = 1 := hG₀_rk; omega
        have hdR : (M ／ (G₀ : Set α)).rank = m + 1 := by
          rw [contractProperFlat_rank]; have : M.rk (G₀ : Set α) = 1 := hG₀_rk; omega
        convert ih (M ／ (G₀ : Set α)) hdR
      rw [hL1, hR1, one_mul]
    · intro G hG hne
      rw [chowDegFull_mul_chowFlatClass M hd G, map_pow, chowDivisorMap_bergmanBetaClass]
      have hpow : ((1 : ChowRing ℝ (M ↾ (G : Set α))) ⊗ₜ[ℝ]
          bergmanBetaClass ℝ (M ／ (G : Set α))) ^ m =
          (1 : ChowRing ℝ (M ↾ (G : Set α))) ⊗ₜ[ℝ]
            (bergmanBetaClass ℝ (M ／ (G : Set α)) ^ m) := by
        simp
      rw [hpow, tensorMulLinear_tmul]
      let _ : (M ↾ (G : Set α)).Loopless := restrictProperFlat_loopless M G
      have hG₀le : G₀ ≤ G := ProperFlat.carrier_le_carrier.mp <|
        Flat.ofClosure_le_iff.mpr (inter_subset_left.trans
          (singleton_subset_iff.mpr (Finset.mem_filter.mp hG).2))
      have hG₀lt : G₀ < G := lt_of_le_of_ne hG₀le (Ne.symm hne)
      have hGrk : 2 ≤ M.rk (G : Set α) := by
        have := ProperFlat.rk_lt_rk_of_lt hG₀lt
        have : M.rk (G₀ : Set α) = 1 := hG₀_rk; omega
      have hL0 : chowDegFull (M ↾ (G : Set α)) (d := M.rk (G : Set α) - 1)
          (by rw [restrictProperFlat_rank]; have := G.one_le_rk; omega) 1 = 0 :=
        chowDegFull_eq_zero_of_ne _ _ (by omega) SetLike.GradedOne.one_mem
      rw [hL0, zero_mul]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ G₀, heG₀⟩) hnot

/-- **Weisner Mixed Intersection Formula**:
`chowDegFull M hd (β_M^(d - k) * α_M^k) = M.reducedCharCoeff k` for every `k ≤ d`. -/
theorem chowDegFull_beta_pow_mul_alpha_pow :
    ∀ (d : ℕ) (M : Matroid α) [M.Finite] [M.Loopless] (hd : M.rank = d + 1)
      (k : ℕ), k ≤ d →
      chowDegFull M hd (bergmanBetaClass ℝ M ^ (d - k) * bergmanAlphaClass ℝ M ^ k) =
        (M.reducedCharCoeff k : ℝ) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro M hfin hloop hd k hk
    cases k with
    | zero =>
      rw [Nat.sub_zero, pow_zero, mul_one, chowDegFull_bergmanBeta_pow M hd,
        reducedCharCoeff_zero M (by omega), Int.cast_one]
    | succ j =>
      classical
      let _ := Fintype.ofFinite M.ProperFlat
      let _ := Fintype.ofFinite M.Flat
      have hEne : M.E.Nonempty := by
        by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
        have h0 : M.rank = 0 := by rw [← rk_ground, h, rk_empty]
        omega
      obtain ⟨e, he⟩ := hEne
      have he' : e ∈ M.E \ M.loops := mem_sdiff_loops_of_loopless he
      have hα_eq : bergmanAlphaClass ℝ M =
          ∑ G ∈ Finset.univ.filter (fun G : M.ProperFlat ↦ e ∉ (G.carrier : Set α)),
            chowFlatClass ℝ M G := by
        rw [← chowAlphaClass_eq_bergmanAlphaClass ℝ he', chowAlphaClass_def,
          chowComplForm_eq_sum, map_sum]
        simp_rw [← chowFlatClass_def]
      rw [pow_succ (bergmanAlphaClass ℝ M) j, ← mul_assoc]
      conv_lhs => arg 2; arg 2; rw [hα_eq]
      rw [Finset.mul_sum, map_sum]
      have hterm : ∀ G : M.ProperFlat,
          chowDegFull M hd ((bergmanBetaClass ℝ M ^ (d - (j + 1)) *
            bergmanAlphaClass ℝ M ^ j) * chowFlatClass ℝ M G) =
          if M.rk (G : Set α) = j + 1 then ((-1 : ℤ) ^ (j + 1) * M.flatMobius ⊥ G.carrier : ℝ)
          else 0 := by
        intro G
        let _ : (M ↾ (G : Set α)).Loopless := restrictProperFlat_loopless M G
        let _ : (M ／ (G : Set α)).Loopless := contractProperFlat_loopless M G
        rw [chowDegFull_mul_chowFlatClass M hd G, map_mul, map_pow, map_pow,
          chowDivisorMap_bergmanBetaClass, chowDivisorMap_bergmanAlphaClass]
        have hpowR : ((1 : ChowRing ℝ (M ↾ (G : Set α))) ⊗ₜ[ℝ]
            bergmanBetaClass ℝ (M ／ (G : Set α))) ^ (d - (j + 1)) =
            (1 : ChowRing ℝ (M ↾ (G : Set α))) ⊗ₜ[ℝ]
              (bergmanBetaClass ℝ (M ／ (G : Set α)) ^ (d - (j + 1))) := by
          simp
        have hpowL : (bergmanAlphaClass ℝ (M ↾ (G : Set α)) ⊗ₜ[ℝ]
            (1 : ChowRing ℝ (M ／ (G : Set α)))) ^ j =
            (bergmanAlphaClass ℝ (M ↾ (G : Set α)) ^ j) ⊗ₜ[ℝ]
              (1 : ChowRing ℝ (M ／ (G : Set α))) := by
          simp
        rw [hpowR, hpowL, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
          tensorMulLinear_tmul]
        by_cases hGrk : M.rk (G : Set α) = j + 1
        · rw [ite_eq_left hGrk]
          have hR1 : chowDegFull (M ／ (G : Set α)) (d := M.rank - M.rk (G : Set α) - 1)
              (by rw [contractProperFlat_rank]; have := G.rk_lt_rank; omega)
              (bergmanBetaClass ℝ (M ／ (G : Set α)) ^ (d - (j + 1))) = 1 := by
            have heq : M.rank - M.rk (G : Set α) - 1 = d - (j + 1) := by omega
            convert chowDegFull_bergmanBeta_pow (M ／ (G : Set α))
              (d := d - (j + 1)) (by rw [contractProperFlat_rank]; omega)
          have hLval : chowDegFull (M ↾ (G : Set α)) (d := M.rk (G : Set α) - 1)
              (by rw [restrictProperFlat_rank]; have := G.one_le_rk; omega)
              (bergmanAlphaClass ℝ (M ↾ (G : Set α)) ^ j) =
              ((M ↾ (G : Set α)).reducedCharCoeff j : ℝ) := by
            have hj : M.rk (G : Set α) - 1 = j := by omega
            have hdG : (M ↾ (G : Set α)).rank = j + 1 := by rw [restrictProperFlat_rank, hGrk]
            have hih := ih j (by omega) (M ↾ (G : Set α)) hdG j le_rfl
            rw [Nat.sub_self, pow_zero, one_mul] at hih
            convert hih
          rw [hR1, mul_one, hLval]
          have hdG : (M ↾ (G : Set α)).rank = j + 1 := by rw [restrictProperFlat_rank, hGrk]
          rw [← unsignedWhitneyFirst_rank_eq_reducedCharCoeff (M ↾ (G : Set α)) hdG,
            unsignedWhitneyFirst_def, whitneyFirst_def]
          have htop_only : {F : (M ↾ (G : Set α)).Flat |
              (M ↾ (G : Set α)).rk (F : Set α) = j + 1} = {⊤} := by
            ext F; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
            constructor
            · intro hF; by_contra hne
              have hlt : (M ↾ (G : Set α)).rk (F : Set α) <
                  (M ↾ (G : Set α)).rk ((⊤ : (M ↾ (G : Set α)).Flat) : Set α) :=
                grade_strictMono (𝕆 := ℕ) (lt_top_iff_ne_top.mpr hne)
              rw [Flat.coe_top, rk_ground, hdG] at hlt; omega
            · rintro rfl; rw [Flat.coe_top, rk_ground, hdG]
          have hmob : (M ↾ (G : Set α)).flatMobius ⊥ ⊤ = M.flatMobius ⊥ G.carrier :=
            restrictFlat_flatMobius_bot_top M G.carrier
          rw [htop_only, finsum_mem_singleton, hmob]
          push_cast; rfl
        · rw [ite_eq_right hGrk]
          have hL0 : chowDegFull (M ↾ (G : Set α)) (d := M.rk (G : Set α) - 1)
              (by rw [restrictProperFlat_rank]; have := G.one_le_rk; omega)
              (bergmanAlphaClass ℝ (M ↾ (G : Set α)) ^ j) = 0 :=
            chowDegFull_eq_zero_of_ne _ _ (by have := G.one_le_rk; omega)
              (pow_mem_of_mem_one _ (bergmanAlphaClass_mem_chowPiece_one ℝ _) j)
          rw [hL0, zero_mul]
      rw [Finset.sum_congr rfl fun G _ ↦ hterm G, ← Finset.sum_filter,
        Finset.filter_filter]
      have hbij : ∑ G ∈ Finset.univ.filter
            (fun G : M.ProperFlat ↦ e ∉ (G.carrier : Set α) ∧ M.rk (G : Set α) = j + 1),
          ((-1 : ℤ) ^ (j + 1) * M.flatMobius ⊥ G.carrier : ℝ) =
          ∑ F ∈ Finset.univ.filter
              (fun F : M.Flat ↦ M.rk (F : Set α) = j + 1 ∧ e ∉ (F : Set α)),
            ((-1 : ℤ) ^ (j + 1) * M.flatMobius ⊥ F : ℝ) := by
        refine Finset.sum_bij (fun G _ ↦ G.carrier)
          (fun G hG ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hG).2.2,
            (Finset.mem_filter.mp hG).2.1⟩)
          (fun _ _ _ _ h ↦ ProperFlat.carrier_injective h)
          (fun F hF ↦ ?_) (fun _ _ ↦ rfl)
        obtain ⟨hFrk, heF⟩ := (Finset.mem_filter.mp hF).2
        have hbot : (⊥ : M.Flat) < F := lt_of_le_of_ne bot_le fun hEq ↦ by
          have h0 : M.rk (F : Set α) = 0 := by rw [← hEq, Flat.coe_bot, loops_eq_empty, rk_empty]
          omega
        have htop : F < ⊤ := lt_of_le_of_ne le_top fun hEq ↦ by
          have hr : M.rk (F : Set α) = d + 1 := by rw [hEq, Flat.coe_top, rk_ground, hd]
          omega
        exact ⟨⟨F, hbot, htop⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heF, hFrk⟩, rfl⟩
      rw [hbij, ← Finset.mul_sum]
      have hcast := congrArg (Int.cast (R := ℝ))
        (sum_rank_flatMobius_notMem_eq_reducedCharCoeff M hd hk he)
      simpa using hcast

/-- `mixedIntersection` of `(β_M, α_M)` with respect to `chowDeg M hd` recovers
`M.reducedCharCoeff k` for every `k ≤ d`. -/
theorem mixedIntersection_chowDeg_eq_reducedCharCoeff (M : Matroid α) [M.Finite] [M.Loopless]
    {d : ℕ} (hd : M.rank = d + 1) (k : ℕ) (hk : k ≤ d) :
    mixedIntersection (chowPiece ℝ M) d (chowDeg M hd)
      (bergmanBetaClass_mem_chowPiece_one ℝ M) (bergmanAlphaClass_mem_chowPiece_one ℝ M) k hk =
      (M.reducedCharCoeff k : ℝ) := by
  rw [mixedIntersection_apply, chowDeg_apply]
  exact chowDegFull_beta_pow_mul_alpha_pow d M hd k hk

end WeisnerMixedIntersection

end Matroid
