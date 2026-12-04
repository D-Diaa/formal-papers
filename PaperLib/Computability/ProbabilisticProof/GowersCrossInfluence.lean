module

public import PaperLib.Computability.ProbabilisticProof.GowersInfluence

/-!
# Gowers Box Inner Products, Linear Gowers Forms, and Cross-Influence Bounds

This module establishes the quantitative Samorodnitsky–Trevisan direct and inverse bounds between
$2^d$-argument Gowers box inner products (both affine and linear) and coordinate cross-influences:

1. **Low $4$-way cross-influence implies small Gowers box inner product**:
   - `AddCommGroup.norm_gowersBoxInner_le_of_prodCrossInf_le`:
     $\|\langle F \rangle_{U^d}\| \le (5^{d-1} - 3^{d-1})\sqrt{\varepsilon}$ on any finite abelian
     product group $\prod_{j \in \iota} G_j$.
   - `BooleanFunction.norm_gowersBoxInner_boolToZModComplex_le`: sharp
     $2(3^{d-1} - 2^{d-1})\sqrt{\varepsilon} \le 4(3^{d-1} - 2^{d-1})\sqrt{\varepsilon}$ bound for
     $[-1, 1]$-valued functions on the Boolean hypercube.
2. **Linear Gowers inner product and dimension-free pairwise cross-influence inverse theorem**:
   - `AddCommGroup.linearGowersInner` and
     `AddCommGroup.norm_linearGowersInner_sq_le_gowersBoxInner_re`: Cauchy–Schwarz reduction from
     the linear Gowers inner product to the affine Gowers box inner product.
   - `AddCommGroup.exists_prodCrossInf_two_ge_of_norm_linearGowersInner_ge` and
     `BooleanFunction.exists_prodCrossInf_two_ge_of_norm_linearGowersInner_boolToZModComplex_ge`:
     existence of a shared influential coordinate with pairwise cross-influence bounded below
     independently of the ambient dimension $|\iota|$.

## Main declarations

* `AddCommGroup.norm_gowersBoxInner_le_of_prodCrossInf_le`,
  `BooleanFunction.norm_gowersBoxInner_boolToZModComplex_le`.
* `AddCommGroup.linearGowersInner`,
  `AddCommGroup.norm_linearGowersInner_sq_le_gowersBoxInner_re`,
  `AddCommGroup.exists_prodCrossInf_two_ge_of_norm_linearGowersInner_ge`,
  `BooleanFunction.exists_prodCrossInf_two_ge_of_norm_linearGowersInner_boolToZModComplex_ge`.
-/

@[expose] public section
noncomputable section

open Finset
open scoped BigOperators

namespace AddCommGroup

private lemma norm_expect_le_c {κ : Type*} (s : Finset κ) (g : κ → ℂ) :
    ‖𝔼 i ∈ s, g i‖ ≤ 𝔼 i ∈ s, ‖g i‖ := by
  simp only [expect_eq_sum_div_card, norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le s g) (Nat.cast_nonneg _)

private lemma parityConj_mul_c (k : ℕ) (z w : ℂ) :
    parityConj k (z * w) = parityConj k z * parityConj k w := by
  by_cases hk : Even k <;> simp [parityConj_def, hk]

private lemma norm_parityConj_c (k : ℕ) (z : ℂ) : ‖parityConj k z‖ = ‖z‖ := by
  by_cases hk : Even k <;> simp [parityConj_def, hk]

end AddCommGroup

/-! ### 1. Low $4$-Way Cross-Influence Implies Small Gowers Box Inner Product -/

namespace AddCommGroup

section GowersInnerVsCrossInfluence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → Type*}
  [∀ j, AddCommGroup (G j)] [∀ j, Fintype (G j)]

private def snocCase {d : ℕ} {α : Type*} (f₀ f₁ : (Fin d → Bool) → α)
    (τ : Fin (d + 1) → Bool) : α :=
  if τ (Fin.last d) then f₁ (Fin.init τ) else f₀ (Fin.init τ)

private lemma snocCase_false {d : ℕ} {α : Type*} (f₀ f₁ : (Fin d → Bool) → α)
    (ω' : Fin d → Bool) : snocCase f₀ f₁ (Fin.snoc ω' false) = f₀ ω' := by
  simp [snocCase, Fin.snoc_last, Fin.init_snoc]

private lemma snocCase_true {d : ℕ} {α : Type*} (f₀ f₁ : (Fin d → Bool) → α)
    (ω' : Fin d → Bool) : snocCase f₀ f₁ (Fin.snoc ω' true) = f₁ ω' := by
  simp [snocCase, Fin.snoc_last, Fin.init_snoc]

private def quadVertex {d : ℕ} (r : Fin 4) (ω' : Fin d → Bool) : Fin (d + 2) → Bool :=
  match r with
  | ⟨0, _⟩ => Fin.snoc (Fin.snoc ω' false) false
  | ⟨1, _⟩ => Fin.snoc (Fin.snoc ω' true) false
  | ⟨2, _⟩ => Fin.snoc (Fin.snoc ω' false) true
  | ⟨3, _⟩ => Fin.snoc (Fin.snoc ω' true) true

private lemma quadVertex_inj {d : ℕ} {r₁ r₂ : Fin 4} {ω₁ ω₂ : Fin d → Bool}
    (h : quadVertex r₁ ω₁ = quadVertex r₂ ω₂) : r₁ = r₂ ∧ ω₁ = ω₂ := by
  have hlast : (quadVertex r₁ ω₁) (Fin.last (d + 1)) =
      (quadVertex r₂ ω₂) (Fin.last (d + 1)) := congr_fun h _
  have hprev : (Fin.init (quadVertex r₁ ω₁)) (Fin.last d) =
      (Fin.init (quadVertex r₂ ω₂)) (Fin.last d) := congr_fun (congr_arg Fin.init h) _
  have hinit : Fin.init (Fin.init (quadVertex r₁ ω₁)) =
      Fin.init (Fin.init (quadVertex r₂ ω₂)) := congr_arg Fin.init (congr_arg Fin.init h)
  fin_cases r₁ <;> fin_cases r₂ <;>
    simp only [quadVertex, Fin.snoc_last, Fin.init_snoc, Bool.false_eq_true,
      Bool.true_eq_false] at hlast hprev hinit
  all_goals exact ⟨rfl, hinit⟩

private lemma gowersBoxInner_add_two_eq_expect_four {H : Type*} [AddCommGroup H] [Fintype H]
    {d : ℕ} (F : (Fin (d + 2) → Bool) → H → ℂ) :
    gowersBoxInner F = 𝔼 h' : (Fin d → H), 𝔼 x : H, 𝔼 y : H, 𝔼 z : H,
      (∏ ω' : Fin d → Bool,
        parityConj (cubeWeight ω') (F (quadVertex 0 ω') (x + cubeShift ω' h'))) *
      starRingEnd ℂ (∏ ω' : Fin d → Bool,
        parityConj (cubeWeight ω') (F (quadVertex 1 ω') ((x + y) + cubeShift ω' h'))) *
      starRingEnd ℂ (∏ ω' : Fin d → Bool,
        parityConj (cubeWeight ω') (F (quadVertex 2 ω') ((x + z) + cubeShift ω' h'))) *
      (∏ ω' : Fin d → Bool,
        parityConj (cubeWeight ω') (F (quadVertex 3 ω') ((x + y + z) + cubeShift ω' h'))) := by
  rw [gowersBoxInner_succ_eq_expect_gowersBoxInner F]
  simp_rw [gowersBoxInner_succ_eq_expect_gowersBoxInner]
  simp_rw [gowersBoxInner_def]
  conv_lhs =>
    arg 2; ext z; arg 2; ext y; rw [expect_comm]
  conv_lhs =>
    arg 2; ext z; rw [expect_comm]
  rw [expect_comm]
  refine expect_congr rfl fun h' _ ↦ ?_
  rw [expect_comm]
  conv_lhs =>
    arg 2; ext y; rw [expect_comm]
  rw [expect_comm]
  refine expect_congr rfl fun x _ ↦ expect_congr rfl fun y _ ↦ expect_congr rfl fun z _ ↦ ?_
  simp_rw [map_prod]
  rw [← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun ω' _ ↦ ?_
  dsimp [quadVertex]
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    parityConj_mul_c, parityConj_conj]
  have h1 : x + cubeShift ω' h' + y = (x + y) + cubeShift ω' h' := by abel
  have h2 : x + cubeShift ω' h' + z = (x + z) + cubeShift ω' h' := by abel
  have h3 : x + cubeShift ω' h' + y + z = (x + y + z) + cubeShift ω' h' := by abel
  rw [h3, h1, h2]
  ring

private lemma gowersBoxInner_zero_char_eq_snocCase {k : ℕ}
    (F : (Fin (k + 2) → Bool) → (∀ j, G j) → ℂ) :
    let Q : Fin 4 → (Fin k → (∀ j, G j)) → (∀ j, G j) → ℂ := fun r h' x ↦
      ∏ ω' : Fin k → Bool,
        parityConj (cubeWeight ω') (F (quadVertex r ω') (x + cubeShift ω' h'))
    let gFam : (∀ j, G j) → (∀ j, G j) → (Fin (k + 1) → Bool) → (∀ j, G j) → ℂ :=
      fun a b ↦ snocCase
        (fun ω' u ↦ F (quadVertex 0 ω') u *
          starRingEnd ℂ (F (quadVertex 1 ω') (u + a)) *
          starRingEnd ℂ (F (quadVertex 2 ω') (u + b)))
        (fun ω' u ↦ starRingEnd ℂ (F (quadVertex 3 ω') u))
    (𝔼 h' : (Fin k → (∀ j, G j)),
      AddChar.charFourierCoeff (Q 0 h') 0 *
        starRingEnd ℂ (AddChar.charFourierCoeff (Q 1 h') 0) *
        starRingEnd ℂ (AddChar.charFourierCoeff (Q 2 h') 0) *
        AddChar.charFourierCoeff (Q 3 h') 0) =
      𝔼 a : (∀ j, G j), 𝔼 b : (∀ j, G j), gowersBoxInner (gFam a b) := by
  intro Q gFam
  have hpt : ∀ h' : (Fin k → (∀ j, G j)),
      AddChar.charFourierCoeff (Q 0 h') 0 *
        starRingEnd ℂ (AddChar.charFourierCoeff (Q 1 h') 0) *
        starRingEnd ℂ (AddChar.charFourierCoeff (Q 2 h') 0) *
        AddChar.charFourierCoeff (Q 3 h') 0 =
      𝔼 a : (∀ j, G j), 𝔼 b : (∀ j, G j),
        (𝔼 x : (∀ j, G j), ∏ ω' : Fin k → Bool,
          parityConj (cubeWeight ω') (gFam a b (Fin.snoc ω' false) (x + cubeShift ω' h'))) *
        starRingEnd ℂ (𝔼 w : (∀ j, G j), ∏ ω' : Fin k → Bool,
          parityConj (cubeWeight ω') (gFam a b (Fin.snoc ω' true) (w + cubeShift ω' h'))) := by
    intro h'
    have hc0 : ∀ r : Fin 4, AddChar.charFourierCoeff (Q r h') 0 = 𝔼 x, Q r h' x := fun r ↦ by
      rw [AddChar.charFourierCoeff_apply]; simp
    dsimp only [gFam]
    simp_rw [hc0, snocCase_false, snocCase_true]
    have hf1 : (starRingEnd ℂ (𝔼 w : (∀ j, G j), ∏ ω' : Fin k → Bool,
        parityConj (cubeWeight ω') (starRingEnd ℂ (F (quadVertex 3 ω') (w + cubeShift ω' h')))))
        = 𝔼 w, Q 3 h' w := by
      simp_rw [parityConj_conj, ← map_prod, ← map_expect]
      exact starRingEnd_self_apply _
    simp_rw [hf1, ← expect_mul]
    have hf0 : ∀ x a b : (∀ j, G j),
        (∏ ω' : Fin k → Bool, parityConj (cubeWeight ω')
          (F (quadVertex 0 ω') (x + cubeShift ω' h') *
            starRingEnd ℂ (F (quadVertex 1 ω') ((x + cubeShift ω' h') + a)) *
            starRingEnd ℂ (F (quadVertex 2 ω') ((x + cubeShift ω' h') + b)))) =
        Q 0 h' x * starRingEnd ℂ (Q 1 h' (x + a)) * starRingEnd ℂ (Q 2 h' (x + b)) := by
      intro x a b; dsimp [Q]; simp_rw [map_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun ω' _ ↦ ?_
      simp only [parityConj_mul_c, parityConj_conj]
      have ha_sh : x + cubeShift ω' h' + a = (x + a) + cubeShift ω' h' := by abel
      have hb_sh : x + cubeShift ω' h' + b = (x + b) + cubeShift ω' h' := by abel
      rw [ha_sh, hb_sh]
    simp_rw [hf0]
    have h012 : (𝔼 a : (∀ j, G j), 𝔼 b : (∀ j, G j), 𝔼 x : (∀ j, G j),
        Q 0 h' x * starRingEnd ℂ (Q 1 h' (x + a)) * starRingEnd ℂ (Q 2 h' (x + b))) =
        (𝔼 x, Q 0 h' x) * starRingEnd ℂ (𝔼 y, Q 1 h' y) * starRingEnd ℂ (𝔼 y, Q 2 h' y) := by
      rw [expect_comm]; conv_lhs => arg 2; ext b; rw [expect_comm]
      rw [expect_comm]
      have hshift_b : ∀ x : (∀ j, G j),
          (𝔼 b : (∀ j, G j), starRingEnd ℂ (Q 2 h' (x + b))) =
            starRingEnd ℂ (𝔼 y, Q 2 h' y) := fun x ↦ by
        rw [← map_expect]; congr 1
        exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl
      have hshift_a : ∀ x : (∀ j, G j),
          (𝔼 a : (∀ j, G j), starRingEnd ℂ (Q 1 h' (x + a))) =
            starRingEnd ℂ (𝔼 y, Q 1 h' y) := fun x ↦ by
        rw [← map_expect]; congr 1
        exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl
      simp_rw [← expect_mul, ← mul_expect, hshift_a, hshift_b, ← expect_mul]
    rw [h012]
  simp_rw [hpt, gowersBoxInner_succ_eq_expect_mul_conj]
  rw [expect_comm]
  exact expect_congr rfl fun a _ ↦ expect_comm _ _ _

private lemma prodCrossInf_snocCase_le_twenty_five {k : ℕ}
    {F : (Fin (k + 2) → Bool) → (∀ j, G j) → ℂ} (hF : ∀ ω x, ‖F ω x‖ ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hcross : ∀ i : ι, prodCrossInf 4 i F ≤ ε)
    (a b : ∀ j, G j) (i : ι) :
    prodCrossInf 4 i (snocCase
      (fun ω' u ↦ F (quadVertex 0 ω') u *
        starRingEnd ℂ (F (quadVertex 1 ω') (u + a)) *
        starRingEnd ℂ (F (quadVertex 2 ω') (u + b)))
      (fun ω' u ↦ starRingEnd ℂ (F (quadVertex 3 ω') u))) ≤ 25 * ε := by
  let gFam_ab := snocCase
    (fun ω' u ↦ F (quadVertex 0 ω') u *
      starRingEnd ℂ (F (quadVertex 1 ω') (u + a)) *
      starRingEnd ℂ (F (quadVertex 2 ω') (u + b)))
    (fun ω' u ↦ starRingEnd ℂ (F (quadVertex 3 ω') u))
  change prodCrossInf 4 i gFam_ab ≤ 25 * ε
  rw [prodCrossInf_le_iff (by decide) i _ (by positivity)]
  intro S hScard
  by_contra! hall_gt
  have hex_wit : ∀ τ ∈ S, ∃ ω : Fin (k + 2) → Bool,
      Fin.init (Fin.init ω) = Fin.init τ ∧
        (τ (Fin.last k) = true ↔ ω = quadVertex 3 (Fin.init τ)) ∧
        ε < prodCoordInf i (F ω) := by
    intro τ hτ
    have hτ_split : τ = Fin.snoc (Fin.init τ) (τ (Fin.last k)) := (Fin.snoc_init_self τ).symm
    cases hlast : τ (Fin.last k)
    · have hτ_eq : τ = Fin.snoc (Fin.init τ) false := by rw [← hlast]; exact hτ_split
      by_contra! hle3
      have h0_le : prodCoordInf i (F (quadVertex 0 (Fin.init τ))) ≤ ε := by
        refine hle3 (quadVertex 0 (Fin.init τ)) (by simp [quadVertex]) ?_
        simp only [Bool.false_eq_true, false_iff]
        intro hcontra; exact absurd (quadVertex_inj hcontra).1 (by decide)
      have h1_le : prodCoordInf i (F (quadVertex 1 (Fin.init τ))) ≤ ε := by
        refine hle3 (quadVertex 1 (Fin.init τ)) (by simp [quadVertex]) ?_
        simp only [Bool.false_eq_true, false_iff]
        intro hcontra; exact absurd (quadVertex_inj hcontra).1 (by decide)
      have h2_le : prodCoordInf i (F (quadVertex 2 (Fin.init τ))) ≤ ε := by
        refine hle3 (quadVertex 2 (Fin.init τ)) (by simp [quadVertex]) ?_
        simp only [Bool.false_eq_true, false_iff]
        intro hcontra; exact absurd (quadVertex_inj hcontra).1 (by decide)
      have hgt := hall_gt τ hτ
      rw [hτ_eq] at hgt; dsimp [gFam_ab] at hgt; rw [snocCase_false] at hgt
      let u0 : (∀ j, G j) → ℂ := F (quadVertex 0 (Fin.init τ))
      let u1 : (∀ j, G j) → ℂ := fun u ↦ starRingEnd ℂ (F (quadVertex 1 (Fin.init τ)) (u + a))
      let u2 : (∀ j, G j) → ℂ := fun u ↦ starRingEnd ℂ (F (quadVertex 2 (Fin.init τ)) (u + b))
      have hu1_le : ∀ u, ‖u1 u‖ ≤ 1 := fun u ↦ by
        dsimp [u1]; rw [RingHomIsometric.norm_map]; exact hF _ _
      have hu2_le : ∀ u, ‖u2 u‖ ≤ 1 := fun u ↦ by
        dsimp [u2]; rw [RingHomIsometric.norm_map]; exact hF _ _
      have hu01 : ∀ u, ‖u0 u * u1 u‖ ≤ 1 := fun u ↦ by
        rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (hF _ _)).trans (hu1_le u)
      have hb1 := prodCoordInf_mul_le i (f := fun u ↦ u0 u * u1 u) (g := u2) hu01 hu2_le
      have hb2 := prodCoordInf_mul_le i (f := u0) (g := u1) (hF _) hu1_le
      have hu1_inf : prodCoordInf i u1 = prodCoordInf i (F (quadVertex 1 (Fin.init τ))) := by
        dsimp [u1]; rw [prodCoordInf_conj, prodCoordInf_translate]
      have hu2_inf : prodCoordInf i u2 = prodCoordInf i (F (quadVertex 2 (Fin.init τ))) := by
        dsimp [u2]; rw [prodCoordInf_conj, prodCoordInf_translate]
      linarith
    · have hτ_eq : τ = Fin.snoc (Fin.init τ) true := by rw [← hlast]; exact hτ_split
      refine ⟨quadVertex 3 (Fin.init τ), by simp [quadVertex], by simp, ?_⟩
      have hgt := hall_gt τ hτ
      rw [hτ_eq] at hgt; dsimp [gFam_ab] at hgt; rw [snocCase_true, prodCoordInf_conj] at hgt
      linarith
  choose ω_map hω_map using fun τ : S ↦ hex_wit τ.1 τ.2
  have hinj : Function.Injective ω_map := by
    intro τ₁ τ₂ heq; ext1
    have hinit_eq : Fin.init τ₁.1 = Fin.init τ₂.1 := by
      rw [← (hω_map τ₁).1, heq, (hω_map τ₂).1]
    have hlast_eq : τ₁.1 (Fin.last k) = τ₂.1 (Fin.last k) := by
      have hiff1 := (hω_map τ₁).2.1; have hiff2 := (hω_map τ₂).2.1
      rw [heq, hinit_eq] at hiff1
      cases h1 : τ₁.1 (Fin.last k) <;> cases h2 : τ₂.1 (Fin.last k)
      · rfl
      · exfalso; rw [h1] at hiff1; rw [h2] at hiff2
        exact Bool.false_ne_true (hiff1.mpr (hiff2.mp rfl))
      · exfalso; rw [h1] at hiff1; rw [h2] at hiff2
        exact Bool.false_ne_true (hiff2.mpr (hiff1.mp rfl))
      · rfl
    rw [← Fin.snoc_init_self τ₁.1, ← Fin.snoc_init_self τ₂.1, hinit_eq, hlast_eq]
  let Swit := S.attach.image ω_map
  have hSwit_card : Swit.card = 4 := by
    rw [card_image_of_injective _ hinj, card_attach, hScard]
  obtain ⟨ω, hωS, hωle⟩ := (prodCrossInf_le_iff (by decide) i F hε).mp (hcross i) Swit hSwit_card
  obtain ⟨τ, -, rfl⟩ := mem_image.mp hωS
  linarith [(hω_map τ).2.2]

private lemma prodCrossInf_quadSlice_le {k : ℕ}
    {F : (Fin (k + 2) → Bool) → (∀ j, G j) → ℂ} (hF : ∀ ω x, ‖F ω x‖ ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hcross : ∀ i : ι, prodCrossInf 4 i F ≤ ε)
    (h' : Fin k → (∀ j, G j)) (i : ι) :
    prodCrossInf 4 i (fun r : Fin 4 ↦ fun x ↦
      ∏ ω' : Fin k → Bool,
        parityConj (cubeWeight ω') (F (quadVertex r ω') (x + cubeShift ω' h'))) ≤
      (9 : ℝ) ^ k * ε := by
  let Q : Fin 4 → (∀ j, G j) → ℂ := fun r x ↦
    ∏ ω' : Fin k → Bool, parityConj (cubeWeight ω') (F (quadVertex r ω') (x + cubeShift ω' h'))
  change prodCrossInf 4 i Q ≤ (9 : ℝ) ^ k * ε
  have hrhs : 0 ≤ (9 : ℝ) ^ k * ε := mul_nonneg (by positivity) hε
  rw [prodCrossInf_le_iff (by decide) i _ hrhs]
  intro S hScard
  rcases eq_univ_of_card S hScard with rfl
  by_contra! hall_gt
  have hex_quad : ∀ r : Fin 4, ∃ ω' : Fin k → Bool,
      ε < prodCoordInf i (F (quadVertex r ω')) := by
    intro r; by_contra! hle_all
    have hQr_le : prodCoordInf i (Q r) ≤ (9 : ℝ) ^ k * ε := by
      dsimp [Q]
      have h1 := prodCoordInf_cube_prod_le i (F := fun ω' x ↦
        parityConj (cubeWeight ω') (F (quadVertex r ω') (x + cubeShift ω' h')))
        (fun ω' x ↦ by rw [norm_parityConj_c]; exact hF _ _)
      have hterm : ∀ ω' : Fin k → Bool,
          prodCoordInf i (fun x ↦
            parityConj (cubeWeight ω') (F (quadVertex r ω') (x + cubeShift ω' h'))) =
            prodCoordInf i (F (quadVertex r ω')) := fun ω' ↦ by
        rw [prodCoordInf_parityConj, prodCoordInf_translate]
      simp_rw [hterm] at h1
      have hsum_le : (∑ ω' : Fin k → Bool, prodCoordInf i (F (quadVertex r ω'))) ≤
          (2 : ℝ) ^ k * ε :=
        (sum_le_sum fun ω' _ ↦ hle_all ω').trans_eq (by simp [nsmul_eq_mul])
      have h69 : (3 : ℝ) ^ k * ((2 : ℝ) ^ k * ε) ≤ (9 : ℝ) ^ k * ε := by
        rw [← mul_assoc, ← mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) (by norm_num) k) hε
      exact h1.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans h69)
    linarith [hall_gt r (mem_univ r)]
  choose ω_wit hω_wit using hex_quad
  let Swit : Finset (Fin (k + 2) → Bool) := univ.image (fun r : Fin 4 ↦ quadVertex r (ω_wit r))
  have hinj : Function.Injective (fun r : Fin 4 ↦ quadVertex r (ω_wit r)) :=
    fun r₁ r₂ heq ↦ (quadVertex_inj heq).1
  have hSwit_card : Swit.card = 4 := by rw [card_image_of_injective _ hinj]; decide
  obtain ⟨ω, hωS, hωle⟩ := (prodCrossInf_le_iff (by decide) i F hε).mp (hcross i) Swit hSwit_card
  obtain ⟨r, -, rfl⟩ := mem_image.mp hωS
  linarith [hω_wit r]

/-- **Low $4$-way cross-influence implies small Gowers box inner product**:
for $d \ge 1$ and any family
$F : (\mathrm{Fin}\,d \to \mathrm{Bool}) \to (\prod_{j \in \iota} G_j) \to \mathbb{C}$ satisfying
$\|F_\omega(x)\| \le 1$, $\mathbb{E}_x[F_{\mathbf{1}}(x)] = 0$, and
$4\mathrm{XInf}_i(F) \le \varepsilon$ ($\varepsilon \ge 0$) for every coordinate $i \in \iota$,
$$\|\langle F \rangle_{U^d}\| \le (5^{d - 1} - 3^{d - 1})\sqrt{\varepsilon}.$$ -/
theorem norm_gowersBoxInner_le_of_prodCrossInf_le {d : ℕ} (hd : 1 ≤ d)
    {F : (Fin d → Bool) → (∀ j, G j) → ℂ} (hF : ∀ ω x, ‖F ω x‖ ≤ 1)
    (hbal : (𝔼 x : (∀ j, G j), F (fun _ ↦ true) x) = 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hcross : ∀ i : ι, prodCrossInf 4 i F ≤ ε) :
    ‖gowersBoxInner F‖ ≤ ((5 : ℝ) ^ (d - 1) - (3 : ℝ) ^ (d - 1)) * Real.sqrt ε := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction k generalizing ε with
  | zero =>
    let ω₀ : Fin 0 → Bool := Fin.elim0
    have hbal' : (𝔼 y : (∀ j, G j), ∏ ω' : Fin 0 → Bool,
        parityConj (cubeWeight ω') (F (Fin.snoc ω' true) (y + cubeShift ω' default))) = 0 := by
      have hterm : ∀ y : (∀ j, G j),
          (∏ ω' : Fin 0 → Bool,
            parityConj (cubeWeight ω') (F (Fin.snoc ω' true) (y + cubeShift ω' default))) =
            F (fun _ ↦ true) y := by
        intro y
        rw [Fintype.prod_eq_single ω₀ (fun ω h ↦ absurd (Subsingleton.elim ω ω₀) h)]
        have hsnoc : Fin.snoc ω₀ true = (fun _ : Fin 1 ↦ true) := by ext i; fin_cases i; rfl
        have hsh : cubeShift ω₀ (default : Fin 0 → (∀ j, G j)) = 0 := cubeShift_zero _ _
        rw [cubeWeight_zero, parityConj_zero, hsnoc, hsh, add_zero]
      simp_rw [hterm]
      exact hbal
    have huniv0 : ∀ h' : Fin 0 → (∀ j, G j), h' = default := fun h' ↦ Subsingleton.elim _ _
    have hzero : gowersBoxInner F = 0 := by
      rw [gowersBoxInner_succ_eq_expect_mul_conj]
      refine expect_eq_zero fun h' _ ↦ ?_
      rw [huniv0 h', hbal', map_zero, mul_zero]
    rw [hzero, norm_zero]
    simp
  | succ k ih =>
    let Q : Fin 4 → (Fin k → (∀ j, G j)) → (∀ j, G j) → ℂ := fun r h' x ↦
      ∏ ω' : Fin k → Bool,
        parityConj (cubeWeight ω') (F (quadVertex r ω') (x + cubeShift ω' h'))
    have hQ_norm : ∀ r h' x, ‖Q r h' x‖ ≤ 1 := fun r h' x ↦ by
      dsimp [Q]
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun ω' _ ↦ by
        rw [norm_parityConj_c]; exact hF _ _
    have hQ_cross : ∀ h' i, prodCrossInf 4 i (fun r ↦ Q r h') ≤ (9 : ℝ) ^ k * ε :=
      prodCrossInf_quadSlice_le hF hε hcross
    have hbox_eq : gowersBoxInner F = 𝔼 h' : (Fin k → (∀ j, G j)),
        ∑ χ : AddChar (∀ j, G j) ℂ, AddChar.charFourierCoeff (Q 0 h') χ *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 1 h') χ) *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 2 h') χ) *
          AddChar.charFourierCoeff (Q 3 h') χ := by
      have hslice := gowersBoxInner_add_two_eq_expect_four (d := k) F
      rw [hslice]
      exact expect_congr rfl fun h' _ ↦
        expect_four_shift_eq_sum_charFourierCoeff (Q 0 h') (Q 1 h') (Q 2 h') (Q 3 h')
    have hsplit_sum : ∀ h' : (Fin k → (∀ j, G j)),
        (∑ χ : AddChar (∀ j, G j) ℂ, AddChar.charFourierCoeff (Q 0 h') χ *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 1 h') χ) *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 2 h') χ) *
          AddChar.charFourierCoeff (Q 3 h') χ) =
        (AddChar.charFourierCoeff (Q 0 h') 0 *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 1 h') 0) *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 2 h') 0) *
          AddChar.charFourierCoeff (Q 3 h') 0) +
        ∑ χ ∈ univ.erase 0, AddChar.charFourierCoeff (Q 0 h') χ *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 1 h') χ) *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 2 h') χ) *
          AddChar.charFourierCoeff (Q 3 h') χ := fun h' ↦
      (add_sum_erase univ _ (mem_univ 0)).symm
    rw [hbox_eq]; simp_rw [hsplit_sum]; rw [expect_add_distrib]
    refine (norm_add_le _ _).trans ?_
    have hterm_ne0 : ‖𝔼 h' : (Fin k → (∀ j, G j)),
        ∑ χ ∈ univ.erase 0, AddChar.charFourierCoeff (Q 0 h') χ *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 1 h') χ) *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 2 h') χ) *
          AddChar.charFourierCoeff (Q 3 h') χ‖ ≤
        2 * (3 : ℝ) ^ k * Real.sqrt ε := by
      refine (norm_expect_le_c univ _).trans ?_
      refine expect_le univ_nonempty fun h' _ ↦ ?_
      have hb := sum_ne_zero_four_charFourierCoeff_le_of_prodCrossInf_le
        (fun r x ↦ hQ_norm r h' x) (mul_nonneg (by positivity) hε) (hQ_cross h')
      have hsqrt : Real.sqrt ((9 : ℝ) ^ k * ε) = (3 : ℝ) ^ k * Real.sqrt ε := by
        have h9 : (9 : ℝ) ^ k = ((3 : ℝ) ^ k) ^ 2 := by rw [← pow_mul', pow_mul]; norm_num
        rw [h9, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      linarith
    let gFam : (∀ j, G j) → (∀ j, G j) → (Fin (k + 1) → Bool) → (∀ j, G j) → ℂ :=
      fun a b ↦ snocCase
        (fun ω' u ↦ F (quadVertex 0 ω') u *
          starRingEnd ℂ (F (quadVertex 1 ω') (u + a)) *
          starRingEnd ℂ (F (quadVertex 2 ω') (u + b)))
        (fun ω' u ↦ starRingEnd ℂ (F (quadVertex 3 ω') u))
    have hzero_term_eq : (𝔼 h' : (Fin k → (∀ j, G j)),
        AddChar.charFourierCoeff (Q 0 h') 0 *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 1 h') 0) *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 2 h') 0) *
          AddChar.charFourierCoeff (Q 3 h') 0) =
        𝔼 a : (∀ j, G j), 𝔼 b : (∀ j, G j), gowersBoxInner (gFam a b) :=
      gowersBoxInner_zero_char_eq_snocCase F
    have hterm_0 : ‖𝔼 h' : (Fin k → (∀ j, G j)),
        AddChar.charFourierCoeff (Q 0 h') 0 *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 1 h') 0) *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 2 h') 0) *
          AddChar.charFourierCoeff (Q 3 h') 0‖ ≤
        5 * ((5 : ℝ) ^ k - (3 : ℝ) ^ k) * Real.sqrt ε := by
      rw [hzero_term_eq]
      refine (norm_expect_le_c univ _).trans (expect_le univ_nonempty fun a _ ↦ ?_)
      refine (norm_expect_le_c univ _).trans (expect_le univ_nonempty fun b _ ↦ ?_)
      have hg_norm : ∀ τ x, ‖gFam a b τ x‖ ≤ 1 := by
        intro τ x
        dsimp [gFam, snocCase]
        split_ifs
        · rw [RingHomIsometric.norm_map]; exact hF _ _
        · rw [norm_mul, norm_mul, RingHomIsometric.norm_map, RingHomIsometric.norm_map]
          have h01 : ‖F (quadVertex 0 (Fin.init τ)) x‖ *
              ‖F (quadVertex 1 (Fin.init τ)) (x + a)‖ ≤ 1 :=
            (mul_le_of_le_one_left (norm_nonneg _) (hF _ _)).trans (hF _ _)
          exact (mul_le_of_le_one_left (norm_nonneg _) h01).trans (hF _ _)
      have hg_bal : (𝔼 x : (∀ j, G j), gFam a b (fun _ ↦ true) x) = 0 := by
        have h1_true : gFam a b (fun _ ↦ true) =
            fun x ↦ starRingEnd ℂ (F (fun _ ↦ true) x) := by
          ext x
          dsimp [gFam, snocCase]
          have hq3 : quadVertex 3 (fun _ : Fin k ↦ true) = (fun _ : Fin (k + 2) ↦ true) := by
            ext r; cases r using Fin.lastCases
            · simp [quadVertex]
            · rename_i r'
              cases r' using Fin.lastCases <;> simp [quadVertex]
          have hi : (Fin.init fun _ : Fin (k + 1) ↦ true) = fun _ : Fin k ↦ true := rfl
          simp only [hi, hq3]
        rw [h1_true, ← map_expect, hbal, map_zero]
      have hg_cross : ∀ i : ι, prodCrossInf 4 i (gFam a b) ≤ 25 * ε :=
        prodCrossInf_snocCase_le_twenty_five hF hε hcross a b
      have ih_ab := ih (by positivity : 0 ≤ 25 * ε) hg_norm hg_bal hg_cross
      simp only [Nat.add_sub_cancel] at ih_ab
      have hsqrt25 : Real.sqrt (25 * ε) = 5 * Real.sqrt ε := by
        rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by norm_num)]
      rw [hsqrt25] at ih_ab
      linarith
    calc ‖(𝔼 h' : (Fin k → (∀ j, G j)),
          AddChar.charFourierCoeff (Q 0 h') 0 *
            starRingEnd ℂ (AddChar.charFourierCoeff (Q 1 h') 0) *
            starRingEnd ℂ (AddChar.charFourierCoeff (Q 2 h') 0) *
            AddChar.charFourierCoeff (Q 3 h') 0)‖ +
        ‖𝔼 h' : (Fin k → (∀ j, G j)),
          ∑ χ ∈ univ.erase 0, AddChar.charFourierCoeff (Q 0 h') χ *
            starRingEnd ℂ (AddChar.charFourierCoeff (Q 1 h') χ) *
            starRingEnd ℂ (AddChar.charFourierCoeff (Q 2 h') χ) *
            AddChar.charFourierCoeff (Q 3 h') χ‖
      _ ≤ 5 * ((5 : ℝ) ^ k - (3 : ℝ) ^ k) * Real.sqrt ε + 2 * (3 : ℝ) ^ k * Real.sqrt ε :=
          add_le_add hterm_0 hterm_ne0
      _ = ((5 : ℝ) ^ (k + 1 + 1 - 1) - (3 : ℝ) ^ (k + 1 + 1 - 1)) * Real.sqrt ε := by
          simp only [Nat.add_sub_cancel, pow_succ]
          ring

end GowersInnerVsCrossInfluence

end AddCommGroup

namespace BooleanFunction

open AddCommGroup

section BooleanGowersInner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma boolGowersBoxInner_zero_char_eq_snocCase {k : ℕ}
    (f : (Fin (k + 2) → Bool) → (ι → Bool) → ℝ) :
    let F : (Fin (k + 2) → Bool) → (ι → ZMod 2) → ℂ := fun ω ↦ boolToZModComplex (f ω)
    let qReal : Fin 4 → (Fin k → (ι → ZMod 2)) → (ι → Bool) → ℝ := fun r h' x ↦
      ∏ ω' : Fin k → Bool,
        f (AddCommGroup.quadVertex r ω')
          (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + cubeShift ω' h'))
    let Q : Fin 4 → (Fin k → (ι → ZMod 2)) → (ι → ZMod 2) → ℂ := fun r h' ↦
      boolToZModComplex (qReal r h')
    let gReal : (ι → ZMod 2) → (ι → ZMod 2) → (Fin (k + 1) → Bool) → (ι → Bool) → ℝ :=
      fun a b ↦ AddCommGroup.snocCase
        (fun ω' x ↦ f (AddCommGroup.quadVertex 0 ω') x *
          f (AddCommGroup.quadVertex 1 ω')
            (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + a)) *
          f (AddCommGroup.quadVertex 2 ω')
            (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + b)))
        (fun ω' x ↦ f (AddCommGroup.quadVertex 3 ω') x)
    (∀ r h' z, Q r h' z = ∏ ω' : Fin k → Bool,
      parityConj (cubeWeight ω') (F (AddCommGroup.quadVertex r ω') (z + cubeShift ω' h'))) →
    (𝔼 h' : (Fin k → (ι → ZMod 2)),
      AddChar.charFourierCoeff (Q 0 h') 0 *
        starRingEnd ℂ (AddChar.charFourierCoeff (Q 1 h') 0) *
        starRingEnd ℂ (AddChar.charFourierCoeff (Q 2 h') 0) *
        AddChar.charFourierCoeff (Q 3 h') 0) =
      𝔼 a : (ι → ZMod 2), 𝔼 b : (ι → ZMod 2),
        gowersBoxInner (fun τ ↦ boolToZModComplex (gReal a b τ)) := by
  intro F qReal Q gReal hQ_eq
  have hpt : ∀ h' : (Fin k → (ι → ZMod 2)),
      AddChar.charFourierCoeff (Q 0 h') 0 *
        starRingEnd ℂ (AddChar.charFourierCoeff (Q 1 h') 0) *
        starRingEnd ℂ (AddChar.charFourierCoeff (Q 2 h') 0) *
        AddChar.charFourierCoeff (Q 3 h') 0 =
      𝔼 a : (ι → ZMod 2), 𝔼 b : (ι → ZMod 2),
        (𝔼 x : (ι → ZMod 2), ∏ ω' : Fin k → Bool, parityConj (cubeWeight ω')
          (boolToZModComplex (gReal a b (Fin.snoc ω' false)) (x + cubeShift ω' h'))) *
        starRingEnd ℂ (𝔼 w : (ι → ZMod 2), ∏ ω' : Fin k → Bool, parityConj (cubeWeight ω')
          (boolToZModComplex (gReal a b (Fin.snoc ω' true)) (w + cubeShift ω' h'))) := by
    intro h'
    have hc0 : ∀ r : Fin 4, AddChar.charFourierCoeff (Q r h') 0 = 𝔼 x, Q r h' x := fun r ↦ by
      rw [AddChar.charFourierCoeff_apply]; simp
    dsimp only [gReal]
    simp_rw [hc0, AddCommGroup.snocCase_false, AddCommGroup.snocCase_true]
    have hf1 : (starRingEnd ℂ (𝔼 w : (ι → ZMod 2), ∏ ω' : Fin k → Bool,
        parityConj (cubeWeight ω')
          (boolToZModComplex (f (AddCommGroup.quadVertex 3 ω')) (w + cubeShift ω' h')))) =
        𝔼 w, Q 3 h' w := by
      have hQ3 : ∀ w, (∏ ω' : Fin k → Bool, parityConj (cubeWeight ω')
          (boolToZModComplex (f (AddCommGroup.quadVertex 3 ω')) (w + cubeShift ω' h'))) =
          Q 3 h' w := fun w ↦ (hQ_eq 3 h' w).symm
      simp_rw [hQ3]; dsimp [Q]; rw [map_expect]
      exact expect_congr rfl fun w _ ↦ by simp [boolToZModComplex_def]
    simp_rw [hf1, ← expect_mul]
    have hf0 : ∀ x a b : (ι → ZMod 2),
        (∏ ω' : Fin k → Bool, parityConj (cubeWeight ω')
          (boolToZModComplex (fun u ↦ f (AddCommGroup.quadVertex 0 ω') u *
            f (AddCommGroup.quadVertex 1 ω')
              (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm u + a)) *
            f (AddCommGroup.quadVertex 2 ω')
              (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm u + b)))
            (x + cubeShift ω' h'))) =
        Q 0 h' x * starRingEnd ℂ (Q 1 h' (x + a)) * starRingEnd ℂ (Q 2 h' (x + b)) := by
      intro x a b
      rw [hQ_eq 0 h' x, hQ_eq 1 h' (x + a), hQ_eq 2 h' (x + b)]
      simp_rw [map_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun ω' _ ↦ ?_
      have hpc : ∀ r : ℝ, parityConj (cubeWeight ω') (r : ℂ) = (r : ℂ) := fun r ↦ by
        by_cases he : Even (cubeWeight ω') <;> simp [parityConj_def, he]
      dsimp [F]
      simp only [boolToZModComplex_def, hpc, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      have hxs : (fun i ↦ decide ((x + cubeShift ω' h') i = 1)) =
          zmodTwoCubeEquivBool (x + cubeShift ω' h') := rfl
      have hxa : (fun i ↦ decide (((x + a) + cubeShift ω' h') i = 1)) =
          zmodTwoCubeEquivBool ((x + a) + cubeShift ω' h') := rfl
      have hxb : (fun i ↦ decide (((x + b) + cubeShift ω' h') i = 1)) =
          zmodTwoCubeEquivBool ((x + b) + cubeShift ω' h') := rfl
      rw [hxs, hxa, hxb, Equiv.symm_apply_apply]
      have ha_sh : x + cubeShift ω' h' + a = (x + a) + cubeShift ω' h' := by abel
      have hb_sh : x + cubeShift ω' h' + b = (x + b) + cubeShift ω' h' := by abel
      rw [ha_sh, hb_sh]
    simp_rw [hf0]
    have h012 : (𝔼 a : (ι → ZMod 2), 𝔼 b : (ι → ZMod 2), 𝔼 x : (ι → ZMod 2),
        Q 0 h' x * starRingEnd ℂ (Q 1 h' (x + a)) * starRingEnd ℂ (Q 2 h' (x + b))) =
        (𝔼 x, Q 0 h' x) * starRingEnd ℂ (𝔼 y, Q 1 h' y) * starRingEnd ℂ (𝔼 y, Q 2 h' y) := by
      rw [expect_comm]; conv_lhs => arg 2; ext b; rw [expect_comm]
      rw [expect_comm]
      have hshift_b : ∀ x : (ι → ZMod 2),
          (𝔼 b : (ι → ZMod 2), starRingEnd ℂ (Q 2 h' (x + b))) =
            starRingEnd ℂ (𝔼 y, Q 2 h' y) := fun x ↦ by
        rw [← map_expect]; congr 1
        exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl
      have hshift_a : ∀ x : (ι → ZMod 2),
          (𝔼 a : (ι → ZMod 2), starRingEnd ℂ (Q 1 h' (x + a))) =
            starRingEnd ℂ (𝔼 y, Q 1 h' y) := fun x ↦ by
        rw [← map_expect]; congr 1
        exact Fintype.expect_equiv (Equiv.addLeft x) _ _ fun _ ↦ rfl
      simp_rw [← expect_mul, ← mul_expect, hshift_a, hshift_b, ← expect_mul]
    rw [h012]
  simp_rw [hpt, gowersBoxInner_succ_eq_expect_mul_conj]
  rw [expect_comm]
  exact expect_congr rfl fun a _ ↦ expect_comm _ _ _

private lemma prodCrossInf_boolSnocCase_le_nine {k : ℕ}
    {f : (Fin (k + 2) → Bool) → (ι → Bool) → ℝ} (hf : ∀ ω x, |f ω x| ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcross : ∀ i : ι, prodCrossInf 4 i (fun ω ↦ boolToZModComplex (f ω)) ≤ ε)
    (a b : ι → ZMod 2) (i : ι) :
    prodCrossInf 4 i (fun τ ↦ boolToZModComplex (AddCommGroup.snocCase
      (fun ω' x ↦ f (AddCommGroup.quadVertex 0 ω') x *
        f (AddCommGroup.quadVertex 1 ω')
          (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + a)) *
        f (AddCommGroup.quadVertex 2 ω')
          (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + b)))
      (fun ω' x ↦ f (AddCommGroup.quadVertex 3 ω') x) τ)) ≤ 9 * ε := by
  let F : (Fin (k + 2) → Bool) → (ι → ZMod 2) → ℂ := fun ω ↦ boolToZModComplex (f ω)
  let gReal_ab : (Fin (k + 1) → Bool) → (ι → Bool) → ℝ := AddCommGroup.snocCase
    (fun ω' x ↦ f (AddCommGroup.quadVertex 0 ω') x *
      f (AddCommGroup.quadVertex 1 ω')
        (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + a)) *
      f (AddCommGroup.quadVertex 2 ω')
        (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + b)))
    (fun ω' x ↦ f (AddCommGroup.quadVertex 3 ω') x)
  change prodCrossInf 4 i (fun τ ↦ boolToZModComplex (gReal_ab τ)) ≤ 9 * ε
  rw [prodCrossInf_le_iff (by decide) i _ (by positivity)]
  intro S hScard
  by_contra! hall_gt
  have hex_wit : ∀ τ ∈ S, ∃ ω : Fin (k + 2) → Bool,
      Fin.init (Fin.init ω) = Fin.init τ ∧
        (τ (Fin.last k) = true ↔ ω = AddCommGroup.quadVertex 3 (Fin.init τ)) ∧
        ε < prodCoordInf i (F ω) := by
    intro τ hτ
    have hτ_split : τ = Fin.snoc (Fin.init τ) (τ (Fin.last k)) := (Fin.snoc_init_self τ).symm
    cases hlast : τ (Fin.last k)
    · have hτ_eq : τ = Fin.snoc (Fin.init τ) false := by rw [← hlast]; exact hτ_split
      by_contra! hle3
      have h0_le : coordInf i (f (AddCommGroup.quadVertex 0 (Fin.init τ))) ≤ ε := by
        rw [← prodCoordInf_boolToZModComplex]
        refine hle3 (AddCommGroup.quadVertex 0 (Fin.init τ))
          (by simp [AddCommGroup.quadVertex]) ?_
        simp only [Bool.false_eq_true, false_iff]
        intro hc; exact absurd (AddCommGroup.quadVertex_inj hc).1 (by decide)
      have h1_le : coordInf i (f (AddCommGroup.quadVertex 1 (Fin.init τ))) ≤ ε := by
        rw [← prodCoordInf_boolToZModComplex]
        refine hle3 (AddCommGroup.quadVertex 1 (Fin.init τ))
          (by simp [AddCommGroup.quadVertex]) ?_
        simp only [Bool.false_eq_true, false_iff]
        intro hc; exact absurd (AddCommGroup.quadVertex_inj hc).1 (by decide)
      have h2_le : coordInf i (f (AddCommGroup.quadVertex 2 (Fin.init τ))) ≤ ε := by
        rw [← prodCoordInf_boolToZModComplex]
        refine hle3 (AddCommGroup.quadVertex 2 (Fin.init τ))
          (by simp [AddCommGroup.quadVertex]) ?_
        simp only [Bool.false_eq_true, false_iff]
        intro hc; exact absurd (AddCommGroup.quadVertex_inj hc).1 (by decide)
      have hgt := hall_gt τ hτ
      rw [hτ_eq, prodCoordInf_boolToZModComplex] at hgt
      dsimp [gReal_ab] at hgt; rw [AddCommGroup.snocCase_false] at hgt
      let F3 : Fin 3 → (ι → Bool) → ℝ := fun r x ↦
        match r with
        | ⟨0, _⟩ => f (AddCommGroup.quadVertex 0 (Fin.init τ)) x
        | ⟨1, _⟩ => f (AddCommGroup.quadVertex 1 (Fin.init τ))
            (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + a))
        | ⟨2, _⟩ => f (AddCommGroup.quadVertex 2 (Fin.init τ))
            (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + b))
      have hprod3 : (fun x ↦ f (AddCommGroup.quadVertex 0 (Fin.init τ)) x *
          f (AddCommGroup.quadVertex 1 (Fin.init τ))
            (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + a)) *
          f (AddCommGroup.quadVertex 2 (Fin.init τ))
            (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + b))) =
          fun x ↦ ∏ r ∈ (univ : Finset (Fin 3)), F3 r x := by
        ext x; rw [Fin.prod_univ_three]
      rw [hprod3] at hgt
      have hb3 := coordInf_prod_le_card_mul_sum (univ : Finset (Fin 3)) i
        (F := F3) (fun r _ x ↦ by fin_cases r <;> exact hf _ _)
      have hc3 : ((univ : Finset (Fin 3)).card : ℝ) = 3 := by simp
      rw [hc3, Fin.sum_univ_three] at hb3
      dsimp [F3] at hb3
      rw [BooleanFunction.coordInf_shift_zmodTwo,
        BooleanFunction.coordInf_shift_zmodTwo] at hb3
      linarith
    · have hτ_eq : τ = Fin.snoc (Fin.init τ) true := by rw [← hlast]; exact hτ_split
      refine ⟨AddCommGroup.quadVertex 3 (Fin.init τ),
        by simp [AddCommGroup.quadVertex], by simp, ?_⟩
      have hgt := hall_gt τ hτ
      rw [hτ_eq, prodCoordInf_boolToZModComplex] at hgt
      dsimp [gReal_ab] at hgt; rw [AddCommGroup.snocCase_true] at hgt
      dsimp [F]; rw [prodCoordInf_boolToZModComplex]; linarith
  choose ω_map hω_map using fun τ : S ↦ hex_wit τ.1 τ.2
  have hinj : Function.Injective ω_map := by
    intro τ₁ τ₂ heq; ext1
    have hinit_eq : Fin.init τ₁.1 = Fin.init τ₂.1 := by
      rw [← (hω_map τ₁).1, heq, (hω_map τ₂).1]
    have hlast_eq : τ₁.1 (Fin.last k) = τ₂.1 (Fin.last k) := by
      have hiff1 := (hω_map τ₁).2.1; have hiff2 := (hω_map τ₂).2.1
      rw [heq, hinit_eq] at hiff1
      cases h1 : τ₁.1 (Fin.last k) <;> cases h2 : τ₂.1 (Fin.last k)
      · rfl
      · exfalso; rw [h1] at hiff1; rw [h2] at hiff2
        exact Bool.false_ne_true (hiff1.mpr (hiff2.mp rfl))
      · exfalso; rw [h1] at hiff1; rw [h2] at hiff2
        exact Bool.false_ne_true (hiff2.mpr (hiff1.mp rfl))
      · rfl
    rw [← Fin.snoc_init_self τ₁.1, ← Fin.snoc_init_self τ₂.1, hinit_eq, hlast_eq]
  let Swit := S.attach.image ω_map
  have hSwit_card : Swit.card = 4 := by
    rw [card_image_of_injective _ hinj, card_attach, hScard]
  obtain ⟨ω, hωS, hωle⟩ := (prodCrossInf_le_iff (by decide) i F hε).mp (hcross i) Swit hSwit_card
  obtain ⟨τ, -, rfl⟩ := mem_image.mp hωS
  linarith [(hω_map τ).2.2]

private lemma prodCrossInf_boolQuadSlice_le {k : ℕ}
    {f : (Fin (k + 2) → Bool) → (ι → Bool) → ℝ} (hf : ∀ ω x, |f ω x| ≤ 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcross : ∀ i : ι, prodCrossInf 4 i (fun ω ↦ boolToZModComplex (f ω)) ≤ ε)
    (h' : Fin k → (ι → ZMod 2)) (i : ι) :
    prodCrossInf 4 i (fun r : Fin 4 ↦ boolToZModComplex (fun x ↦
      ∏ ω' : Fin k → Bool,
        f (AddCommGroup.quadVertex r ω')
          (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + cubeShift ω' h')))) ≤
      (4 : ℝ) ^ k * ε := by
  let F : (Fin (k + 2) → Bool) → (ι → ZMod 2) → ℂ := fun ω ↦ boolToZModComplex (f ω)
  let Q : Fin 4 → (ι → ZMod 2) → ℂ := fun r ↦ boolToZModComplex (fun x ↦
    ∏ ω' : Fin k → Bool,
      f (AddCommGroup.quadVertex r ω')
        (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + cubeShift ω' h')))
  change prodCrossInf 4 i Q ≤ (4 : ℝ) ^ k * ε
  have hrhs : 0 ≤ (4 : ℝ) ^ k * ε := mul_nonneg (by positivity) hε
  rw [prodCrossInf_le_iff (by decide) i _ hrhs]
  intro S hScard
  rcases eq_univ_of_card S hScard with rfl
  by_contra! hall_gt
  have hex_quad : ∀ r : Fin 4, ∃ ω' : Fin k → Bool,
      ε < prodCoordInf i (F (AddCommGroup.quadVertex r ω')) := by
    intro r; by_contra! hle_all
    have hQr_le : prodCoordInf i (Q r) ≤ (4 : ℝ) ^ k * ε := by
      dsimp [Q]; rw [prodCoordInf_boolToZModComplex]
      have h1 := coordInf_prod_le_card_mul_sum (univ : Finset (Fin k → Bool)) i
        (F := fun ω' x ↦ f (AddCommGroup.quadVertex r ω')
          (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + cubeShift ω' h')))
        (fun ω' _ x ↦ hf _ _)
      have hcard_k : ((univ : Finset (Fin k → Bool)).card : ℝ) = (2 : ℝ) ^ k := by simp
      rw [hcard_k] at h1
      simp_rw [BooleanFunction.coordInf_shift_zmodTwo] at h1
      have hsum_le : (∑ ω' : Fin k → Bool, coordInf i (f (AddCommGroup.quadVertex r ω'))) ≤
          (2 : ℝ) ^ k * ε := by
        calc (∑ ω' : Fin k → Bool, coordInf i (f (AddCommGroup.quadVertex r ω')))
          _ ≤ ∑ _ω' : Fin k → Bool, ε := sum_le_sum fun ω' _ ↦ by
              rw [← prodCoordInf_boolToZModComplex]; exact hle_all ω'
          _ = (2 : ℝ) ^ k * ε := by simp [nsmul_eq_mul]
      have h4k : (2 : ℝ) ^ k * ((2 : ℝ) ^ k * ε) = (4 : ℝ) ^ k * ε := by
        rw [← mul_assoc, ← mul_pow]; norm_num
      exact h1.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq h4k)
    linarith [hall_gt r (mem_univ r)]
  choose ω_wit hω_wit using hex_quad
  let Swit : Finset (Fin (k + 2) → Bool) :=
    univ.image (fun r : Fin 4 ↦ AddCommGroup.quadVertex r (ω_wit r))
  have hinj : Function.Injective (fun r : Fin 4 ↦ AddCommGroup.quadVertex r (ω_wit r)) :=
    fun r₁ r₂ heq ↦ (AddCommGroup.quadVertex_inj heq).1
  have hSwit_card : Swit.card = 4 := by rw [card_image_of_injective _ hinj]; decide
  obtain ⟨ω, hωS, hωle⟩ := (prodCrossInf_le_iff (by decide) i F hε).mp (hcross i) Swit hSwit_card
  obtain ⟨r, -, rfl⟩ := mem_image.mp hωS
  linarith [hω_wit r]

/-- **Sharp Boolean Gowers box inner product vs. $4$-way cross-influence bound**:
for $d \ge 1$ and $f : (\mathrm{Fin}\,d \to \mathrm{Bool}) \to
(\iota \to \mathrm{Bool}) \to [-1, 1]$ with $\mathbb{E}[f_{\mathbf{1}}] = 0$ and
$4\mathrm{XInf}_i(f) \le \varepsilon$ ($\varepsilon \ge 0$) for all $i \in \iota$,
$$\|\langle \mathrm{boolToZModComplex} \circ f \rangle_{U^d}\|
  \le 2\,(3^{d - 1} - 2^{d - 1})\sqrt{\varepsilon}
  \le 4\,(3^{d - 1} - 2^{d - 1})\sqrt{\varepsilon}.$$ -/
theorem norm_gowersBoxInner_boolToZModComplex_le {d : ℕ} (hd : 1 ≤ d)
    {f : (Fin d → Bool) → (ι → Bool) → ℝ} (hf : ∀ ω x, |f ω x| ≤ 1)
    (hbal : cubeExpect (f (fun _ ↦ true)) = 0)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hcross : ∀ i : ι, prodCrossInf 4 i (fun ω ↦ boolToZModComplex (f ω)) ≤ ε) :
    ‖gowersBoxInner (fun ω ↦ boolToZModComplex (f ω))‖ ≤
      2 * ((3 : ℝ) ^ (d - 1) - (2 : ℝ) ^ (d - 1)) * Real.sqrt ε := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  induction k generalizing ε with
  | zero =>
    have hbal_c : (𝔼 z : (ι → ZMod 2), boolToZModComplex (f (fun _ ↦ true)) z) = 0 := by
      rw [expect_boolToZModComplex, hbal, Complex.ofReal_zero]
    have h0 := norm_gowersBoxInner_le_of_prodCrossInf_le (le_refl 1)
      (fun ω z ↦ by rw [norm_boolToZModComplex]; exact hf ω _) hbal_c hε hcross
    simpa using h0
  | succ k ih =>
    let F : (Fin (k + 2) → Bool) → (ι → ZMod 2) → ℂ := fun ω ↦ boolToZModComplex (f ω)
    have hF : ∀ ω z, ‖F ω z‖ ≤ 1 := fun ω z ↦ by
      dsimp [F]; rw [norm_boolToZModComplex]; exact hf ω _
    let qReal : Fin 4 → (Fin k → (ι → ZMod 2)) → (ι → Bool) → ℝ := fun r h' x ↦
      ∏ ω' : Fin k → Bool,
        f (AddCommGroup.quadVertex r ω')
          (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + cubeShift ω' h'))
    let Q : Fin 4 → (Fin k → (ι → ZMod 2)) → (ι → ZMod 2) → ℂ := fun r h' ↦
      boolToZModComplex (qReal r h')
    have hQ_eq : ∀ r h' z, Q r h' z = ∏ ω' : Fin k → Bool,
        parityConj (cubeWeight ω') (F (AddCommGroup.quadVertex r ω') (z + cubeShift ω' h')) := by
      intro r h' z; dsimp [Q, qReal, F]; rw [boolToZModComplex_def, Complex.ofReal_prod]
      refine prod_congr rfl fun ω' _ ↦ ?_
      have hpc : ∀ r : ℝ, parityConj (cubeWeight ω') (r : ℂ) = (r : ℂ) := fun r ↦ by
        by_cases he : Even (cubeWeight ω') <;> simp [parityConj_def, he]
      rw [boolToZModComplex_def, hpc]; congr 1
      have hz : (fun i ↦ decide (z i = 1)) = zmodTwoCubeEquivBool z := rfl
      have hzs : (fun i ↦ decide ((z + cubeShift ω' h') i = 1)) =
          zmodTwoCubeEquivBool (z + cubeShift ω' h') := rfl
      rw [hz, hzs, Equiv.symm_apply_apply]
    have hQ_norm : ∀ r h' z, ‖Q r h' z‖ ≤ 1 := fun r h' z ↦ by
      rw [hQ_eq, norm_prod]
      exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun ω' _ ↦
        (AddCommGroup.norm_parityConj_c _ _).trans_le (hF _ _)
    have hQ_cross : ∀ h' i, prodCrossInf 4 i (fun r ↦ Q r h') ≤ (4 : ℝ) ^ k * ε :=
      prodCrossInf_boolQuadSlice_le hf hε hcross
    have hbox_eq : gowersBoxInner F = 𝔼 h' : (Fin k → (ι → ZMod 2)),
        ∑ χ : AddChar (ι → ZMod 2) ℂ, AddChar.charFourierCoeff (Q 0 h') χ *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 1 h') χ) *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 2 h') χ) *
          AddChar.charFourierCoeff (Q 3 h') χ := by
      rw [AddCommGroup.gowersBoxInner_add_two_eq_expect_four (d := k) F]; simp_rw [← hQ_eq]
      exact expect_congr rfl fun h' _ ↦
        expect_four_shift_eq_sum_charFourierCoeff (Q 0 h') (Q 1 h') (Q 2 h') (Q 3 h')
    have hsplit_sum : ∀ h' : (Fin k → (ι → ZMod 2)),
        (∑ χ : AddChar (ι → ZMod 2) ℂ, AddChar.charFourierCoeff (Q 0 h') χ *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 1 h') χ) *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 2 h') χ) *
          AddChar.charFourierCoeff (Q 3 h') χ) =
        (AddChar.charFourierCoeff (Q 0 h') 0 *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 1 h') 0) *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 2 h') 0) *
          AddChar.charFourierCoeff (Q 3 h') 0) +
        ∑ χ ∈ univ.erase 0, AddChar.charFourierCoeff (Q 0 h') χ *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 1 h') χ) *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 2 h') χ) *
          AddChar.charFourierCoeff (Q 3 h') χ := fun h' ↦
      (add_sum_erase univ _ (mem_univ 0)).symm
    rw [hbox_eq]
    simp_rw [hsplit_sum]
    rw [expect_add_distrib]
    refine (norm_add_le _ _).trans ?_
    have hterm_ne0 : ‖𝔼 h' : (Fin k → (ι → ZMod 2)),
        ∑ χ ∈ univ.erase 0, AddChar.charFourierCoeff (Q 0 h') χ *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 1 h') χ) *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 2 h') χ) *
          AddChar.charFourierCoeff (Q 3 h') χ‖ ≤
        2 * (2 : ℝ) ^ k * Real.sqrt ε := by
      refine (AddCommGroup.norm_expect_le_c univ _).trans
        (expect_le univ_nonempty fun h' _ ↦ ?_)
      have hb := sum_ne_zero_four_charFourierCoeff_le_of_prodCrossInf_le
        (fun r z ↦ hQ_norm r h' z) (mul_nonneg (by positivity) hε) (hQ_cross h')
      have hsqrt : Real.sqrt ((4 : ℝ) ^ k * ε) = (2 : ℝ) ^ k * Real.sqrt ε := by
        have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul', pow_mul]; norm_num
        rw [h4, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      linarith
    let gReal : (ι → ZMod 2) → (ι → ZMod 2) → (Fin (k + 1) → Bool) → (ι → Bool) → ℝ :=
      fun a b ↦ AddCommGroup.snocCase
        (fun ω' x ↦ f (AddCommGroup.quadVertex 0 ω') x *
          f (AddCommGroup.quadVertex 1 ω')
            (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + a)) *
          f (AddCommGroup.quadVertex 2 ω')
            (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + b)))
        (fun ω' x ↦ f (AddCommGroup.quadVertex 3 ω') x)
    have hzero_term_eq : (𝔼 h' : (Fin k → (ι → ZMod 2)),
        AddChar.charFourierCoeff (Q 0 h') 0 *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 1 h') 0) *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 2 h') 0) *
          AddChar.charFourierCoeff (Q 3 h') 0) =
        𝔼 a : (ι → ZMod 2), 𝔼 b : (ι → ZMod 2),
          gowersBoxInner (fun τ ↦ boolToZModComplex (gReal a b τ)) :=
      boolGowersBoxInner_zero_char_eq_snocCase f hQ_eq
    have hterm_0 : ‖𝔼 h' : (Fin k → (ι → ZMod 2)),
        AddChar.charFourierCoeff (Q 0 h') 0 *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 1 h') 0) *
          starRingEnd ℂ (AddChar.charFourierCoeff (Q 2 h') 0) *
          AddChar.charFourierCoeff (Q 3 h') 0‖ ≤
        3 * (2 * ((3 : ℝ) ^ k - (2 : ℝ) ^ k)) * Real.sqrt ε := by
      rw [hzero_term_eq]
      refine (AddCommGroup.norm_expect_le_c univ _).trans
        (expect_le univ_nonempty fun a _ ↦ ?_)
      refine (AddCommGroup.norm_expect_le_c univ _).trans
        (expect_le univ_nonempty fun b _ ↦ ?_)
      have hg_bdd : ∀ τ x, |gReal a b τ x| ≤ 1 := fun τ x ↦ by
        dsimp [gReal, AddCommGroup.snocCase]; split_ifs
        · exact hf _ _
        · rw [abs_mul, abs_mul]
          have h01 : |f (AddCommGroup.quadVertex 0 (Fin.init τ)) x| *
              |f (AddCommGroup.quadVertex 1 (Fin.init τ))
                (zmodTwoCubeEquivBool (zmodTwoCubeEquivBool.symm x + a))| ≤ 1 :=
            (mul_le_of_le_one_left (abs_nonneg _) (hf _ _)).trans (hf _ _)
          exact (mul_le_of_le_one_left (abs_nonneg _) h01).trans (hf _ _)
      have hg_bal : cubeExpect (gReal a b (fun _ ↦ true)) = 0 := by
        have h1_true : gReal a b (fun _ ↦ true) = f (fun _ ↦ true) := by
          ext x; dsimp [gReal, AddCommGroup.snocCase]
          have hq3 : AddCommGroup.quadVertex 3 (fun _ : Fin k ↦ true) =
              (fun _ : Fin (k + 2) ↦ true) := by
            ext r; cases r using Fin.lastCases
            · simp [AddCommGroup.quadVertex]
            · rename_i r'; cases r' using Fin.lastCases <;> simp [AddCommGroup.quadVertex]
          simp only [show (Fin.init fun _ : Fin (k + 1) ↦ true) = fun _ : Fin k ↦ true from rfl,
            hq3]
        rw [h1_true, hbal]
      have hg_cross : ∀ i : ι,
          prodCrossInf 4 i (fun τ ↦ boolToZModComplex (gReal a b τ)) ≤ 9 * ε :=
        prodCrossInf_boolSnocCase_le_nine hf hε hcross a b
      have ih_ab := ih (by positivity : 0 ≤ 9 * ε) hg_bdd hg_bal hg_cross
      simp only [Nat.add_sub_cancel] at ih_ab
      have hsqrt9 : Real.sqrt (9 * ε) = 3 * Real.sqrt ε := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by norm_num)]
      rw [hsqrt9] at ih_ab
      linarith
    calc ‖(𝔼 h' : (Fin k → (ι → ZMod 2)),
          AddChar.charFourierCoeff (Q 0 h') 0 *
            starRingEnd ℂ (AddChar.charFourierCoeff (Q 1 h') 0) *
            starRingEnd ℂ (AddChar.charFourierCoeff (Q 2 h') 0) *
            AddChar.charFourierCoeff (Q 3 h') 0)‖ +
        ‖𝔼 h' : (Fin k → (ι → ZMod 2)),
          ∑ χ ∈ univ.erase 0, AddChar.charFourierCoeff (Q 0 h') χ *
            starRingEnd ℂ (AddChar.charFourierCoeff (Q 1 h') χ) *
            starRingEnd ℂ (AddChar.charFourierCoeff (Q 2 h') χ) *
            AddChar.charFourierCoeff (Q 3 h') χ‖
      _ ≤ 3 * (2 * ((3 : ℝ) ^ k - (2 : ℝ) ^ k)) * Real.sqrt ε +
            2 * (2 : ℝ) ^ k * Real.sqrt ε := add_le_add hterm_0 hterm_ne0
      _ = 2 * ((3 : ℝ) ^ (k + 1 + 1 - 1) - (2 : ℝ) ^ (k + 1 + 1 - 1)) * Real.sqrt ε := by
          simp only [Nat.add_sub_cancel, pow_succ]; ring

end BooleanGowersInner

end BooleanFunction

/-! ### 2. Linear Gowers Inner Product and Pairwise Cross-Influence Inverse Theorem -/

namespace AddCommGroup

section LinearGowers

/-- **Linear Gowers inner product** $\langle F \rangle_{\mathrm{lin}, U^d} =
\mathbb{E}_{h \in H^d} \prod_{\omega \in \{0, 1\}^d} \mathcal{C}^{|\omega|_1}
F_\omega(\sum_{r : \omega_r = 1} h_r)$ on a finite abelian group $H$. -/
def linearGowersInner {d : ℕ} {H : Type*} [AddCommGroup H] [Fintype H]
    (F : (Fin d → Bool) → H → ℂ) : ℂ :=
  𝔼 h : (Fin d → H), ∏ ω : Fin d → Bool, parityConj (cubeWeight ω) (F ω (cubeShift ω h))

/-- Definitional unfolding of `AddCommGroup.linearGowersInner`. -/
lemma linearGowersInner_def {d : ℕ} {H : Type*} [AddCommGroup H] [Fintype H]
    (F : (Fin d → Bool) → H → ℂ) :
    linearGowersInner F =
      𝔼 h : (Fin d → H), ∏ ω : Fin d → Bool,
        parityConj (cubeWeight ω) (F ω (cubeShift ω h)) := rfl

/-- **Cauchy–Schwarz comparison between linear and affine Gowers inner products**:
for $F : (\mathrm{Fin}\,(d + 1) \to \mathrm{Bool}) \to H \to
\mathbb{C}$ satisfying $\|F_\omega(x)\| \le 1$, letting $G_\omega :=
F_{\mathrm{update}\,\omega\,d\,\mathrm{true}}$,
$$\|\langle F \rangle_{\mathrm{lin}, U^{d+1}}\|^2
  \le (\langle G \rangle_{U^{d+1}}).\mathrm{re} \le \|\langle G \rangle_{U^{d+1}}\|.$$ -/
theorem norm_linearGowersInner_sq_le_gowersBoxInner_re {d : ℕ} {H : Type*}
    [AddCommGroup H] [Fintype H] {F : (Fin (d + 1) → Bool) → H → ℂ}
    (hF : ∀ ω x, ‖F ω x‖ ≤ 1) :
    ‖linearGowersInner F‖ ^ 2 ≤
      (gowersBoxInner (fun ω ↦ F (Function.update ω (Fin.last d) true))).re := by
  let snocEq : ((Fin d → H) × H) ≃ (Fin (d + 1) → H) :=
    ⟨fun p ↦ Fin.snoc p.1 p.2, fun h ↦ (Fin.init h, h (Fin.last d)),
      fun p ↦ by ext <;> simp [Fin.init], Fin.snoc_init_self⟩
  let snocBool : ((Fin d → Bool) × Bool) ≃ (Fin (d + 1) → Bool) :=
    ⟨fun p ↦ Fin.snoc p.1 p.2, fun ω ↦ (Fin.init ω, ω (Fin.last d)),
      fun p ↦ by ext <;> simp [Fin.init], Fin.snoc_init_self⟩
  have hlin : linearGowersInner F = 𝔼 h' : (Fin d → H),
      (∏ ω' : Fin d → Bool,
        parityConj (cubeWeight ω') (F (Fin.snoc ω' false) (cubeShift ω' h'))) *
      starRingEnd ℂ (𝔼 x : H, ∏ ω' : Fin d → Bool,
        parityConj (cubeWeight ω') (F (Fin.snoc ω' true) (x + cubeShift ω' h'))) := by
    rw [linearGowersInner_def, ← Fintype.expect_equiv snocEq
      (fun p ↦ ∏ ω : Fin (d + 1) → Bool,
        parityConj (cubeWeight ω) (F ω (cubeShift ω (Fin.snoc p.1 p.2))))
      (fun h ↦ ∏ ω : Fin (d + 1) → Bool, parityConj (cubeWeight ω) (F ω (cubeShift ω h)))
      (fun _ ↦ rfl), ← univ_product_univ, expect_product]
    refine expect_congr rfl fun h' _ ↦ ?_
    have hsplit2 : ∀ x : H,
        (∏ ω : Fin (d + 1) → Bool,
          parityConj (cubeWeight ω) (F ω (cubeShift ω (Fin.snoc h' x)))) =
        (∏ ω' : Fin d → Bool,
          parityConj (cubeWeight ω') (F (Fin.snoc ω' false) (cubeShift ω' h'))) *
        starRingEnd ℂ (∏ ω' : Fin d → Bool,
          parityConj (cubeWeight ω') (F (Fin.snoc ω' true) (x + cubeShift ω' h'))) := by
      intro x
      rw [← Fintype.prod_equiv snocBool
        (fun p ↦ parityConj (cubeWeight (Fin.snoc p.1 p.2))
          (F (Fin.snoc p.1 p.2) (cubeShift (Fin.snoc p.1 p.2) (Fin.snoc h' x))))
        (fun ω ↦ parityConj (cubeWeight ω) (F ω (cubeShift ω (Fin.snoc h' x))))
        (fun _ ↦ rfl), Fintype.prod_prod_type]
      have hp : ∀ ω' : Fin d → Bool,
          (∏ b : Bool, parityConj (cubeWeight (Fin.snoc ω' b))
            (F (Fin.snoc ω' b) (cubeShift (Fin.snoc ω' b) (Fin.snoc h' x)))) =
          parityConj (cubeWeight ω') (F (Fin.snoc ω' false) (cubeShift ω' h')) *
          starRingEnd ℂ (parityConj (cubeWeight ω')
            (F (Fin.snoc ω' true) (x + cubeShift ω' h'))) := by
        intro ω'
        rw [Fintype.prod_bool, mul_comm, cubeWeight_snoc_false, cubeShift_snoc_false,
          Fin.init_snoc, cubeWeight_snoc_true, add_comm (cubeWeight ω') 1, parityConj_add,
          parityConj_one, cubeShift_snoc_true, Fin.init_snoc, Fin.snoc_last,
          add_comm (cubeShift ω' h') x]
      simp_rw [hp, prod_mul_distrib, map_prod]
    simp_rw [hsplit2, ← mul_expect, ← map_expect]
  have hg_re : (gowersBoxInner (fun ω ↦ F (Function.update ω (Fin.last d) true))).re =
      𝔼 h' : (Fin d → H), ‖𝔼 x : H, ∏ ω' : Fin d → Bool,
        parityConj (cubeWeight ω') (F (Fin.snoc ω' true) (x + cubeShift ω' h'))‖ ^ 2 := by
    rw [gowersBoxInner_succ_eq_expect_mul_conj, Complex.re_expect]
    refine expect_congr rfl fun h' _ ↦ ?_
    have hupd0 : ∀ ω' : Fin d → Bool,
        Function.update (Fin.snoc (α := fun _ ↦ Bool) ω' false) (Fin.last d) true =
          Fin.snoc (α := fun _ ↦ Bool) ω' true := by
      intro ω'; ext r; cases r using Fin.lastCases <;> simp
    have hupd1 : ∀ ω' : Fin d → Bool,
        Function.update (Fin.snoc (α := fun _ ↦ Bool) ω' true) (Fin.last d) true =
          Fin.snoc (α := fun _ ↦ Bool) ω' true := by
      intro ω'; ext r; cases r using Fin.lastCases <;> simp
    simp_rw [hupd0, hupd1]
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h1 : ‖linearGowersInner F‖ ≤ 𝔼 h' : (Fin d → H),
      ‖𝔼 x : H, ∏ ω' : Fin d → Bool,
        parityConj (cubeWeight ω') (F (Fin.snoc ω' true) (x + cubeShift ω' h'))‖ := by
    rw [hlin]
    refine (norm_expect_le_c univ _).trans (expect_le_expect fun h' _ ↦ ?_)
    rw [norm_mul, RingHomIsometric.norm_map]
    have hp1 : ‖∏ ω' : Fin d → Bool,
        parityConj (cubeWeight ω') (F (Fin.snoc ω' false) (cubeShift ω' h'))‖ ≤ 1 := by
      rw [norm_prod]
      exact prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun ω' _ ↦ by
        rw [norm_parityConj_c]; exact hF _ _
    exact mul_le_of_le_one_left (norm_nonneg _) hp1
  rw [hg_re]
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  have hvar : 0 ≤ finVar (fun h' : (Fin d → H) ↦
      ((‖𝔼 x : H, ∏ ω' : Fin d → Bool,
        parityConj (cubeWeight ω') (F (Fin.snoc ω' true) (x + cubeShift ω' h'))‖ : ℝ) : ℂ)) :=
    finVar_nonneg _
  rw [finVar_eq_expect_norm_sq_sub] at hvar
  simp only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), ← Complex.ofReal_expect,
    Real.norm_of_nonneg (expect_nonneg fun _ _ ↦ norm_nonneg _)] at hvar
  linarith

/-- **Dimension-free pairwise cross-influence inverse theorem for linear Gowers inner products**:
if $d \ge 1$,
$\|F_\omega(x)\| \le 1$, $\mathbb{E}_x[F_{\mathbf{1}}(x)] = 0$, and
$0 < \varepsilon \le \|\langle F \rangle_{\mathrm{lin}, U^d}\|$, then there exists a coordinate
$i \in \iota$ such that
$$2\mathrm{XInf}_i(F) \ge \frac{\varepsilon^4}{5^{4(d - 1)}}.$$ -/
theorem exists_prodCrossInf_two_ge_of_norm_linearGowersInner_ge {ι : Type*} [Fintype ι]
    [DecidableEq ι] {G : ι → Type*} [∀ j, AddCommGroup (G j)] [∀ j, Fintype (G j)]
    {d : ℕ} (hd : 1 ≤ d) {F : (Fin d → Bool) → (∀ j, G j) → ℂ}
    (hF : ∀ ω x, ‖F ω x‖ ≤ 1)
    (hbal : (𝔼 x : (∀ j, G j), F (fun _ ↦ true) x) = 0)
    {ε : ℝ} (hε : 0 < ε) (hlin : ε ≤ ‖linearGowersInner F‖) :
    ∃ i : ι, ε ^ 4 / (5 : ℝ) ^ (4 * (d - 1)) ≤ prodCrossInf 2 i F := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  have hne_ι : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have hsub : Subsingleton (∀ j : ι, G j) :=
      ⟨fun x y ↦ funext fun j ↦ hempty.elim j⟩
    have huniv0 : (univ : Finset (∀ j : ι, G j)) = {0} := by
      ext x
      simp only [mem_univ, mem_singleton, true_iff]
      exact Subsingleton.elim x 0
    have hf1_zero : F (fun _ ↦ true) 0 = 0 := by
      rw [huniv0, expect_singleton] at hbal
      exact hbal
    have hlin_zero : linearGowersInner F = 0 := by
      rw [linearGowersInner_def]
      refine expect_eq_zero fun h _ ↦ ?_
      refine prod_eq_zero (mem_univ (fun _ : Fin (k + 1) ↦ true)) ?_
      rw [Subsingleton.elim (cubeShift _ h) 0, hf1_zero]
      simp [parityConj_def]
    rw [hlin_zero, norm_zero] at hlin
    linarith
  let φ : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) :=
    fun ω ↦ Function.update ω (Fin.last k) true
  have hfib : ∀ y : (Fin (k + 1) → Bool), #{x : (Fin (k + 1) → Bool) | φ x = y} ≤ 2 := by
    intro y
    have hsub : univ.filter (fun x : (Fin (k + 1) → Bool) ↦ φ x = y) ⊆
        {Function.update y (Fin.last k) false, Function.update y (Fin.last k) true} := by
      intro x hx
      have hxy : Function.update x (Fin.last k) true = y := (mem_filter.mp hx).2
      rw [mem_insert, mem_singleton]
      cases hlast : x (Fin.last k)
      · left; ext r; by_cases hr : r = Fin.last k
        · subst hr; simp [hlast]
        · rw [← hxy]; simp [hr]
      · right; ext r; by_cases hr : r = Fin.last k
        · subst hr; simp [hlast]
        · rw [← hxy]; simp [hr]
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
  have hsq : ε ^ 2 ≤ ‖gowersBoxInner (fun ω ↦ F (φ ω))‖ := by
    have h1 := pow_le_pow_left₀ hε.le hlin 2
    have h2 := norm_linearGowersInner_sq_le_gowersBoxInner_re hF
    exact h1.trans (h2.trans (Complex.re_le_norm _))
  by_cases hk0 : k = 0
  · subst hk0
    let η0 : ℝ := univ.sup' univ_nonempty (fun i : ι ↦ prodCrossInf 4 i (fun ω ↦ F (φ ω)))
    have hη0_nn : 0 ≤ η0 := by
      obtain ⟨i₀⟩ := hne_ι
      exact (prodCrossInf_nonneg 4 i₀ _).trans
        (le_sup' (fun i : ι ↦ prodCrossInf 4 i (fun ω ↦ F (φ ω))) (mem_univ i₀))
    have hbal_phi : (𝔼 x : (∀ j, G j), F (φ (fun _ ↦ true)) x) = 0 := by
      have hphi1 : φ (fun _ ↦ true) = (fun _ ↦ true) := by ext r; simp [φ]
      rw [hphi1, hbal]
    have h0 := norm_gowersBoxInner_le_of_prodCrossInf_le (le_refl 1)
      (fun ω x ↦ hF (φ ω) x) hbal_phi hη0_nn
      (fun i ↦ le_sup' (fun j : ι ↦ prodCrossInf 4 j (fun ω ↦ F (φ ω))) (mem_univ i))
    simp only [tsub_self, pow_zero, sub_self, zero_mul] at h0
    exfalso
    nlinarith [hsq, h0, sq_pos_of_pos hε]
  · by_contra! hall_lt
    let δ : ℝ := ε ^ 4 / (5 : ℝ) ^ (4 * k)
    have hδ_nn : 0 ≤ δ := by positivity
    have hcross4 : ∀ i : ι, prodCrossInf 4 i (fun ω ↦ F (φ ω)) ≤ δ := fun i ↦
      (prodCrossInf_four_comp_le_two i F φ hfib).trans (hall_lt i).le
    have hbal_phi : (𝔼 x : (∀ j, G j), F (φ (fun _ ↦ true)) x) = 0 := by
      have hphi1 : φ (fun _ ↦ true) = (fun _ ↦ true) := by ext r; simp [φ]
      rw [hphi1, hbal]
    have hbox := norm_gowersBoxInner_le_of_prodCrossInf_le (Nat.le_add_left 1 k)
      (fun ω x ↦ hF (φ ω) x) hbal_phi hδ_nn hcross4
    simp only [Nat.add_sub_cancel] at hbox
    have hsqrt_δ : Real.sqrt δ = ε ^ 2 / (5 : ℝ) ^ (2 * k) := by
      have hδ_eq : δ = (ε ^ 2 / (5 : ℝ) ^ (2 * k)) ^ 2 := by
        dsimp [δ]; rw [div_pow, ← pow_mul, ← pow_mul]; ring_nf
      rw [hδ_eq, Real.sqrt_sq (by positivity)]
    rw [hsqrt_δ] at hbox
    have hstrict : ((5 : ℝ) ^ k - (3 : ℝ) ^ k) * (ε ^ 2 / (5 : ℝ) ^ (2 * k)) < ε ^ 2 := by
      have h5k_ge : (5 : ℝ) ≤ (5 : ℝ) ^ k := le_self_pow₀ (by norm_num) hk0
      have h52k : (5 : ℝ) ^ k < (5 : ℝ) ^ (2 * k) := by
        rw [two_mul, pow_add]
        nlinarith [show (0 : ℝ) < (5 : ℝ) ^ k by positivity]
      have hnum_lt : (5 : ℝ) ^ k - (3 : ℝ) ^ k < (5 : ℝ) ^ (2 * k) := by
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
        linarith
      rw [mul_div_assoc', div_lt_iff₀ (by positivity), mul_comm (ε ^ 2)]
      exact mul_lt_mul_of_pos_right hnum_lt (sq_pos_of_pos hε)
    linarith

end LinearGowers

end AddCommGroup

namespace BooleanFunction

open AddCommGroup

/-- **Sharp Boolean pairwise cross-influence inverse theorem for linear Gowers inner products**:
if $d \ge 1$, $|f_\omega(x)| \le 1$,
$\mathrm{cubeExpect}\,(f\,\mathbf{1}) = 0$, and
$0 < \varepsilon \le \|\langle \mathrm{boolToZModComplex} \circ f \rangle_{\mathrm{lin}, U^d}\|$,
then there exists $i \in \iota$ such that
$$2\mathrm{XInf}_i(f) \ge \frac{\varepsilon^4}{16^d}.$$ -/
theorem exists_prodCrossInf_two_ge_of_norm_linearGowersInner_boolToZModComplex_ge
    {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (hd : 1 ≤ d)
    {f : (Fin d → Bool) → (ι → Bool) → ℝ} (hf : ∀ ω x, |f ω x| ≤ 1)
    (hbal : cubeExpect (f (fun _ ↦ true)) = 0)
    {ε : ℝ} (hε : 0 < ε)
    (hlin : ε ≤ ‖linearGowersInner (fun ω ↦ boolToZModComplex (f ω))‖) :
    ∃ i : ι, ε ^ 4 / (16 : ℝ) ^ d ≤
      prodCrossInf 2 i (fun ω ↦ boolToZModComplex (f ω)) := by
  have hbal_c : (𝔼 z : (ι → ZMod 2), boolToZModComplex (f (fun _ ↦ true)) z) = 0 := by
    rw [expect_boolToZModComplex, hbal, Complex.ofReal_zero]
  obtain ⟨i₀, _⟩ := exists_prodCrossInf_two_ge_of_norm_linearGowersInner_ge hd
    (fun ω z ↦ by rw [norm_boolToZModComplex]; exact hf ω _) hbal_c hε hlin
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  clear hd
  let F : (Fin (k + 1) → Bool) → (ι → ZMod 2) → ℂ := fun ω ↦ boolToZModComplex (f ω)
  let φ : (Fin (k + 1) → Bool) → (Fin (k + 1) → Bool) :=
    fun ω ↦ Function.update ω (Fin.last k) true
  have hfib : ∀ y : (Fin (k + 1) → Bool), #{x : (Fin (k + 1) → Bool) | φ x = y} ≤ 2 := by
    intro y
    have hsub : univ.filter (fun x : (Fin (k + 1) → Bool) ↦ φ x = y) ⊆
        {Function.update y (Fin.last k) false, Function.update y (Fin.last k) true} := by
      intro x hx
      have hxy : Function.update x (Fin.last k) true = y := (mem_filter.mp hx).2
      rw [mem_insert, mem_singleton]
      cases hlast : x (Fin.last k)
      · left; ext r; by_cases hr : r = Fin.last k
        · subst hr; simp [hlast]
        · rw [← hxy]; simp [hr]
      · right; ext r; by_cases hr : r = Fin.last k
        · subst hr; simp [hlast]
        · rw [← hxy]; simp [hr]
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
  have hsq : ε ^ 2 ≤ ‖gowersBoxInner (fun ω ↦ F (φ ω))‖ := by
    have h1 := pow_le_pow_left₀ hε.le hlin 2
    have h2 := norm_linearGowersInner_sq_le_gowersBoxInner_re
      (F := F) (fun ω z ↦ by dsimp [F]; rw [norm_boolToZModComplex]; exact hf ω _)
    exact h1.trans (h2.trans (Complex.re_le_norm _))
  by_contra! hall_lt
  let δ : ℝ := ε ^ 4 / (16 : ℝ) ^ (k + 1)
  have hcross4 : ∀ i : ι, prodCrossInf 4 i (fun ω ↦ boolToZModComplex (f (φ ω))) ≤ δ := fun i ↦
    (prodCrossInf_four_comp_le_two i F φ hfib).trans (hall_lt i).le
  have hbal_phi : cubeExpect (f (φ (fun _ ↦ true))) = 0 := by
    have hphi1 : φ (fun _ ↦ true) = (fun _ ↦ true) := by ext r; simp [φ]
    rw [hphi1, hbal]
  have hbox := norm_gowersBoxInner_boolToZModComplex_le (Nat.le_add_left 1 k)
    (fun ω x ↦ hf (φ ω) x) hbal_phi (by positivity : 0 ≤ δ) hcross4
  simp only [Nat.add_sub_cancel] at hbox
  have hsqrt_δ : Real.sqrt δ = ε ^ 2 / (4 : ℝ) ^ (k + 1) := by
    have hδ_eq : δ = (ε ^ 2 / (4 : ℝ) ^ (k + 1)) ^ 2 := by
      dsimp [δ]; rw [div_pow, ← pow_mul, show (16 : ℝ) = 4 ^ 2 by norm_num, ← pow_mul]
      ring_nf
    rw [hδ_eq, Real.sqrt_sq (by positivity)]
  rw [hsqrt_δ] at hbox
  have hstrict : 2 * ((3 : ℝ) ^ k - (2 : ℝ) ^ k) * (ε ^ 2 / (4 : ℝ) ^ (k + 1)) < ε ^ 2 := by
    have hnum_lt : 2 * ((3 : ℝ) ^ k - (2 : ℝ) ^ k) < (4 : ℝ) ^ (k + 1) := by
      have h34 : (3 : ℝ) ^ k ≤ (4 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
      rw [pow_succ]
      linarith
    rw [mul_div_assoc', div_lt_iff₀ (by positivity), mul_comm (ε ^ 2)]
    exact mul_lt_mul_of_pos_right hnum_lt (sq_pos_of_pos hε)
  linarith

end BooleanFunction
