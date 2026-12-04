module

public import PaperLib.LinearAlgebra.QuadraticForm.FiniteFieldClassification
public import PaperLib.LinearAlgebra.QuadraticForm.FiniteFieldRecurrence

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Rank-Class Enumeration of Quadratic Forms over Finite Fields

Exact enumeration of quadratic forms `Q : QuadraticForm F (Fin m → F)` over an arbitrary finite
field `F` (`q = Fintype.card F`, characteristic `2` and odd characteristic unified) by odd
radical corank `quadRank Q = 2 * ℓ + 1` and signed even-corank type `IsEvenSignedForm τ j Q`.

## Main declarations

- `QuadraticForm.card_quadraticForm_quadRank_odd_eq`: exact count
  `quadFormOddRankCount (Fintype.card F) m ℓ` of odd-corank (`2 * ℓ + 1`) quadratic forms on
  `Fin m → F`.
- `QuadraticForm.card_quadraticForm_isEvenSignedForm_eq`: exact count
  `quadFormOffMidpointCount (Fintype.card F) m j τ` of signed even-corank (`IsEvenSignedForm τ j`)
  quadratic forms on `Fin m → F` for `τ ∈ {1, -1}`.
-/

public section

open Finset

namespace QuadraticForm

private lemma isEvenSignedForm_pos {F : Type*} [Field F] [Fintype F] {m j : ℕ} {τ : ℤ}
    {Q : QuadraticForm F (Fin m → F)} (h : IsEvenSignedForm τ j Q) : 1 ≤ j :=
  ((isEvenSignedForm_iff τ j Q).mp h).1

private lemma isEvenSignedForm_sgn {F : Type*} [Field F] [Fintype F] {m j : ℕ} {τ : ℤ}
    {Q : QuadraticForm F (Fin m → F)} (h : IsEvenSignedForm τ j Q) : τ = 1 ∨ τ = -1 :=
  ((isEvenSignedForm_iff τ j Q).mp h).2.1

private lemma isEvenSignedForm_quadRank {F : Type*} [Field F] [Fintype F] {m j : ℕ} {τ : ℤ}
    {Q : QuadraticForm F (Fin m → F)} (h : IsEvenSignedForm τ j Q) : quadRank Q = 2 * j :=
  ((isEvenSignedForm_iff τ j Q).mp h).2.2.1

private lemma isEvenSignedForm_not_zero {F : Type*} [Field F] [Fintype F] {m j : ℕ} {τ : ℤ} :
    ¬ IsEvenSignedForm τ j (0 : QuadraticForm F (Fin m → F)) := fun h ↦ by
  have h1 := isEvenSignedForm_pos h
  have hr := isEvenSignedForm_quadRank h
  rw [quadRank_zero] at hr; omega

private def prodZeroLeftIso {K W U V : Type*} [CommRing K]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    {A : QuadraticForm K U} {B : QuadraticForm K V} (e : A.IsometryEquiv B) :
    ((0 : QuadraticForm K W).prod A).IsometryEquiv ((0 : QuadraticForm K W).prod B) where
  toLinearEquiv := LinearEquiv.prodCongr (LinearEquiv.refl K W) e.toLinearEquiv
  map_app' := fun ⟨_, u⟩ ↦ by simp [QuadraticMap.prod_apply, e.map_app]

private noncomputable def linearMapSplitEquiv {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {W U : Submodule F V} (hcompl : IsCompl W U) :
    (V →ₗ[F] F) ≃ (W →ₗ[F] F) × (U →ₗ[F] F) :=
  let ψ := Submodule.prodEquivOfIsCompl W U hcompl
  { toFun := fun L ↦ (L.domRestrict W, L.domRestrict U)
    invFun := fun p ↦ (p.1.comp (LinearMap.fst F W U) +
      p.2.comp (LinearMap.snd F W U)).comp ψ.symm.toLinearMap
    left_inv := fun L ↦ LinearMap.ext fun v ↦ by
      have hv : v = ((ψ.symm v).1 : V) + ((ψ.symm v).2 : V) := (ψ.apply_symm_apply v).symm
      change L (ψ.symm v).1 + L (ψ.symm v).2 = L v
      conv_rhs => rw [hv, map_add]
    right_inv := fun ⟨L₁, L₂⟩ ↦ Prod.ext
      (LinearMap.ext fun w ↦ by
        have h : ψ.symm (w : V) = (w, 0) := ψ.injective (by simp [ψ])
        simp [LinearMap.domRestrict, h])
      (LinearMap.ext fun u ↦ by
        have h : ψ.symm (u : V) = (0, u) := ψ.injective (by simp [ψ])
        simp [LinearMap.domRestrict, h]) }

private lemma card_snoc_filter_eq_sum {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (P : QuadraticForm F (Fin (m + 1) → F) → Prop) :
    Nat.card {Q : QuadraticForm F (Fin (m + 1) → F) // P Q} =
      ∑ Q₀ : QuadraticForm F (Fin m → F),
        Nat.card {lc : ((Fin m → F) →ₗ[F] F) × F //
          P ((snocDecompEquiv F m).symm (Q₀, lc.1, lc.2))} := by
  classical
  have _ : Finite ((Fin m → F) →ₗ[F] F) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let _ : Fintype ((Fin m → F) →ₗ[F] F) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rw [← (snocDecompEquiv F m).symm.toEquiv.sum_comp]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun Q₀ _ ↦ ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  rfl

private lemma card_lc_domRestrict_ne_zero {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (Q₀ : QuadraticForm F (Fin m → F)) :
    Nat.card {lc : ((Fin m → F) →ₗ[F] F) × F // lc.1.domRestrict Q₀.radical ≠ 0} =
      (Fintype.card F ^ m - Fintype.card F ^ quadRank Q₀) * Fintype.card F := by
  classical
  obtain ⟨U₁, hcompl⟩ := Submodule.exists_isCompl Q₀.radical
  let φL := linearMapSplitEquiv (F := F) hcompl
  have _ : Finite ((Fin m → F) →ₗ[F] F) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have _ : Finite (Q₀.radical →ₗ[F] F) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have _ : Finite (U₁ →ₗ[F] F) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  let e : {lc : ((Fin m → F) →ₗ[F] F) × F // lc.1.domRestrict Q₀.radical ≠ 0} ≃
      {f : Q₀.radical →ₗ[F] F // f ≠ 0} × (U₁ →ₗ[F] F) × F :=
    { toFun := fun ⟨⟨L, c⟩, h⟩ ↦ ⟨⟨(φL L).1, h⟩, (φL L).2, c⟩
      invFun := fun ⟨⟨f, hf⟩, g, c⟩ ↦ ⟨(φL.symm (f, g), c), by
        have hfst : (φL.symm (f, g)).domRestrict Q₀.radical = f :=
          congrArg Prod.fst (φL.right_inv (f, g))
        rwa [hfst]⟩
      left_inv := fun ⟨⟨L, c⟩, _⟩ ↦ Subtype.ext <| Prod.ext (φL.left_inv L) rfl
      right_inv := fun ⟨⟨f, _⟩, g, c⟩ ↦ Prod.ext
        (Subtype.ext (congrArg Prod.fst (φL.right_inv (f, g))))
        (Prod.ext (congrArg Prod.snd (φL.right_inv (f, g))) rfl) }
  have hc_rad : Nat.card {f : Q₀.radical →ₗ[F] F // f ≠ 0} =
      Fintype.card F ^ Module.finrank F Q₀.radical - 1 := by
    let _ : Fintype (Q₀.radical →ₗ[F] F) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card,
      natCard_eq_card_pow_finrank F (Q₀.radical →ₗ[F] F), Subspace.dual_finrank_eq]
  have hc_U₁ : Nat.card (U₁ →ₗ[F] F) = Fintype.card F ^ quadRank Q₀ := by
    rw [natCard_eq_card_pow_finrank F (U₁ →ₗ[F] F), Subspace.dual_finrank_eq]
    have h1 := Submodule.finrank_add_eq_of_isCompl hcompl
    have h2 := finrank_radical_add_quadRank Q₀
    rw [Module.finrank_fin_fun] at h1 h2
    rw [show Module.finrank F U₁ = quadRank Q₀ by omega]
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, hc_rad, hc_U₁,
    Nat.card_eq_fintype_card (α := F), Nat.sub_mul, one_mul, ← mul_assoc, ← pow_add,
    finrank_radical_add_quadRank Q₀, Module.finrank_fin_fun, ← Nat.sub_mul]

private lemma linearMap_eq_symm_zero_of_domRestrict_eq_zero {F : Type*} [Field F] {m : ℕ}
    {Q₀ : QuadraticForm F (Fin m → F)} {U₁ : Submodule F (Fin m → F)}
    (hcompl : IsCompl Q₀.radical U₁) {L : (Fin m → F) →ₗ[F] F}
    (hL0 : L.domRestrict Q₀.radical = 0) :
    L = (linearMapSplitEquiv hcompl).symm (0, L.domRestrict U₁) := by
  have hpair : (L.domRestrict Q₀.radical, L.domRestrict U₁) = (0, L.domRestrict U₁) :=
    Prod.ext hL0 rfl
  exact ((linearMapSplitEquiv (F := F) hcompl).left_inv L).symm.trans
    (congrArg (linearMapSplitEquiv (F := F) hcompl).symm hpair)

private lemma card_lc_domRestrict_zero_equiv {F : Type*} [Field F] {m : ℕ}
    {Q₀ : QuadraticForm F (Fin m → F)} {U₁ : Submodule F (Fin m → F)}
    (hcompl : IsCompl Q₀.radical U₁) (P' : (U₁ →ₗ[F] F) × F → Prop) :
    Nat.card {lc : ((Fin m → F) →ₗ[F] F) × F //
        lc.1.domRestrict Q₀.radical = 0 ∧ P' (lc.1.domRestrict U₁, lc.2)} =
      Nat.card {p : (U₁ →ₗ[F] F) × F // P' p} := by
  let φL := linearMapSplitEquiv (F := F) hcompl
  refine Nat.card_congr
    { toFun := fun ⟨⟨L, c⟩, _, hp⟩ ↦ ⟨(L.domRestrict U₁, c), hp⟩
      invFun := fun ⟨⟨L₁, c⟩, hp⟩ ↦ ⟨(φL.symm (0, L₁), c), by
        have h := φL.right_inv (0, L₁)
        refine ⟨congrArg Prod.fst h, ?_⟩
        have hs : (φL (φL.symm (0, L₁))).2 = L₁ := congrArg Prod.snd h
        change P' ((φL (φL.symm (0, L₁))).2, c)
        rwa [hs]⟩
      left_inv := fun ⟨⟨L, c⟩, h0, _⟩ ↦ Subtype.ext <| Prod.ext
        (linearMap_eq_symm_zero_of_domRestrict_eq_zero hcompl h0).symm rfl
      right_inv := fun ⟨⟨L₁, c⟩, _⟩ ↦ Subtype.ext <| Prod.ext
        (congrArg Prod.snd (φL.right_inv (0, L₁))) rfl }

private lemma card_odd_binary_fiber {F U₀ U₁ : Type*} [Field F] [Fintype F]
    [AddCommGroup U₀] [Module F U₀] [FiniteDimensional F U₀]
    [AddCommGroup U₁] [Module F U₁] {a : F} {ℓ : ℕ} (hdimU₀ : Module.finrank F U₀ = 2 * ℓ)
    (Q₁ : QuadraticForm F U₁) (L₁_split : (U₁ →ₗ[F] F) ≃ (U₀ →ₗ[F] F) × F)
    (v : (U₀ →ₗ[F] F) → U₁) (R : QuadraticForm F (Fin 2 → F) → Prop) :
    Nat.card {p : (U₁ →ₗ[F] F) × F //
        R (binaryForm a (L₁_split p.1).2 (p.2 - Q₁ (v (L₁_split p.1).1)))} =
      Fintype.card F ^ (2 * ℓ) * Nat.card {bd : F × F // R (binaryForm a bd.1 bd.2)} := by
  let e : {p : (U₁ →ₗ[F] F) × F //
      R (binaryForm a (L₁_split p.1).2 (p.2 - Q₁ (v (L₁_split p.1).1)))} ≃
      (U₀ →ₗ[F] F) × {bd : F × F // R (binaryForm a bd.1 bd.2)} :=
    { toFun := fun ⟨⟨L₁, c⟩, hp⟩ ↦
        ⟨(L₁_split L₁).1, ⟨((L₁_split L₁).2, c - Q₁ (v (L₁_split L₁).1)), hp⟩⟩
      invFun := fun ⟨L₀, ⟨⟨b, d⟩, hp⟩⟩ ↦
        ⟨(L₁_split.symm (L₀, b), d + Q₁ (v L₀)), by simpa using hp⟩
      left_inv := fun ⟨⟨L₁, c⟩, _⟩ ↦ Subtype.ext <| Prod.ext
        (by simp) (by dsimp only; ring)
      right_inv := fun ⟨L₀, ⟨⟨b, d⟩, _⟩⟩ ↦ Prod.ext
        (by simp) (Subtype.ext <| Prod.ext (by simp) (by simp)) }
  rw [Nat.card_congr e, Nat.card_prod, natCard_eq_card_pow_finrank F (U₀ →ₗ[F] F),
    Subspace.dual_finrank_eq, hdimU₀]

private lemma sum_ite_eq_natCard_mul {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P]
    (v : ℚ) :
    (∑ a : α, (if P a then v else 0)) = (Nat.card {a : α // P a} : ℚ) * v := by
  simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_zero, add_zero,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma nat_cast_mul_pred_div_two (q : ℕ) (hq : 1 ≤ q) :
    ((q * (q - 1) / 2 : ℕ) : ℚ) = (q : ℚ) * ((q : ℚ) - 1) / 2 := by
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self q
  have h1 : q * (q - 1) = 2 * k := by omega
  have h2 : q * (q - 1) / 2 = k := by omega
  have h1q : (q : ℚ) * ((q - 1 : ℕ) : ℚ) = 2 * (k : ℚ) := by exact_mod_cast h1
  rw [Nat.cast_sub hq] at h1q
  push_cast at h1q
  rw [h2]; linarith

private abbrev CountsProp (F : Type*) [Field F] [Fintype F] (m : ℕ) : Prop :=
  (∀ ℓ : ℕ, (Nat.card {Q : QuadraticForm F (Fin m → F) // quadRank Q = 2 * ℓ + 1} : ℚ) =
    quadFormOddRankRat (Fintype.card F : ℚ) m ℓ) ∧
  (∀ (j : ℕ) (τ : ℤ), (τ = 1 ∨ τ = -1) →
    (Nat.card {Q : QuadraticForm F (Fin m → F) // IsEvenSignedForm τ j Q} : ℚ) =
      quadFormOffMidpointRat (Fintype.card F : ℚ) m j τ)

private lemma count_odd_step {F : Type*} [Field F] [Fintype F] (m : ℕ)
    (hIH : CountsProp F m) (ℓ : ℕ) :
    (Nat.card {Q : QuadraticForm F (Fin (m + 1) → F) // quadRank Q = 2 * ℓ + 1} : ℚ) =
      quadFormOddRankRat (Fintype.card F : ℚ) (m + 1) ℓ := by
  classical
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq : (2 : ℚ) ≤ (Fintype.card F : ℚ) := by exact_mod_cast hq2
  rw [card_snoc_filter_eq_sum (fun Q : QuadraticForm F (Fin (m + 1) → F) ↦ quadRank Q = 2 * ℓ + 1)]
  let f (Q₀ : QuadraticForm F (Fin m → F)) : ℕ :=
    Nat.card {lc : ((Fin m → F) →ₗ[F] F) × F //
      quadRank ((snocDecompEquiv F m).symm (Q₀, lc.1, lc.2)) = 2 * ℓ + 1}
  have hf_zero : f 0 = if ℓ = 0 then Fintype.card F - 1 else 0 := by
    dsimp only [f]
    split_ifs with hℓ0
    · subst hℓ0
      let e : {lc : ((Fin m → F) →ₗ[F] F) × F //
          quadRank ((snocDecompEquiv F m).symm (0, lc.1, lc.2)) = 1} ≃ {c : F // c ≠ 0} :=
        { toFun := fun ⟨⟨L, c⟩, h⟩ ↦ ⟨c, by
            by_cases hL : L = 0
            · subst hL; intro hc0; subst hc0
              have : (snocDecompEquiv F m).symm (0, 0, 0) = 0 := map_zero _
              rw [this, quadRank_zero] at h; omega
            · have hrE := isEvenSignedForm_quadRank
                (isEvenSignedForm_snoc_of_zero (m := m) (Q₀ := 0) rfl hL c)
              dsimp only at h; rw [hrE] at h; omega⟩
          invFun := fun ⟨c, hc⟩ ↦ ⟨(0, c), (quadRank_snoc_zero_of_eq_zero rfl hc).1⟩
          left_inv := fun ⟨⟨L, c⟩, h⟩ ↦ by
            have hL0 : L = 0 := by
              by_contra hL
              have hrE := isEvenSignedForm_quadRank
                (isEvenSignedForm_snoc_of_zero (m := m) (Q₀ := 0) rfl hL c)
              dsimp only at h; rw [hrE] at h; omega
            subst hL0; rfl
          right_inv := fun ⟨_, _⟩ ↦ rfl }
      rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_ne',
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    · suffices h0 : IsEmpty {lc : ((Fin m → F) →ₗ[F] F) × F //
          quadRank ((snocDecompEquiv F m).symm (0, lc.1, lc.2)) = 2 * ℓ + 1} from
        Nat.card_eq_zero.mpr (Or.inl h0)
      refine ⟨fun ⟨⟨L, c⟩, h⟩ ↦ ?_⟩
      by_cases hL : L = 0
      · subst hL; by_cases hc : c = 0
        · subst hc
          have h0' : (snocDecompEquiv F m).symm (0, 0, 0) = 0 := map_zero _
          rw [h0', quadRank_zero] at h; omega
        · have hr1 := (quadRank_snoc_zero_of_eq_zero (m := m) (Q₀ := 0) rfl hc).1
          dsimp only at h; rw [hr1] at h; omega
      · have hrE := isEvenSignedForm_quadRank
          (isEvenSignedForm_snoc_of_zero (m := m) (Q₀ := 0) rfl hL c)
        dsimp only at h; rw [hrE] at h; omega
  have hf_odd : ∀ (Q₀ : QuadraticForm F (Fin m → F)) (ℓ₀ : ℕ), quadRank Q₀ = 2 * ℓ₀ + 1 →
      f Q₀ = if ℓ₀ = ℓ then Fintype.card F ^ (2 * ℓ + 1)
        else if ℓ₀ + 1 = ℓ then
          (Fintype.card F ^ m - Fintype.card F ^ (2 * ℓ - 1)) * Fintype.card F
        else 0 := by
    intro Q₀ ℓ₀ hr₀
    have hz₀ := natCard_zero_eq_of_quadRank_odd hr₀
    dsimp only [f]
    obtain ⟨U₁, hcompl, hrad₁, hdim₁, _, hiso₁⟩ := exists_ortho_snoc_complement_iso Q₀
    have hdimU₁ : Module.finrank F U₁ = 2 * ℓ₀ + 1 := by omega
    obtain ⟨U₀, a, ha, hdimU₀, hradU₀, _, L₁_split, hshift⟩ :=
      exists_ortho_split_odd_hyperplane hrad₁ hdimU₁
    have hdimW : Module.finrank F Q₀.radical + (2 * ℓ₀ + 1) = m := by
      have hsum := finrank_radical_add_quadRank Q₀; rwa [Module.finrank_fin_fun, hr₀] at hsum
    have hfib_IH : ℓ₀ = 0 ∨ ∃ τ₀ : ℤ, (τ₀ = 1 ∨ τ₀ = -1) ∧
        (Nat.card {u : U₀ // (Q₀.restrict U₁).restrict U₀ u = 0} : ℤ) =
          (Fintype.card F : ℤ) ^ (2 * ℓ₀ - 1) +
            τ₀ * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (ℓ₀ - 1) ∧
        ∀ b : F, b ≠ 0 → (Nat.card {u : U₀ // (Q₀.restrict U₁).restrict U₀ u = b} : ℤ) =
          (Fintype.card F : ℤ) ^ (2 * ℓ₀ - 1) - τ₀ * (Fintype.card F : ℤ) ^ (ℓ₀ - 1) := by
      by_cases h0 : ℓ₀ = 0
      · exact Or.inl h0
      · exact Or.inr (fibers_nondegenerate_even hradU₀ (by omega) hdimU₀)
    let snocZeroL (L₁ : U₁ →ₗ[F] F) := (linearMapSplitEquiv (F := F) hcompl).symm (0, L₁)
    have hiff_nz : ∀ L c, L.domRestrict Q₀.radical ≠ 0 →
        (quadRank ((snocDecompEquiv F m).symm (Q₀, L, c)) = 2 * ℓ + 1 ↔ ℓ₀ + 1 = ℓ) := by
      intro L c hL; rw [(quadRank_snoc_of_domRestrict_ne_zero Q₀ hL c).1, hr₀]; omega
    have hiff_z : ∀ (L₁ : U₁ →ₗ[F] F) (c : F),
        (quadRank ((snocDecompEquiv F m).symm (Q₀, snocZeroL L₁, c)) = 2 * ℓ + 1 ↔
          ℓ₀ = ℓ ∧
            let p₁ := L₁_split L₁; let v := Classical.choose (hshift p₁.1)
            quadRank (binaryForm a p₁.2 (c - (Q₀.restrict U₁) v)) = 1 ∧
              Nat.card {x : Fin 2 → F // binaryForm a p₁.2 (c - (Q₀.restrict U₁) v) x = 0} =
                Fintype.card F) := by
      intro L₁ c
      have hL0 : (snocZeroL L₁).domRestrict Q₀.radical = 0 :=
        congrArg Prod.fst ((linearMapSplitEquiv (F := F) hcompl).right_inv (0, L₁))
      have hL1 : (snocZeroL L₁).domRestrict U₁ = L₁ :=
        congrArg Prod.snd ((linearMapSplitEquiv (F := F) hcompl).right_inv (0, L₁))
      obtain ⟨eQ⟩ := hiso₁ (snocZeroL L₁) c hL0
      rw [hL1] at eQ
      let p₁ := L₁_split L₁; let v := Classical.choose (hshift p₁.1)
      obtain ⟨eBin⟩ := Classical.choose_spec (hshift p₁.1) p₁.2 c
      rw [L₁_split.symm_apply_apply L₁] at eBin
      let eP := prodZeroLeftIso (K := F) (W := Q₀.radical)
        (U := ↥U₁ × F) (V := ↥U₀ × (Fin 2 → F)) eBin
      have heQ' := eQ.trans eP
      have hcomb := fibers_odd_prod_binary hradU₀ hdimU₀ hfib_IH hdimW
        (binaryForm a p₁.2 (c - (Q₀.restrict U₁) v))
      rw [quadRank_eq_of_isometryEquiv heQ']
      rcases binaryForm_trichotomy ha p₁.2 (c - (Q₀.restrict U₁) v) with
        hdeg | hsplit | hanis
      · rw [(hcomb.1 hdeg).1]; exact ⟨fun h ↦ ⟨by omega, hdeg⟩, fun ⟨h, _⟩ ↦ by omega⟩
      · obtain ⟨_, _, hr2, _⟩ := hcomb.2 1 hsplit
        rw [hr2]
        exact ⟨fun h ↦ by omega, fun ⟨_, hd, _⟩ ↦ by
          have hr_bin := isEvenSignedForm_quadRank hsplit
          dsimp only [p₁, v] at hr_bin
          rw [hr_bin] at hd; omega⟩
      · obtain ⟨_, _, hr2, _⟩ := hcomb.2 (-1) hanis
        rw [hr2]
        exact ⟨fun h ↦ by omega, fun ⟨_, hd, _⟩ ↦ by
          have hr_bin := isEvenSignedForm_quadRank hanis
          dsimp only [p₁, v] at hr_bin
          rw [hr_bin] at hd; omega⟩
    split_ifs with h_eq h_succ
    · subst h_eq
      have hsub : {lc : ((Fin m → F) →ₗ[F] F) × F //
          quadRank ((snocDecompEquiv F m).symm (Q₀, lc.1, lc.2)) = 2 * ℓ₀ + 1} ≃
          {p : (U₁ →ₗ[F] F) × F //
            let p₁ := L₁_split p.1; let v := Classical.choose (hshift p₁.1)
            quadRank (binaryForm a p₁.2 (p.2 - (Q₀.restrict U₁) v)) = 1 ∧
              Nat.card {x : Fin 2 → F // binaryForm a p₁.2 (p.2 - (Q₀.restrict U₁) v) x = 0} =
                Fintype.card F} :=
        { toFun := fun ⟨⟨L, c⟩, h⟩ ↦ ⟨(L.domRestrict U₁, c), by
            have hL0 : L.domRestrict Q₀.radical = 0 := by
              by_contra hnz; have := (hiff_nz L c hnz).mp h; omega
            have hLeq := linearMap_eq_symm_zero_of_domRestrict_eq_zero hcompl hL0
            have h' := h; nth_rw 1 [hLeq] at h'
            exact ((hiff_z (L.domRestrict U₁) c).mp h').2⟩
          invFun := fun ⟨⟨L₁, c⟩, hp⟩ ↦ ⟨(snocZeroL L₁, c), (hiff_z L₁ c).mpr ⟨rfl, hp⟩⟩
          left_inv := fun ⟨⟨L, c⟩, h⟩ ↦ Subtype.ext <| Prod.ext (by
            have hL0 : L.domRestrict Q₀.radical = 0 := by
              by_contra hnz; have := (hiff_nz L c hnz).mp h; omega
            exact (linearMap_eq_symm_zero_of_domRestrict_eq_zero hcompl hL0).symm) rfl
          right_inv := fun ⟨⟨L₁, c⟩, _⟩ ↦ Subtype.ext <| Prod.ext
            (congrArg Prod.snd ((linearMapSplitEquiv (F := F) hcompl).right_inv (0, L₁))) rfl }
      rw [Nat.card_congr hsub, card_odd_binary_fiber hdimU₀ (Q₀.restrict U₁) L₁_split
        (fun L₀ ↦ (Classical.choose (hshift L₀)).1)
        (fun P ↦ quadRank P = 1 ∧ Nat.card {x : Fin 2 → F // P x = 0} = Fintype.card F),
        (card_binaryForm_classes ha).1, ← pow_succ]
    · subst h_succ
      have heq_set : {lc : ((Fin m → F) →ₗ[F] F) × F //
          quadRank ((snocDecompEquiv F m).symm (Q₀, lc.1, lc.2)) = 2 * (ℓ₀ + 1) + 1} ≃
          {lc : ((Fin m → F) →ₗ[F] F) × F // lc.1.domRestrict Q₀.radical ≠ 0} :=
        { toFun := fun ⟨⟨L, c⟩, h⟩ ↦ ⟨(L, c), fun h0 ↦ by
            rw [linearMap_eq_symm_zero_of_domRestrict_eq_zero hcompl h0] at h
            have := ((hiff_z (L.domRestrict U₁) c).mp h).1; omega⟩
          invFun := fun ⟨⟨L, c⟩, hnz⟩ ↦ ⟨(L, c), (hiff_nz L c hnz).mpr rfl⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      rw [Nat.card_congr heq_set, card_lc_domRestrict_ne_zero Q₀, hr₀,
        show 2 * (ℓ₀ + 1) - 1 = 2 * ℓ₀ + 1 by omega]
    · suffices h0 : IsEmpty {lc : ((Fin m → F) →ₗ[F] F) × F //
          quadRank ((snocDecompEquiv F m).symm (Q₀, lc.1, lc.2)) = 2 * ℓ + 1} from
        Nat.card_eq_zero.mpr (Or.inl h0)
      refine ⟨fun ⟨⟨L, c⟩, h⟩ ↦ ?_⟩
      by_cases hnz : L.domRestrict Q₀.radical ≠ 0
      · exact h_succ ((hiff_nz L c hnz).mp h)
      · push Not at hnz
        rw [linearMap_eq_symm_zero_of_domRestrict_eq_zero hcompl hnz] at h
        exact h_eq ((hiff_z (L.domRestrict U₁) c).mp h).1
  have hf_even : ∀ (Q₀ : QuadraticForm F (Fin m → F)) (τ₀ : ℤ) (j₀ : ℕ),
      IsEvenSignedForm τ₀ j₀ Q₀ →
      f Q₀ = if j₀ = ℓ then Fintype.card F ^ (2 * ℓ) * (Fintype.card F - 1) else 0 := by
    intro Q₀ τ₀ j₀ hE₀
    obtain ⟨hj₀1, hτ₀, hr₀, _, _⟩ := (isEvenSignedForm_iff τ₀ j₀ Q₀).mp hE₀
    dsimp only [f]
    obtain ⟨U₁, hcompl, hrad₁, hdim₁, ⟨he₁⟩, hiso₁⟩ := exists_ortho_snoc_complement_iso Q₀
    have hdimW : Module.finrank F Q₀.radical + 2 * j₀ = m := by
      have hsum := finrank_radical_add_quadRank Q₀
      rw [Module.finrank_fin_fun, hr₀] at hsum; exact hsum
    have hdimU₁ : Module.finrank F U₁ = 2 * j₀ := hdim₁.trans hr₀
    obtain ⟨hz₁, hnz₁⟩ := fibers_restrict_of_isEvenSignedForm he₁ hdimW hE₀
    let vOf (L₁ : U₁ →ₗ[F] F) := Classical.choose (exists_ortho_shift_even hrad₁ hdimU₁ L₁)
    let snocZeroL (L₁ : U₁ →ₗ[F] F) := (linearMapSplitEquiv (F := F) hcompl).symm (0, L₁)
    have hiff_z : ∀ (L₁ : U₁ →ₗ[F] F) (c : F),
        (quadRank ((snocDecompEquiv F m).symm (Q₀, snocZeroL L₁, c)) = 2 * ℓ + 1 ↔
          j₀ = ℓ ∧ c - (Q₀.restrict U₁) (vOf L₁) ≠ 0) := by
      intro L₁ c
      have hL0 : (snocZeroL L₁).domRestrict Q₀.radical = 0 :=
        congrArg Prod.fst ((linearMapSplitEquiv (F := F) hcompl).right_inv (0, L₁))
      have hL1 : (snocZeroL L₁).domRestrict U₁ = L₁ :=
        congrArg Prod.snd ((linearMapSplitEquiv (F := F) hcompl).right_inv (0, L₁))
      obtain ⟨eQ⟩ := hiso₁ (snocZeroL L₁) c hL0
      rw [hL1] at eQ
      obtain ⟨eShift⟩ := Classical.choose_spec (exists_ortho_shift_even hrad₁ hdimU₁ L₁) c
      let eP := prodZeroLeftIso (K := F) (W := Q₀.radical)
        (U := ↥U₁ × F) (V := ↥U₁ × F) eShift
      have heQ' := eQ.trans eP
      rw [quadRank_eq_of_isometryEquiv heQ']
      by_cases hd : c - (Q₀.restrict U₁) (vOf L₁) = 0
      · rw [hd, zero_smul]
        have hrP := (isEvenSignedForm_prod_zero_right hj₀1 hτ₀
          (by have hs := finrank_radical_add_quadRank (Q₀.restrict U₁)
              rwa [hrad₁, finrank_bot, zero_add, hdimU₁] at hs) hz₁ hnz₁ hdimW).1
        rw [hrP]; exact ⟨fun h ↦ by omega, fun ⟨_, hc⟩ ↦ False.elim (hc rfl)⟩
      · obtain ⟨hrP, _⟩ := quadRank_odd_prod_sq hrad₁ hj₀1 hdimU₁ hz₁ hnz₁ hdimW hd
        rw [hrP]; exact ⟨fun h ↦ ⟨by omega, hd⟩, fun ⟨hj, _⟩ ↦ by omega⟩
    split_ifs with hje
    · subst hje
      have heq_set : {lc : ((Fin m → F) →ₗ[F] F) × F //
          quadRank ((snocDecompEquiv F m).symm (Q₀, lc.1, lc.2)) = 2 * j₀ + 1} ≃
          {lc : ((Fin m → F) →ₗ[F] F) × F //
            lc.1.domRestrict Q₀.radical = 0 ∧
              lc.2 - (Q₀.restrict U₁) (vOf (lc.1.domRestrict U₁)) ≠ 0} :=
        { toFun := fun ⟨⟨L, c⟩, h⟩ ↦ ⟨(L, c), by
            have hL0 : L.domRestrict Q₀.radical = 0 := by
              by_contra hnz
              have hr1 := (quadRank_snoc_of_domRestrict_ne_zero Q₀ hnz c).1
              dsimp only at h; rw [hr₀] at hr1; rw [hr1] at h; omega
            have h' := h
            nth_rw 1 [linearMap_eq_symm_zero_of_domRestrict_eq_zero hcompl hL0] at h'
            exact ⟨hL0, ((hiff_z (L.domRestrict U₁) c).mp h').2⟩⟩
          invFun := fun ⟨⟨L, c⟩, ⟨hL0, hd⟩⟩ ↦ ⟨(L, c), by
            rw [linearMap_eq_symm_zero_of_domRestrict_eq_zero hcompl hL0]
            exact (hiff_z (L.domRestrict U₁) c).mpr ⟨rfl, hd⟩⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      rw [Nat.card_congr heq_set, card_lc_domRestrict_zero_equiv hcompl
        (fun p ↦ p.2 - (Q₀.restrict U₁) (vOf p.1) ≠ 0)]
      have _ : Finite (U₁ →ₗ[F] F) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
      let e2 : {p : (U₁ →ₗ[F] F) × F // p.2 - (Q₀.restrict U₁) (vOf p.1) ≠ 0} ≃
          (U₁ →ₗ[F] F) × {d : F // d ≠ 0} :=
        { toFun := fun ⟨⟨L₁, c⟩, hc⟩ ↦ ⟨L₁, ⟨c - (Q₀.restrict U₁) (vOf L₁), hc⟩⟩
          invFun := fun ⟨L₁, ⟨d, hd⟩⟩ ↦ ⟨(L₁, d + (Q₀.restrict U₁) (vOf L₁)), by simpa using hd⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ Subtype.ext <| Prod.ext rfl (by dsimp only; ring)
          right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ Prod.ext rfl (Subtype.ext <| by dsimp only; ring) }
      rw [Nat.card_congr e2, Nat.card_prod, natCard_eq_card_pow_finrank F (U₁ →ₗ[F] F),
        Subspace.dual_finrank_eq, hdimU₁, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    · suffices h0 : IsEmpty {lc : ((Fin m → F) →ₗ[F] F) × F //
          quadRank ((snocDecompEquiv F m).symm (Q₀, lc.1, lc.2)) = 2 * ℓ + 1} from
        Nat.card_eq_zero.mpr (Or.inl h0)
      refine ⟨fun ⟨⟨L, c⟩, h⟩ ↦ ?_⟩
      by_cases hnz : L.domRestrict Q₀.radical ≠ 0
      · have hr1 := (quadRank_snoc_of_domRestrict_ne_zero Q₀ hnz c).1
        dsimp only at h; rw [hr₀] at hr1; rw [hr1] at h; omega
      · push Not at hnz
        rw [linearMap_eq_symm_zero_of_domRestrict_eq_zero hcompl hnz] at h
        exact hje ((hiff_z (L.domRestrict U₁) c).mp h).1
  change ((∑ Q₀ : QuadraticForm F (Fin m → F), f Q₀ : ℕ) : ℚ) = _
  by_cases hℓ0 : ℓ = 0
  · subst hℓ0
    have hterm : ∀ Q₀ : QuadraticForm F (Fin m → F),
        (f Q₀ : ℚ) = (if Q₀ = 0 then (Fintype.card F : ℚ) - 1 else 0) +
          (if quadRank Q₀ = 1 then (Fintype.card F : ℚ) else 0) := fun Q₀ ↦ by
      rcases quadraticForm_finiteField_trichotomy F m Q₀ with
        rfl | ⟨ℓ₀, _, hr₀, _⟩ | ⟨τ₀, j₀, _, hE₀⟩
      · rw [hf_zero, quadRank_zero]
        simp [Nat.cast_sub (by omega : 1 ≤ Fintype.card F)]
      · have hne0 : Q₀ ≠ 0 := fun h0 ↦ by rw [h0, quadRank_zero] at hr₀; omega
        rw [hf_odd Q₀ ℓ₀ hr₀, hr₀]
        by_cases h0 : ℓ₀ = 0
        · subst h0; simp [hne0]
        · simp [hne0, h0]
      · have hj₀ := isEvenSignedForm_pos hE₀
        have hr₀ := isEvenSignedForm_quadRank hE₀
        have hne0 : Q₀ ≠ 0 := fun h0 ↦ by rw [h0, quadRank_zero] at hr₀; omega
        rw [hf_even Q₀ τ₀ j₀ hE₀]
        simp [hne0, show quadRank Q₀ ≠ 1 by omega, show j₀ ≠ 0 by omega]
    push_cast; simp_rw [hterm, Finset.sum_add_distrib, sum_ite_eq_natCard_mul]
    have hc0 : Nat.card {Q₀ : QuadraticForm F (Fin m → F) // Q₀ = 0} = 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
      exact ⟨⟨0, rfl⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
    have hc1 := hIH.1 0
    rw [hc0, Nat.cast_one, one_mul, show 2 * 0 + 1 = 1 by omega] at *
    rw [hc1]
    exact quadFormOddRankRat_succ_zero (Fintype.card F : ℚ) m
  · have hℓ1 : 1 ≤ ℓ := by omega
    have hterm : ∀ Q₀ : QuadraticForm F (Fin m → F), (f Q₀ : ℚ) =
        (if quadRank Q₀ = 2 * (ℓ - 1) + 1 then
          (((Fintype.card F : ℚ) ^ m - (Fintype.card F : ℚ) ^ (2 * ℓ - 1)) *
            (Fintype.card F : ℚ)) else 0) +
        (if IsEvenSignedForm 1 ℓ Q₀ then
          (Fintype.card F : ℚ) ^ (2 * ℓ) * ((Fintype.card F : ℚ) - 1) else 0) +
        (if IsEvenSignedForm (-1) ℓ Q₀ then
          (Fintype.card F : ℚ) ^ (2 * ℓ) * ((Fintype.card F : ℚ) - 1) else 0) +
        (if quadRank Q₀ = 2 * ℓ + 1 then (Fintype.card F : ℚ) ^ (2 * ℓ + 1) else 0) := by
      intro Q₀
      rcases quadraticForm_finiteField_trichotomy F m Q₀ with
        rfl | ⟨ℓ₀, _, hr₀, _⟩ | ⟨τ₀, j₀, _, hE₀⟩
      · rw [hf_zero, quadRank_zero]
        simp [hℓ0, isEvenSignedForm_not_zero]
      · have hnotE : ∀ τ, ¬ IsEvenSignedForm τ ℓ Q₀ := fun τ h ↦ by
          have := isEvenSignedForm_quadRank h; omega
        rw [hf_odd Q₀ ℓ₀ hr₀, hr₀]
        by_cases h1 : ℓ₀ = ℓ
        · subst h1
          simp [hnotE 1, hnotE (-1), show ℓ₀ ≠ ℓ₀ - 1 by omega]
        · by_cases h2 : ℓ₀ + 1 = ℓ
          · have hpow_le : Fintype.card F ^ (2 * ℓ - 1) ≤ Fintype.card F ^ m := by
              have hle := quadRank_le_finrank Q₀; rw [Module.finrank_fin_fun, hr₀] at hle
              exact Nat.pow_le_pow_right (by omega) (by omega)
            have hne_prev : 2 * ℓ₀ + 1 = 2 * (ℓ - 1) + 1 := by omega
            have hne_cur : 2 * ℓ₀ + 1 ≠ 2 * ℓ + 1 := by omega
            rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left hne_prev, ite_eq_right (hnotE 1),
              ite_eq_right (hnotE (-1)), ite_eq_right hne_cur, Nat.cast_mul, Nat.cast_sub hpow_le]
            push_cast; ring
          · simp [h1, h2, hnotE 1, hnotE (-1), show ℓ₀ ≠ ℓ - 1 by omega]
      · have hr₀ := isEvenSignedForm_quadRank hE₀
        have hτ₀ := isEvenSignedForm_sgn hE₀
        rw [hf_even Q₀ τ₀ j₀ hE₀]
        by_cases hj : j₀ = ℓ
        · subst hj
          have hne1 : 2 * j₀ ≠ 2 * (j₀ - 1) + 1 := by omega
          rcases hτ₀ with rfl | rfl
          · have hnot : ¬ IsEvenSignedForm (-1) j₀ Q₀ := fun h ↦ by
              have := (isEvenSignedForm_eq_params hE₀ h).1; omega
            simp [hE₀, hnot, hr₀, hne1, Nat.cast_sub (by omega : 1 ≤ Fintype.card F)]
          · have hnot : ¬ IsEvenSignedForm 1 j₀ Q₀ := fun h ↦ by
              have := (isEvenSignedForm_eq_params hE₀ h).1; omega
            simp [hE₀, hnot, hr₀, hne1, Nat.cast_sub (by omega : 1 ≤ Fintype.card F)]
        · have hnot : ∀ τ, ¬ IsEvenSignedForm τ ℓ Q₀ := fun τ h ↦
            hj (isEvenSignedForm_eq_params hE₀ h).2
          have hne1 : quadRank Q₀ ≠ 2 * (ℓ - 1) + 1 := by omega
          have hne2 : quadRank Q₀ ≠ 2 * ℓ + 1 := by omega
          simp [hj, hnot 1, hnot (-1), hne1, hne2]
    push_cast; simp_rw [hterm, Finset.sum_add_distrib, sum_ite_eq_natCard_mul]
    rw [hIH.1 (ℓ - 1), hIH.1 ℓ, hIH.2 ℓ 1 (Or.inl rfl), hIH.2 ℓ (-1) (Or.inr rfl)]
    linear_combination quadFormOddRankRat_succ_pos hq m hℓ1

private lemma count_even_step {F : Type*} [Field F] [Fintype F] (m : ℕ)
    (hIH : CountsProp F m) {j : ℕ} (hj1 : 1 ≤ j) {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) :
    (Nat.card {Q : QuadraticForm F (Fin (m + 1) → F) // IsEvenSignedForm τ j Q} : ℚ) =
      quadFormOffMidpointRat (Fintype.card F : ℚ) (m + 1) j τ := by
  classical
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq : (2 : ℚ) ≤ (Fintype.card F : ℚ) := by exact_mod_cast hq2
  rw [card_snoc_filter_eq_sum (fun Q : QuadraticForm F (Fin (m + 1) → F) ↦ IsEvenSignedForm τ j Q)]
  let f (Q₀ : QuadraticForm F (Fin m → F)) : ℕ :=
    Nat.card {lc : ((Fin m → F) →ₗ[F] F) × F //
      IsEvenSignedForm τ j ((snocDecompEquiv F m).symm (Q₀, lc.1, lc.2))}
  have hf_zero : f 0 =
      if j = 1 ∧ τ = 1 then (Fintype.card F ^ m - 1) * Fintype.card F else 0 := by
    dsimp only [f]
    have _ : Finite ((Fin m → F) →ₗ[F] F) :=
      Finite.of_injective DFunLike.coe DFunLike.coe_injective
    split_ifs with hjτ
    · rcases hjτ with ⟨rfl, rfl⟩
      let e : {lc : ((Fin m → F) →ₗ[F] F) × F //
          IsEvenSignedForm 1 1 ((snocDecompEquiv F m).symm (0, lc.1, lc.2))} ≃
          {L : (Fin m → F) →ₗ[F] F // L ≠ 0} × F :=
        { toFun := fun ⟨⟨L, c⟩, h⟩ ↦ ⟨⟨L, fun h0 ↦ by
            subst h0; by_cases hc : c = 0
            · subst hc
              have h0' : (snocDecompEquiv F m).symm (0, 0, 0) = 0 := map_zero _
              have hr := isEvenSignedForm_quadRank h
              rw [h0', quadRank_zero] at hr; omega
            · have hr1 := (quadRank_snoc_zero_of_eq_zero (m := m) (Q₀ := 0) rfl hc).1
              have hr2 := isEvenSignedForm_quadRank h
              dsimp only at hr2; rw [hr1] at hr2; omega⟩, c⟩
          invFun := fun ⟨⟨L, hL⟩, c⟩ ↦ ⟨(L, c), isEvenSignedForm_snoc_of_zero rfl hL c⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      let _ : Fintype ((Fin m → F) →ₗ[F] F) := Fintype.ofFinite _
      rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_subtype,
        Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        ← Nat.card_eq_fintype_card, natCard_eq_card_pow_finrank F ((Fin m → F) →ₗ[F] F),
        Subspace.dual_finrank_eq, Module.finrank_fin_fun, Nat.card_eq_fintype_card]
    · suffices h0 : IsEmpty {lc : ((Fin m → F) →ₗ[F] F) × F //
          IsEvenSignedForm τ j ((snocDecompEquiv F m).symm (0, lc.1, lc.2))} from
        Nat.card_eq_zero.mpr (Or.inl h0)
      refine ⟨fun ⟨⟨L, c⟩, h⟩ ↦ ?_⟩
      by_cases hL : L = 0
      · subst hL; by_cases hc : c = 0
        · subst hc
          have h0' : (snocDecompEquiv F m).symm (0, 0, 0) = 0 := map_zero _
          have hr := isEvenSignedForm_quadRank h
          rw [h0', quadRank_zero] at hr; omega
        · have hr1 := (quadRank_snoc_zero_of_eq_zero (m := m) (Q₀ := 0) rfl hc).1
          have hr2 := isEvenSignedForm_quadRank h
          dsimp only at hr2; rw [hr1] at hr2; omega
      · obtain ⟨hτ', hj'⟩ := isEvenSignedForm_eq_params h (isEvenSignedForm_snoc_of_zero rfl hL c)
        exact hjτ ⟨hj', hτ'⟩
  have hf_odd : ∀ (Q₀ : QuadraticForm F (Fin m → F)) (ℓ₀ : ℕ), quadRank Q₀ = 2 * ℓ₀ + 1 →
      f Q₀ = if ℓ₀ + 1 = j then
        Fintype.card F ^ (2 * ℓ₀) * (Fintype.card F * (Fintype.card F - 1) / 2) else 0 := by
    intro Q₀ ℓ₀ hr₀
    have hz₀ := natCard_zero_eq_of_quadRank_odd hr₀
    dsimp only [f]
    obtain ⟨U₁, hcompl, hrad₁, hdim₁, _, hiso₁⟩ := exists_ortho_snoc_complement_iso Q₀
    have hdimU₁ : Module.finrank F U₁ = 2 * ℓ₀ + 1 := by omega
    obtain ⟨U₀, a, ha, hdimU₀, hradU₀, _, L₁_split, hshift⟩ :=
      exists_ortho_split_odd_hyperplane hrad₁ hdimU₁
    have hdimW : Module.finrank F Q₀.radical + (2 * ℓ₀ + 1) = m := by
      have hsum := finrank_radical_add_quadRank Q₀; rwa [Module.finrank_fin_fun, hr₀] at hsum
    have hfib_IH : ℓ₀ = 0 ∨ ∃ τ₀ : ℤ, (τ₀ = 1 ∨ τ₀ = -1) ∧
        (Nat.card {u : U₀ // (Q₀.restrict U₁).restrict U₀ u = 0} : ℤ) =
          (Fintype.card F : ℤ) ^ (2 * ℓ₀ - 1) +
            τ₀ * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (ℓ₀ - 1) ∧
        ∀ b : F, b ≠ 0 → (Nat.card {u : U₀ // (Q₀.restrict U₁).restrict U₀ u = b} : ℤ) =
          (Fintype.card F : ℤ) ^ (2 * ℓ₀ - 1) - τ₀ * (Fintype.card F : ℤ) ^ (ℓ₀ - 1) := by
      by_cases h0 : ℓ₀ = 0
      · exact Or.inl h0
      · exact Or.inr (fibers_nondegenerate_even hradU₀ (by omega) hdimU₀)
    have hτ₀_ex : ∃ τ₀ : ℤ, (τ₀ = 1 ∨ τ₀ = -1) ∧ (ℓ₀ = 0 → τ₀ = 1) ∧
        (ℓ₀ ≠ 0 →
          (Nat.card {u : U₀ // (Q₀.restrict U₁).restrict U₀ u = 0} : ℤ) =
            (Fintype.card F : ℤ) ^ (2 * ℓ₀ - 1) +
              τ₀ * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (ℓ₀ - 1) ∧
          ∀ b : F, b ≠ 0 → (Nat.card {u : U₀ // (Q₀.restrict U₁).restrict U₀ u = b} : ℤ) =
            (Fintype.card F : ℤ) ^ (2 * ℓ₀ - 1) - τ₀ * (Fintype.card F : ℤ) ^ (ℓ₀ - 1)) := by
      by_cases h0 : ℓ₀ = 0
      · exact ⟨1, Or.inl rfl, fun _ ↦ rfl, fun hne ↦ False.elim (hne h0)⟩
      · obtain ⟨τ₀, hτ₀, hz, hnz⟩ := fibers_nondegenerate_even hradU₀ (by omega) hdimU₀
        exact ⟨τ₀, hτ₀, fun h ↦ False.elim (h0 h), fun _ ↦ ⟨hz, hnz⟩⟩
    obtain ⟨τ₀, hτ₀_pm, hτ₀_zero, hfib_τ₀⟩ := hτ₀_ex
    let τ_req : ℤ := τ₀ * τ
    have hτ_req : τ_req = 1 ∨ τ_req = -1 := by
      rcases hτ₀_pm with rfl | rfl <;> rcases hτ with rfl | rfl <;> simp [τ_req]
    let snocZeroL (L₁ : U₁ →ₗ[F] F) := (linearMapSplitEquiv (F := F) hcompl).symm (0, L₁)
    have hiff_z : ∀ (L₁ : U₁ →ₗ[F] F) (c : F),
        (IsEvenSignedForm τ j ((snocDecompEquiv F m).symm (Q₀, snocZeroL L₁, c)) ↔
          ℓ₀ + 1 = j ∧
            let p₁ := L₁_split L₁; let v := Classical.choose (hshift p₁.1)
            IsEvenSignedForm τ_req 1 (binaryForm a p₁.2 (c - (Q₀.restrict U₁) v))) := by
      intro L₁ c
      have hL0 : (snocZeroL L₁).domRestrict Q₀.radical = 0 :=
        congrArg Prod.fst ((linearMapSplitEquiv (F := F) hcompl).right_inv (0, L₁))
      have hL1 : (snocZeroL L₁).domRestrict U₁ = L₁ :=
        congrArg Prod.snd ((linearMapSplitEquiv (F := F) hcompl).right_inv (0, L₁))
      obtain ⟨eQ⟩ := hiso₁ (snocZeroL L₁) c hL0
      rw [hL1] at eQ
      let p₁ := L₁_split L₁; let v := Classical.choose (hshift p₁.1)
      obtain ⟨eBin⟩ := Classical.choose_spec (hshift p₁.1) p₁.2 c
      rw [L₁_split.symm_apply_apply L₁] at eBin
      let eP := prodZeroLeftIso (K := F) (W := Q₀.radical)
        (U := ↥U₁ × F) (V := ↥U₀ × (Fin 2 → F)) eBin
      have heQ' := eQ.trans eP
      have hcomb := fibers_odd_prod_binary hradU₀ hdimU₀ hfib_IH hdimW
        (binaryForm a p₁.2 (c - (Q₀.restrict U₁) v))
      have h_branch : ∀ {sgn : ℤ}, (sgn = 1 ∨ sgn = -1) →
          IsEvenSignedForm sgn 1 (binaryForm a p₁.2 (c - (Q₀.restrict U₁) v)) →
          (IsEvenSignedForm τ j ((snocDecompEquiv F m).symm (Q₀, snocZeroL L₁, c)) ↔
            ℓ₀ + 1 = j ∧
              IsEvenSignedForm τ_req 1 (binaryForm a p₁.2 (c - (Q₀.restrict U₁) v))) := by
        intro sgn hsgn hbin
        obtain ⟨τ', hτ', hr', hz', hnz', hz0', hge1'⟩ := hcomb.2 sgn hbin
        have hE_out : IsEvenSignedForm τ' (ℓ₀ + 1)
            ((snocDecompEquiv F m).symm (Q₀, snocZeroL L₁, c)) :=
          isEvenSignedForm_of_isometryEquiv heQ' (by omega) hτ' hr'
            (by rw [show m + 1 - 1 = m by omega, show m + 1 - (ℓ₀ + 1) - 1 = m - ℓ₀ - 1 by omega]
                exact hz')
            (fun b hb ↦ by
              rw [show m + 1 - 1 = m by omega, show m + 1 - (ℓ₀ + 1) - 1 = m - ℓ₀ - 1 by omega]
              exact hnz' b hb)
        have hτ'_eq : τ' = τ_req * τ * sgn := by
          dsimp only [τ_req]
          by_cases h0 : ℓ₀ = 0
          · rw [hz0' h0, hτ₀_zero h0]
            rcases hτ with rfl | rfl <;> simp
          · obtain ⟨hzU₀, _⟩ := hfib_τ₀ h0
            rw [hge1' τ₀ hzU₀ (Nat.pos_of_ne_zero h0) hτ₀_pm]
            rcases hτ₀_pm with rfl | rfl <;> rcases hτ with rfl | rfl <;> simp
        refine ⟨fun h ↦ ?_, fun ⟨hj', hE1⟩ ↦ ?_⟩
        · obtain ⟨rfl, rfl⟩ := isEvenSignedForm_eq_params h hE_out
          have h1req : τ_req = sgn := by
            rcases hτ with rfl | rfl <;> rcases hτ_req with hreq | hreq <;>
              rcases hsgn with rfl | rfl <;> rw [hreq] at hτ'_eq <;> omega
          exact ⟨rfl, h1req ▸ hbin⟩
        · have h1req : sgn = τ_req := (isEvenSignedForm_eq_params hbin hE1).1
          have hτ'' : τ' = τ := by
            rw [hτ'_eq, ← h1req]; rcases hsgn with rfl | rfl <;>
              rcases hτ with rfl | rfl <;> simp
          subst hj'; rwa [← hτ'']
      rcases binaryForm_trichotomy ha p₁.2 (c - (Q₀.restrict U₁) v) with
        hdeg | hsplit | hanis
      · have hr1 := (quadRank_eq_of_isometryEquiv heQ').trans (hcomb.1 hdeg).1
        refine ⟨fun h ↦ by have := isEvenSignedForm_quadRank h; omega, fun ⟨_, hE⟩ ↦ ?_⟩
        have hr_bin := isEvenSignedForm_quadRank hE
        dsimp only [p₁, v] at hdeg
        rw [hr_bin] at hdeg; omega
      · exact h_branch (Or.inl rfl) hsplit
      · exact h_branch (Or.inr rfl) hanis
    split_ifs with hℓj
    · subst hℓj
      have hsub : {lc : ((Fin m → F) →ₗ[F] F) × F //
          IsEvenSignedForm τ (ℓ₀ + 1) ((snocDecompEquiv F m).symm (Q₀, lc.1, lc.2))} ≃
          {p : (U₁ →ₗ[F] F) × F //
            let p₁ := L₁_split p.1; let v := Classical.choose (hshift p₁.1)
            IsEvenSignedForm τ_req 1 (binaryForm a p₁.2 (p.2 - (Q₀.restrict U₁) v))} :=
        { toFun := fun ⟨⟨L, c⟩, h⟩ ↦ ⟨(L.domRestrict U₁, c), by
            have hL0 : L.domRestrict Q₀.radical = 0 := by
              by_contra hnz
              have hr1 := (quadRank_snoc_odd_of_domRestrict_ne_zero hr₀ hz₀ hnz c).1
              have hr2 := isEvenSignedForm_quadRank h
              dsimp only at hr2; rw [hr1] at hr2; omega
            have h' := h
            nth_rw 1 [linearMap_eq_symm_zero_of_domRestrict_eq_zero hcompl hL0] at h'
            exact ((hiff_z (L.domRestrict U₁) c).mp h').2⟩
          invFun := fun ⟨⟨L₁, c⟩, hp⟩ ↦ ⟨(snocZeroL L₁, c), (hiff_z L₁ c).mpr ⟨rfl, hp⟩⟩
          left_inv := fun ⟨⟨L, c⟩, h⟩ ↦ Subtype.ext <| Prod.ext (by
            have hL0 : L.domRestrict Q₀.radical = 0 := by
              by_contra hnz
              have hr1 := (quadRank_snoc_odd_of_domRestrict_ne_zero hr₀ hz₀ hnz c).1
              have hr2 := isEvenSignedForm_quadRank h
              dsimp only at hr2; rw [hr1] at hr2; omega
            exact (linearMap_eq_symm_zero_of_domRestrict_eq_zero hcompl hL0).symm) rfl
          right_inv := fun ⟨⟨L₁, c⟩, _⟩ ↦ Subtype.ext <| Prod.ext
            (congrArg Prod.snd ((linearMapSplitEquiv (F := F) hcompl).right_inv (0, L₁))) rfl }
      rw [Nat.card_congr hsub, card_odd_binary_fiber hdimU₀ (Q₀.restrict U₁) L₁_split
        (fun L₀ ↦ (Classical.choose (hshift L₀)).1) (IsEvenSignedForm τ_req 1)]
      rcases hτ_req with hreq | hreq
      · rw [hreq, (card_binaryForm_classes ha).2.1]
      · rw [hreq, (card_binaryForm_classes ha).2.2]
    · suffices h0 : IsEmpty {lc : ((Fin m → F) →ₗ[F] F) × F //
          IsEvenSignedForm τ j ((snocDecompEquiv F m).symm (Q₀, lc.1, lc.2))} from
        Nat.card_eq_zero.mpr (Or.inl h0)
      refine ⟨fun ⟨⟨L, c⟩, h⟩ ↦ ?_⟩
      by_cases hnz : L.domRestrict Q₀.radical ≠ 0
      · have hr1 := (quadRank_snoc_odd_of_domRestrict_ne_zero hr₀ hz₀ hnz c).1
        have hr2 := isEvenSignedForm_quadRank h
        dsimp only at hr2; rw [hr1] at hr2; omega
      · push Not at hnz
        rw [linearMap_eq_symm_zero_of_domRestrict_eq_zero hcompl hnz] at h
        exact hℓj ((hiff_z (L.domRestrict U₁) c).mp h).1
  have hf_even : ∀ (Q₀ : QuadraticForm F (Fin m → F)) (τ₀ : ℤ) (j₀ : ℕ),
      IsEvenSignedForm τ₀ j₀ Q₀ →
      f Q₀ = if τ₀ = τ then
        if j₀ = j then Fintype.card F ^ (2 * j)
        else if j₀ + 1 = j then
          (Fintype.card F ^ m - Fintype.card F ^ (2 * j - 2)) * Fintype.card F
        else 0 else 0 := by
    intro Q₀ τ₀ j₀ hE₀
    obtain ⟨hj₀1, hτ₀, hr₀, _, _⟩ := (isEvenSignedForm_iff τ₀ j₀ Q₀).mp hE₀
    dsimp only [f]
    obtain ⟨U₁, hcompl, hrad₁, hdim₁, ⟨he₁⟩, hiso₁⟩ := exists_ortho_snoc_complement_iso Q₀
    have hdimW : Module.finrank F Q₀.radical + 2 * j₀ = m := by
      have hsum := finrank_radical_add_quadRank Q₀
      rw [Module.finrank_fin_fun, hr₀] at hsum; exact hsum
    have hdimU₁ : Module.finrank F U₁ = 2 * j₀ := hdim₁.trans hr₀
    obtain ⟨hz₁, hnz₁⟩ := fibers_restrict_of_isEvenSignedForm he₁ hdimW hE₀
    let vOf (L₁ : U₁ →ₗ[F] F) := Classical.choose (exists_ortho_shift_even hrad₁ hdimU₁ L₁)
    let snocZeroL (L₁ : U₁ →ₗ[F] F) := (linearMapSplitEquiv (F := F) hcompl).symm (0, L₁)
    have hiff_nz : ∀ L c, L.domRestrict Q₀.radical ≠ 0 →
        (IsEvenSignedForm τ j ((snocDecompEquiv F m).symm (Q₀, L, c)) ↔
          τ₀ = τ ∧ j₀ + 1 = j) := fun L c hL ↦ by
      have hE' := isEvenSignedForm_snoc_of_domRestrict_ne_zero hE₀ hL c
      refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by subst h1 h2; exact hE'⟩
      obtain ⟨rfl, rfl⟩ := isEvenSignedForm_eq_params hE' h
      exact ⟨rfl, rfl⟩
    have hiff_z : ∀ (L₁ : U₁ →ₗ[F] F) (c : F),
        (IsEvenSignedForm τ j ((snocDecompEquiv F m).symm (Q₀, snocZeroL L₁, c)) ↔
          τ₀ = τ ∧ j₀ = j ∧ c - (Q₀.restrict U₁) (vOf L₁) = 0) := fun L₁ c ↦ by
      have hL0 : (snocZeroL L₁).domRestrict Q₀.radical = 0 :=
        congrArg Prod.fst ((linearMapSplitEquiv (F := F) hcompl).right_inv (0, L₁))
      have hL1 : (snocZeroL L₁).domRestrict U₁ = L₁ :=
        congrArg Prod.snd ((linearMapSplitEquiv (F := F) hcompl).right_inv (0, L₁))
      obtain ⟨eQ⟩ := hiso₁ (snocZeroL L₁) c hL0
      rw [hL1] at eQ
      obtain ⟨eShift⟩ := Classical.choose_spec (exists_ortho_shift_even hrad₁ hdimU₁ L₁) c
      let eP := prodZeroLeftIso (K := F) (W := Q₀.radical)
        (U := ↥U₁ × F) (V := ↥U₁ × F) eShift
      have heQ' := eQ.trans eP
      by_cases hd : c - (Q₀.restrict U₁) (vOf L₁) = 0
      · rw [hd, zero_smul] at heQ'
        obtain ⟨hrP, hzP, hnzP⟩ := isEvenSignedForm_prod_zero_right hj₀1 hτ₀
          (by have hs := finrank_radical_add_quadRank (Q₀.restrict U₁)
              rwa [hrad₁, finrank_bot, zero_add, hdimU₁] at hs) hz₁ hnz₁ hdimW
        have hE' := isEvenSignedForm_of_isometryEquiv heQ' hj₀1 hτ₀ hrP
          (by rw [show m + 1 - 1 = m by omega, show m + 1 - j₀ - 1 = m - j₀ by omega]; exact hzP)
          (fun b hb ↦ by
            rw [show m + 1 - 1 = m by omega, show m + 1 - j₀ - 1 = m - j₀ by omega]
            exact hnzP b hb)
        refine ⟨fun h ↦ ?_, fun ⟨h1, h2, _⟩ ↦ by subst h1 h2; exact hE'⟩
        obtain ⟨rfl, rfl⟩ := isEvenSignedForm_eq_params hE' h
        exact ⟨rfl, rfl, hd⟩
      · obtain ⟨hrP, _⟩ := quadRank_odd_prod_sq hrad₁ hj₀1 hdimU₁ hz₁ hnz₁ hdimW hd
        have hrQ := (quadRank_eq_of_isometryEquiv heQ').trans hrP
        exact ⟨fun h ↦ by have := isEvenSignedForm_quadRank h; omega,
          fun ⟨_, _, hd0⟩ ↦ False.elim (hd hd0)⟩
    split_ifs with hτeq hjeq hjsucc
    · subst hτeq hjeq
      have hsub : {lc : ((Fin m → F) →ₗ[F] F) × F //
          IsEvenSignedForm τ₀ j₀ ((snocDecompEquiv F m).symm (Q₀, lc.1, lc.2))} ≃
          {lc : ((Fin m → F) →ₗ[F] F) × F //
            lc.1.domRestrict Q₀.radical = 0 ∧
              lc.2 - (Q₀.restrict U₁) (vOf (lc.1.domRestrict U₁)) = 0} :=
        { toFun := fun ⟨⟨L, c⟩, h⟩ ↦ ⟨(L, c), by
            have hL0 : L.domRestrict Q₀.radical = 0 := by
              by_contra hnz; have := (hiff_nz L c hnz).mp h; omega
            have h' := h
            nth_rw 1 [linearMap_eq_symm_zero_of_domRestrict_eq_zero hcompl hL0] at h'
            exact ⟨hL0, ((hiff_z (L.domRestrict U₁) c).mp h').2.2⟩⟩
          invFun := fun ⟨⟨L, c⟩, ⟨hL0, hd⟩⟩ ↦ ⟨(L, c), by
            rw [linearMap_eq_symm_zero_of_domRestrict_eq_zero hcompl hL0]
            exact (hiff_z (L.domRestrict U₁) c).mpr ⟨rfl, rfl, hd⟩⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      rw [Nat.card_congr hsub, card_lc_domRestrict_zero_equiv hcompl
        (fun p ↦ p.2 - (Q₀.restrict U₁) (vOf p.1) = 0)]
      have _ : Finite (U₁ →ₗ[F] F) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
      let e2 : {p : (U₁ →ₗ[F] F) × F // p.2 - (Q₀.restrict U₁) (vOf p.1) = 0} ≃ (U₁ →ₗ[F] F) :=
        { toFun := fun ⟨p, _⟩ ↦ p.1
          invFun := fun L₁ ↦ ⟨(L₁, (Q₀.restrict U₁) (vOf L₁)), sub_self _⟩
          left_inv := fun ⟨⟨L₁, c⟩, hc⟩ ↦ Subtype.ext <| Prod.ext rfl (sub_eq_zero.mp hc).symm
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr e2, natCard_eq_card_pow_finrank F (U₁ →ₗ[F] F), Subspace.dual_finrank_eq,
        hdimU₁]
    · subst hτeq hjsucc
      have heq_set : {lc : ((Fin m → F) →ₗ[F] F) × F //
          IsEvenSignedForm τ₀ (j₀ + 1) ((snocDecompEquiv F m).symm (Q₀, lc.1, lc.2))} ≃
          {lc : ((Fin m → F) →ₗ[F] F) × F // lc.1.domRestrict Q₀.radical ≠ 0} :=
        { toFun := fun ⟨⟨L, c⟩, h⟩ ↦ ⟨(L, c), fun h0 ↦ by
            rw [linearMap_eq_symm_zero_of_domRestrict_eq_zero hcompl h0] at h
            have := ((hiff_z (L.domRestrict U₁) c).mp h).2.1; omega⟩
          invFun := fun ⟨⟨L, c⟩, hnz⟩ ↦ ⟨(L, c), (hiff_nz L c hnz).mpr ⟨rfl, rfl⟩⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
          right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
      rw [Nat.card_congr heq_set, card_lc_domRestrict_ne_zero Q₀, hr₀,
        show 2 * (j₀ + 1) - 2 = 2 * j₀ by omega]
    · suffices h0 : IsEmpty {lc : ((Fin m → F) →ₗ[F] F) × F //
          IsEvenSignedForm τ j ((snocDecompEquiv F m).symm (Q₀, lc.1, lc.2))} from
        Nat.card_eq_zero.mpr (Or.inl h0)
      refine ⟨fun ⟨⟨L, c⟩, h⟩ ↦ ?_⟩
      by_cases hnz : L.domRestrict Q₀.radical ≠ 0
      · exact hjsucc ((hiff_nz L c hnz).mp h).2
      · push Not at hnz
        rw [linearMap_eq_symm_zero_of_domRestrict_eq_zero hcompl hnz] at h
        exact hjeq ((hiff_z (L.domRestrict U₁) c).mp h).2.1
    · suffices h0 : IsEmpty {lc : ((Fin m → F) →ₗ[F] F) × F //
          IsEvenSignedForm τ j ((snocDecompEquiv F m).symm (Q₀, lc.1, lc.2))} from
        Nat.card_eq_zero.mpr (Or.inl h0)
      refine ⟨fun ⟨⟨L, c⟩, h⟩ ↦ ?_⟩
      by_cases hnz : L.domRestrict Q₀.radical ≠ 0
      · exact hτeq ((hiff_nz L c hnz).mp h).1
      · push Not at hnz
        rw [linearMap_eq_symm_zero_of_domRestrict_eq_zero hcompl hnz] at h
        exact hτeq ((hiff_z (L.domRestrict U₁) c).mp h).1
  change ((∑ Q₀ : QuadraticForm F (Fin m → F), f Q₀ : ℕ) : ℚ) = _
  by_cases hj_one : j = 1
  · subst hj_one
    have hterm : ∀ Q₀ : QuadraticForm F (Fin m → F), (f Q₀ : ℚ) =
        (if Q₀ = 0 then (if τ = 1 then ((Fintype.card F : ℚ) ^ m - 1) * (Fintype.card F : ℚ)
          else 0) else 0) +
        (if IsEvenSignedForm τ 1 Q₀ then (Fintype.card F : ℚ) ^ 2 else 0) +
        (if quadRank Q₀ = 1 then
          (Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1) / 2 else 0) := by
      intro Q₀
      rcases quadraticForm_finiteField_trichotomy F m Q₀ with
        rfl | ⟨ℓ₀, _, hr₀, _⟩ | ⟨τ₀, j₀, _, hE₀⟩
      · rw [hf_zero, quadRank_zero]
        have h1pow : 1 ≤ Fintype.card F ^ m := Nat.one_le_pow m _ (by omega)
        rcases hτ with rfl | rfl
        · simp [isEvenSignedForm_not_zero, Nat.cast_sub h1pow]
        · simp [isEvenSignedForm_not_zero, show (-1 : ℤ) ≠ 1 by omega]
      · have hne0 : Q₀ ≠ 0 := fun h0 ↦ by rw [h0, quadRank_zero] at hr₀; omega
        have hnotE : ¬ IsEvenSignedForm τ 1 Q₀ := fun h ↦ by
          have := isEvenSignedForm_quadRank h; omega
        rw [hf_odd Q₀ ℓ₀ hr₀, hr₀]
        by_cases h0 : ℓ₀ = 0
        · subst h0
          simp [hne0, hnotE, nat_cast_mul_pred_div_two (Fintype.card F) (by omega)]
        · simp [hne0, hnotE, h0]
      · have hj₀ := isEvenSignedForm_pos hE₀
        have hr₀ := isEvenSignedForm_quadRank hE₀
        have hne0 : Q₀ ≠ 0 := fun h0 ↦ by rw [h0, quadRank_zero] at hr₀; omega
        have hne1 : quadRank Q₀ ≠ 1 := by omega
        rw [hf_even Q₀ τ₀ j₀ hE₀]
        by_cases h1 : τ₀ = τ ∧ j₀ = 1
        · rcases h1 with ⟨rfl, rfl⟩; simp [hne0, hE₀, hne1]
        · have hnotE : ¬ IsEvenSignedForm τ 1 Q₀ := fun h ↦ by
            obtain ⟨rfl, rfl⟩ := isEvenSignedForm_eq_params hE₀ h; exact h1 ⟨rfl, rfl⟩
          by_cases hτ0 : τ₀ = τ
          · simp [hne0, hnotE, hτ0, hne1, show j₀ ≠ 1 from fun h ↦ h1 ⟨hτ0, h⟩,
              show j₀ ≠ 0 by omega]
          · simp [hne0, hnotE, hτ0, hne1]
    push_cast; simp_rw [hterm, Finset.sum_add_distrib, sum_ite_eq_natCard_mul]
    have hc0 : Nat.card {Q₀ : QuadraticForm F (Fin m → F) // Q₀ = 0} = 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
      exact ⟨⟨0, rfl⟩, fun ⟨_, h⟩ ↦ Subtype.ext h⟩
    have hc1 := hIH.1 0
    have hc2 := hIH.2 1 τ hτ
    rw [show 2 * 0 + 1 = 1 by omega] at hc1
    rw [hc0, Nat.cast_one, one_mul, hc1, hc2]
    exact quadFormOffMidpointRat_succ_one hq m hτ
  · have hj2 : 2 ≤ j := by omega
    have hterm : ∀ Q₀ : QuadraticForm F (Fin m → F), (f Q₀ : ℚ) =
        (if IsEvenSignedForm τ (j - 1) Q₀ then
          ((Fintype.card F : ℚ) ^ m - (Fintype.card F : ℚ) ^ (2 * j - 2)) *
            (Fintype.card F : ℚ) else 0) +
        (if IsEvenSignedForm τ j Q₀ then (Fintype.card F : ℚ) ^ (2 * j) else 0) +
        (if quadRank Q₀ = 2 * (j - 1) + 1 then
          (Fintype.card F : ℚ) ^ (2 * j - 2) *
            ((Fintype.card F : ℚ) * ((Fintype.card F : ℚ) - 1) / 2) else 0) := by
      intro Q₀
      rcases quadraticForm_finiteField_trichotomy F m Q₀ with
        rfl | ⟨ℓ₀, _, hr₀, _⟩ | ⟨τ₀, j₀, _, hE₀⟩
      · rw [hf_zero, quadRank_zero]
        simp [show j ≠ 1 by omega, isEvenSignedForm_not_zero]
      · have hnotE : ∀ k, ¬ IsEvenSignedForm τ k Q₀ := fun k h ↦ by
          have := isEvenSignedForm_quadRank h; omega
        rw [hf_odd Q₀ ℓ₀ hr₀]
        by_cases h1 : ℓ₀ + 1 = j
        · have h1q : quadRank Q₀ = 2 * (j - 1) + 1 := by omega
          have h1'' : 2 * ℓ₀ = 2 * j - 2 := by omega
          simp [h1, h1q, h1'', hnotE, nat_cast_mul_pred_div_two (Fintype.card F) (by omega)]
        · have hneq : quadRank Q₀ ≠ 2 * (j - 1) + 1 := by omega
          simp [h1, hneq, hnotE]
      · have hr₀ := isEvenSignedForm_quadRank hE₀
        have hne_odd : quadRank Q₀ ≠ 2 * (j - 1) + 1 := by omega
        rw [hf_even Q₀ τ₀ j₀ hE₀]
        by_cases hτ0 : τ₀ = τ
        · subst hτ0
          by_cases hj_eq : j₀ = j
          · subst hj_eq
            have hnot : ¬ IsEvenSignedForm τ₀ (j₀ - 1) Q₀ := fun h ↦ by
              have := (isEvenSignedForm_eq_params hE₀ h).2; omega
            simp [hne_odd, hE₀, hnot]
          · by_cases hj_succ : j₀ + 1 = j
            · have hnot : ¬ IsEvenSignedForm τ₀ j Q₀ := fun h ↦
                hj_eq (isEvenSignedForm_eq_params hE₀ h).2
              have hsub1 : j₀ = j - 1 := by omega
              subst hsub1
              have hpow_le : Fintype.card F ^ (2 * j - 2) ≤ Fintype.card F ^ m := by
                have hle := quadRank_le_finrank Q₀
                rw [Module.finrank_fin_fun, hr₀] at hle
                exact Nat.pow_le_pow_right (by omega) (by omega)
              simp [hne_odd, hj_eq, hj_succ, hE₀, hnot, Nat.cast_sub hpow_le]
            · have hnot1 : ¬ IsEvenSignedForm τ₀ (j - 1) Q₀ := fun h ↦ by
                have := (isEvenSignedForm_eq_params hE₀ h).2; omega
              have hnot2 : ¬ IsEvenSignedForm τ₀ j Q₀ := fun h ↦
                hj_eq (isEvenSignedForm_eq_params hE₀ h).2
              simp [hne_odd, hj_eq, hj_succ, hnot1, hnot2]
        · have hnot1 : ¬ IsEvenSignedForm τ (j - 1) Q₀ := fun h ↦
            hτ0 (isEvenSignedForm_eq_params hE₀ h).1
          have hnot2 : ¬ IsEvenSignedForm τ j Q₀ := fun h ↦
            hτ0 (isEvenSignedForm_eq_params hE₀ h).1
          simp [hne_odd, hτ0, hnot1, hnot2]
    push_cast; simp_rw [hterm, Finset.sum_add_distrib, sum_ite_eq_natCard_mul]
    rw [hIH.2 (j - 1) τ hτ, hIH.2 j τ hτ, hIH.1 (j - 1)]
    exact quadFormOffMidpointRat_succ_ge_two hq m hj2 τ

private lemma counts_all (F : Type*) [Field F] [Fintype F] (m : ℕ) : CountsProp F m := by
  induction m with
  | zero =>
    refine ⟨fun ℓ ↦ ?_, fun j τ _ ↦ ?_⟩
    · have h0 : IsEmpty {Q : QuadraticForm F (Fin 0 → F) // quadRank Q = 2 * ℓ + 1} :=
        ⟨fun ⟨Q, h⟩ ↦ by
          have : Q = 0 := by ext x; rw [Subsingleton.elim x 0, QuadraticMap.map_zero, zero_apply]
          rw [this, quadRank_zero] at h; omega⟩
      rw [Nat.card_eq_zero.mpr (Or.inl h0), Nat.cast_zero, quadFormOddRankRat_of_lt (by omega)]
    · have h0 : IsEmpty {Q : QuadraticForm F (Fin 0 → F) // IsEvenSignedForm τ j Q} :=
        ⟨fun ⟨Q, h⟩ ↦ by
          have : Q = 0 := by ext x; rw [Subsingleton.elim x 0, QuadraticMap.map_zero, zero_apply]
          exact isEvenSignedForm_not_zero (this ▸ h)⟩
      rw [Nat.card_eq_zero.mpr (Or.inl h0), Nat.cast_zero]
      rcases Nat.eq_zero_or_pos j with rfl | hj1
      · rw [quadFormOffMidpointRat_zero_j]
      · rw [quadFormOffMidpointRat_of_lt τ (by omega)]
  | succ m ih =>
    refine ⟨count_odd_step m ih, fun j τ hτ ↦ ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · have h0 : IsEmpty {Q : QuadraticForm F (Fin (m + 1) → F) // IsEvenSignedForm τ 0 Q} :=
        ⟨fun ⟨_, h⟩ ↦ by have := isEvenSignedForm_pos h; omega⟩
      rw [Nat.card_eq_zero.mpr (Or.inl h0), Nat.cast_zero, quadFormOffMidpointRat_zero_j]
    · exact count_even_step m ih hj1 hτ

/-- Exact number of quadratic forms `Q : QuadraticForm F (Fin m → F)` over a finite field `F` of
odd radical corank `quadRank Q = 2 * ℓ + 1`. -/
theorem card_quadraticForm_quadRank_odd_eq (F : Type*) [Field F] [Fintype F] (m ℓ : ℕ) :
    Nat.card {Q : QuadraticForm F (Fin m → F) // quadRank Q = 2 * ℓ + 1} =
      quadFormOddRankCount (Fintype.card F) m ℓ :=
  nat_eq_quadFormOddRankCount_of_rat Fintype.one_lt_card ((counts_all F m).1 ℓ)

/-- Exact number of signed even-corank quadratic forms `IsEvenSignedForm τ j Q` on `Fin m → F` for
`τ ∈ {1, -1}`. -/
theorem card_quadraticForm_isEvenSignedForm_eq (F : Type*) [Field F] [Fintype F]
    (m j : ℕ) {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) :
    Nat.card {Q : QuadraticForm F (Fin m → F) // IsEvenSignedForm τ j Q} =
      quadFormOffMidpointCount (Fintype.card F) m j τ :=
  nat_eq_quadFormOffMidpointCount_of_rat Fintype.one_lt_card hτ ((counts_all F m).2 j τ hτ)

end QuadraticForm
