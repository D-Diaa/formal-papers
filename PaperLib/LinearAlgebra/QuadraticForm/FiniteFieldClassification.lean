module

public import PaperLib.LinearAlgebra.QuadraticForm.HyperplaneReduction

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Classification of Quadratic Forms over Finite Fields

Characteristic-free classification of quadratic forms `Q : QuadraticForm F (Fin m → F)` over any
finite field `F` (`q = Fintype.card F`) into three mutually exclusive types: zero, odd radical
corank `2 * ℓ + 1` with midpoint zero-locus count `q ^ (m - 1)`, or signed even-corank
`IsEvenSignedForm τ j Q` with unique parameters `τ ∈ {1, -1}` and `j ≥ 1`.

## Main declarations

- `QuadraticForm.isEvenSignedForm_eq_params`: uniqueness of the sign `τ` and half-corank `j`
  for `IsEvenSignedForm τ j Q`.
- `QuadraticForm.quadraticForm_finiteField_trichotomy`: strong-induction classification of all
  quadratic forms `Q : QuadraticForm F (Fin m → F)` into zero, odd-corank midpoint, or signed
  even-corank classes.
- `QuadraticForm.natCard_zero_eq_of_quadRank_odd`: any odd-corank quadratic form on `Fin m → F`
  has exactly `q ^ (m - 1)` zeros.
- `QuadraticForm.fibers_nondegenerate_even`: uniform signed even-corank fiber counts on any
  nondegenerate even-dimensional quadratic space `(U₀, Q₀')` with `1 ≤ ℓ`.
-/

public section

namespace QuadraticForm

private lemma isEvenSignedForm_quadRank {F : Type*} [Field F] [Fintype F] {m j : ℕ} {τ : ℤ}
    {Q : QuadraticForm F (Fin m → F)} (h : IsEvenSignedForm τ j Q) : quadRank Q = 2 * j :=
  ((isEvenSignedForm_iff τ j Q).mp h).2.2.1

private def prodZeroLeftIso {K W U V : Type*} [CommRing K]
    [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    {A : QuadraticForm K U} {B : QuadraticForm K V} (e : A.IsometryEquiv B) :
    ((0 : QuadraticForm K W).prod A).IsometryEquiv ((0 : QuadraticForm K W).prod B) where
  toLinearEquiv := LinearEquiv.prodCongr (LinearEquiv.refl K W) e.toLinearEquiv
  map_app' := fun ⟨_, u⟩ ↦ by simp [QuadraticMap.prod_apply, e.map_app]

/-- The parameters `(τ, j)` of `IsEvenSignedForm τ j Q` are uniquely determined by `Q`. -/
theorem isEvenSignedForm_eq_params {F : Type*} [Field F] [Fintype F] {m j₁ j₂ : ℕ}
    {τ₁ τ₂ : ℤ} {Q : QuadraticForm F (Fin m → F)}
    (h1 : IsEvenSignedForm τ₁ j₁ Q) (h2 : IsEvenSignedForm τ₂ j₂ Q) :
    τ₁ = τ₂ ∧ j₁ = j₂ := by
  obtain ⟨_, _, hr1, hz1, _⟩ := (isEvenSignedForm_iff τ₁ j₁ Q).mp h1
  obtain ⟨_, _, hr2, hz2, _⟩ := (isEvenSignedForm_iff τ₂ j₂ Q).mp h2
  have hj : j₁ = j₂ := by omega
  subst hj
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have heq : (τ₁ - τ₂) * (((Fintype.card F : ℤ) - 1) *
      (Fintype.card F : ℤ) ^ (m - j₁ - 1)) = 0 := by
    rw [hz1] at hz2; linear_combination hz2
  have hpos : ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (m - j₁ - 1) ≠ 0 :=
    ne_of_gt (mul_pos (by omega) (pow_pos (by omega) _))
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right hpos), rfl⟩

private lemma odd_core_evenSigned_fibers {F U₀ : Type*} [Field F] [Fintype F]
    [AddCommGroup U₀] [Module F U₀] [FiniteDimensional F U₀]
    {Q₀' : QuadraticForm F U₀} (hQ₀' : Q₀'.radical = ⊥) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hdimU₀ : Module.finrank F U₀ = 2 * ℓ)
    (hclass : ∀ Q : QuadraticForm F (Fin (2 * ℓ) → F), (Q = 0) ∨
      (∃ ℓ', 2 * ℓ' + 1 ≤ 2 * ℓ ∧ quadRank Q = 2 * ℓ' + 1 ∧
        Nat.card {x // Q x = 0} = Fintype.card F ^ (2 * ℓ - 1)) ∨
      (∃ τ j, 2 * j ≤ 2 * ℓ ∧ IsEvenSignedForm τ j Q)) :
    ∃ τ₀ : ℤ, (τ₀ = 1 ∨ τ₀ = -1) ∧
      (Nat.card {u : U₀ // Q₀' u = 0} : ℤ) = (Fintype.card F : ℤ) ^ (2 * ℓ - 1) +
        τ₀ * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (ℓ - 1) ∧
      ∀ b : F, b ≠ 0 → (Nat.card {u : U₀ // Q₀' u = b} : ℤ) =
        (Fintype.card F : ℤ) ^ (2 * ℓ - 1) - τ₀ * (Fintype.card F : ℤ) ^ (ℓ - 1) := by
  let b₀ := Module.finBasisOfFinrankEq F U₀ hdimU₀
  let φ₀ : (Fin (2 * ℓ) → F) ≃ₗ[F] U₀ := b₀.equivFun.symm
  let Q_std : QuadraticForm F (Fin (2 * ℓ) → F) := Q₀'.comp φ₀.toLinearMap
  let e₀ : Q_std.IsometryEquiv Q₀' := { toLinearEquiv := φ₀, map_app' := fun _ ↦ rfl }
  have hrank : quadRank Q_std = 2 * ℓ := by
    have hsum := finrank_radical_add_quadRank Q₀'
    rw [hQ₀', finrank_bot, zero_add, hdimU₀] at hsum
    exact (quadRank_eq_of_isometryEquiv e₀).trans hsum
  rcases hclass Q_std with h0 | ⟨ℓ', _, hodd, _⟩ | ⟨τ₀, j₀, _, hE⟩
  · exfalso; rw [h0, quadRank_zero] at hrank; omega
  · exfalso; omega
  · obtain ⟨_, hτ₀, hrE, hzE, hnzE⟩ := (isEvenSignedForm_iff τ₀ j₀ Q_std).mp hE
    have hj : j₀ = ℓ := by omega
    subst hj
    rw [show 2 * j₀ - j₀ - 1 = j₀ - 1 by omega] at hzE hnzE
    refine ⟨τ₀, hτ₀, ?_, fun b hb ↦ ?_⟩
    · rw [← natCard_fiber_congr e₀ 0, hzE]
    · rw [← natCard_fiber_congr e₀ b, hnzE b hb]

private lemma snoc_classification_step {F : Type*} [Field F] [Fintype F] (m : ℕ)
    (hIH : ∀ n < m + 1, ∀ Q : QuadraticForm F (Fin n → F), (Q = 0) ∨
      (∃ ℓ, 2 * ℓ + 1 ≤ n ∧ quadRank Q = 2 * ℓ + 1 ∧
        Nat.card {x : Fin n → F // Q x = 0} = Fintype.card F ^ (n - 1)) ∨
      (∃ τ j, 2 * j ≤ n ∧ IsEvenSignedForm τ j Q))
    (Q : QuadraticForm F (Fin (m + 1) → F)) :
    (Q = 0) ∨
      (∃ ℓ, 2 * ℓ + 1 ≤ m + 1 ∧ quadRank Q = 2 * ℓ + 1 ∧
        Nat.card {x : Fin (m + 1) → F // Q x = 0} = Fintype.card F ^ m) ∨
      (∃ τ j, 2 * j ≤ m + 1 ∧ IsEvenSignedForm τ j Q) := by
  let t := snocDecompEquiv F m Q
  have hQeq : Q = (snocDecompEquiv F m).symm t := ((snocDecompEquiv F m).symm_apply_apply Q).symm
  rw [hQeq]
  rcases t with ⟨Q₀, L, c⟩
  rcases hIH m (Nat.lt_succ_self m) Q₀ with rfl | ⟨ℓ, hℓm, hr₀, hz₀⟩ | ⟨τ₀, j₀, hjm, hE₀⟩
  · by_cases hL : L = 0
    · subst hL
      by_cases hc : c = 0
      · subst hc; left; exact map_zero _
      · right; left
        obtain ⟨hr, hz⟩ := quadRank_snoc_zero_of_eq_zero rfl hc
        exact ⟨0, by omega, hr, hz⟩
    · right; right
      have hm1 : 1 ≤ m := by
        by_contra hm0
        have hm' : m = 0 := by omega
        subst hm'
        have : Subsingleton (Fin 0 → F) := inferInstance
        exact hL (LinearMap.ext fun y ↦ by rw [Subsingleton.elim y 0, map_zero]; rfl)
      exact ⟨1, 1, by omega, isEvenSignedForm_snoc_of_zero rfl hL c⟩
  · by_cases hL : L.domRestrict Q₀.radical ≠ 0
    · right; left
      have hrad_pos : 1 ≤ Module.finrank F Q₀.radical := by
        by_contra h0
        have hbot : Q₀.radical = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        exact hL (LinearMap.ext fun ⟨w, hw⟩ ↦ by rw [hbot, Submodule.mem_bot] at hw; subst hw; simp)
      have hsum := finrank_radical_add_quadRank Q₀
      rw [Module.finrank_fin_fun, hr₀] at hsum
      obtain ⟨hr, hz⟩ := quadRank_snoc_odd_of_domRestrict_ne_zero hr₀ hz₀ hL c
      exact ⟨ℓ + 1, by omega, hr, hz⟩
    · push Not at hL
      obtain ⟨U₁, _, hrad₁, hdim₁, _, hiso₁⟩ := exists_ortho_snoc_complement_iso Q₀
      obtain ⟨eQ⟩ := hiso₁ L c hL
      have hdimU₁ : Module.finrank F U₁ = 2 * ℓ + 1 := by omega
      obtain ⟨U₀, a, ha, hdimU₀, hradU₀, _, L₁_split, hshift⟩ :=
        exists_ortho_split_odd_hyperplane hrad₁ hdimU₁
      let p₁ := L₁_split (L.domRestrict U₁)
      obtain ⟨v, hv⟩ := hshift p₁.1
      obtain ⟨eBin⟩ := hv p₁.2 c
      have hL_eq : L₁_split.symm p₁ = L.domRestrict U₁ := L₁_split.symm_apply_apply _
      rw [hL_eq] at eBin
      let eP := prodZeroLeftIso (K := F) (W := Q₀.radical)
        (U := ↥U₁ × F) (V := ↥U₀ × (Fin 2 → F)) eBin
      have heQ' := eQ.trans eP
      have hdimW : Module.finrank F Q₀.radical + (2 * ℓ + 1) = m := by
        have hsum := finrank_radical_add_quadRank Q₀
        rwa [Module.finrank_fin_fun, hr₀] at hsum
      have hfib_IH : ℓ = 0 ∨ ∃ τ₀ : ℤ, (τ₀ = 1 ∨ τ₀ = -1) ∧
          (Nat.card {u : U₀ // (Q₀.restrict U₁).restrict U₀ u = 0} : ℤ) =
            (Fintype.card F : ℤ) ^ (2 * ℓ - 1) +
              τ₀ * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (ℓ - 1) ∧
          ∀ b : F, b ≠ 0 → (Nat.card {u : U₀ // (Q₀.restrict U₁).restrict U₀ u = b} : ℤ) =
            (Fintype.card F : ℤ) ^ (2 * ℓ - 1) - τ₀ * (Fintype.card F : ℤ) ^ (ℓ - 1) := by
        by_cases hℓ0 : ℓ = 0
        · exact Or.inl hℓ0
        · exact Or.inr (odd_core_evenSigned_fibers hradU₀ (by omega) hdimU₀
            (hIH (2 * ℓ) (by omega)))
      have hcomb := fibers_odd_prod_binary hradU₀ hdimU₀ hfib_IH hdimW
        (binaryForm a p₁.2 (c - (Q₀.restrict U₁) v))
      rcases binaryForm_trichotomy ha p₁.2 (c - (Q₀.restrict U₁) v) with
        hdeg | hsplit | hanis
      · right; left
        obtain ⟨hr, hz⟩ := hcomb.1 hdeg
        exact ⟨ℓ, by omega, (quadRank_eq_of_isometryEquiv heQ').trans hr,
          by rw [natCard_fiber_congr (V₂ := ↥Q₀.radical × (↥U₀ × (Fin 2 → F))) heQ' 0, hz]⟩
      · right; right
        obtain ⟨τ, hτ, hr, hz, hnz, _⟩ := hcomb.2 1 hsplit
        exact ⟨τ, ℓ + 1, by omega, isEvenSignedForm_of_isometryEquiv heQ' (by omega) hτ hr
          (by rw [show m + 1 - 1 = m by omega, show m + 1 - (ℓ + 1) - 1 = m - ℓ - 1 by omega]
              exact hz)
          (fun b hb ↦ by
            rw [show m + 1 - 1 = m by omega, show m + 1 - (ℓ + 1) - 1 = m - ℓ - 1 by omega]
            exact hnz b hb)⟩
      · right; right
        obtain ⟨τ, hτ, hr, hz, hnz, _⟩ := hcomb.2 (-1) hanis
        exact ⟨τ, ℓ + 1, by omega, isEvenSignedForm_of_isometryEquiv heQ' (by omega) hτ hr
          (by rw [show m + 1 - 1 = m by omega, show m + 1 - (ℓ + 1) - 1 = m - ℓ - 1 by omega]
              exact hz)
          (fun b hb ↦ by
            rw [show m + 1 - 1 = m by omega, show m + 1 - (ℓ + 1) - 1 = m - ℓ - 1 by omega]
            exact hnz b hb)⟩
  · obtain ⟨hj₀1, hτ₀, hr₀, _, _⟩ := (isEvenSignedForm_iff τ₀ j₀ Q₀).mp hE₀
    by_cases hL : L.domRestrict Q₀.radical ≠ 0
    · right; right
      have hrad_pos : 1 ≤ Module.finrank F Q₀.radical := by
        by_contra h0
        have hbot : Q₀.radical = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
        exact hL (LinearMap.ext fun ⟨w, hw⟩ ↦ by rw [hbot, Submodule.mem_bot] at hw; subst hw; simp)
      have hsum := finrank_radical_add_quadRank Q₀
      rw [Module.finrank_fin_fun, hr₀] at hsum
      exact ⟨τ₀, j₀ + 1, by omega, isEvenSignedForm_snoc_of_domRestrict_ne_zero hE₀ hL c⟩
    · push Not at hL
      obtain ⟨U₁, _, hrad₁, hdim₁, ⟨he₁⟩, hiso₁⟩ := exists_ortho_snoc_complement_iso Q₀
      obtain ⟨eQ⟩ := hiso₁ L c hL
      have hdimW : Module.finrank F Q₀.radical + 2 * j₀ = m := by
        have hsum := finrank_radical_add_quadRank Q₀
        rw [Module.finrank_fin_fun, hr₀] at hsum; exact hsum
      have hdimU₁ : Module.finrank F U₁ = 2 * j₀ := hdim₁.trans hr₀
      obtain ⟨hz₁, hnz₁⟩ := fibers_restrict_of_isEvenSignedForm he₁ hdimW hE₀
      obtain ⟨v, hv⟩ := exists_ortho_shift_even hrad₁ hdimU₁ (L.domRestrict U₁)
      obtain ⟨eShift⟩ := hv c
      let eP := prodZeroLeftIso (K := F) (W := Q₀.radical)
        (U := ↥U₁ × F) (V := ↥U₁ × F) eShift
      have heQ' := eQ.trans eP
      by_cases hd : c - (Q₀.restrict U₁) v = 0
      · right; right
        rw [hd, zero_smul] at heQ'
        obtain ⟨hrP, hzP, hnzP⟩ := isEvenSignedForm_prod_zero_right hj₀1 hτ₀
          (by
            have hsum := finrank_radical_add_quadRank (Q₀.restrict U₁)
            rwa [hrad₁, finrank_bot, zero_add, hdimU₁] at hsum)
          hz₁ hnz₁ hdimW
        exact ⟨τ₀, j₀, by omega, isEvenSignedForm_of_isometryEquiv heQ' hj₀1 hτ₀ hrP
          (by rw [show m + 1 - 1 = m by omega, show m + 1 - j₀ - 1 = m - j₀ by omega]; exact hzP)
          (fun b hb ↦ by
            rw [show m + 1 - 1 = m by omega, show m + 1 - j₀ - 1 = m - j₀ by omega]
            exact hnzP b hb)⟩
      · right; left
        obtain ⟨hrP, hzP⟩ := quadRank_odd_prod_sq hrad₁ hj₀1 hdimU₁ hz₁ hnz₁ hdimW hd
        exact ⟨j₀, by omega, (quadRank_eq_of_isometryEquiv heQ').trans hrP,
          by rw [natCard_fiber_congr (V₂ := ↥Q₀.radical × (↥U₁ × F)) heQ' 0, hzP]⟩

/-- Characteristic-free trichotomy for quadratic forms `Q : QuadraticForm F (Fin m → F)` over any
finite field `F`: `Q` is either zero, of odd radical corank `2 * ℓ + 1` with midpoint zero-locus
count `q ^ (m - 1)`, or a signed even-corank form `IsEvenSignedForm τ j Q`. -/
theorem quadraticForm_finiteField_trichotomy (F : Type*) [Field F] [Fintype F] (m : ℕ)
    (Q : QuadraticForm F (Fin m → F)) :
    (Q = 0) ∨
      (∃ ℓ, 2 * ℓ + 1 ≤ m ∧ quadRank Q = 2 * ℓ + 1 ∧
        Nat.card {x : Fin m → F // Q x = 0} = Fintype.card F ^ (m - 1)) ∨
      (∃ τ j, 2 * j ≤ m ∧ IsEvenSignedForm τ j Q) := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _ | m
    · left; ext x; rw [Subsingleton.elim x 0, QuadraticMap.map_zero, zero_apply]
    · exact snoc_classification_step m ih Q

/-- Every quadratic form on `Fin m → F` of odd radical corank `2 * ℓ + 1` has exactly
`Fintype.card F ^ (m - 1)` zeros. -/
theorem natCard_zero_eq_of_quadRank_odd {F : Type*} [Field F] [Fintype F] {m ℓ : ℕ}
    {Q : QuadraticForm F (Fin m → F)} (hr : quadRank Q = 2 * ℓ + 1) :
    Nat.card {x : Fin m → F // Q x = 0} = Fintype.card F ^ (m - 1) := by
  rcases quadraticForm_finiteField_trichotomy F m Q with
    rfl | ⟨_, _, _, hz⟩ | ⟨_, _, _, hE⟩
  · rw [quadRank_zero] at hr; omega
  · exact hz
  · have := isEvenSignedForm_quadRank hE; omega

/-- Uniform signed even-corank fiber cardinalities on any nondegenerate even-dimensional quadratic
space `(U₀, Q₀')` with `Module.finrank F U₀ = 2 * ℓ` (`1 ≤ ℓ`). -/
theorem fibers_nondegenerate_even {F U₀ : Type*} [Field F] [Fintype F]
    [AddCommGroup U₀] [Module F U₀] [FiniteDimensional F U₀]
    {Q₀' : QuadraticForm F U₀} (hQ₀' : Q₀'.radical = ⊥) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hdimU₀ : Module.finrank F U₀ = 2 * ℓ) :
    ∃ τ₀ : ℤ, (τ₀ = 1 ∨ τ₀ = -1) ∧
      (Nat.card {u : U₀ // Q₀' u = 0} : ℤ) = (Fintype.card F : ℤ) ^ (2 * ℓ - 1) +
        τ₀ * ((Fintype.card F : ℤ) - 1) * (Fintype.card F : ℤ) ^ (ℓ - 1) ∧
      ∀ b : F, b ≠ 0 → (Nat.card {u : U₀ // Q₀' u = b} : ℤ) =
        (Fintype.card F : ℤ) ^ (2 * ℓ - 1) - τ₀ * (Fintype.card F : ℤ) ^ (ℓ - 1) :=
  odd_core_evenSigned_fibers hQ₀' hℓ hdimU₀ (quadraticForm_finiteField_trichotomy F (2 * ℓ))

end QuadraticForm
